// A Verus model of at-least-once delivery through a disk buffer.
//
// Run: verus lib/vector-buffers/proofs/disk_buffer_model.rs
//
// This proves properties of the MODEL below, not of the Rust code in `src/`.
//
// Proven:
//   * Safety: in every reachable state, each event acknowledged to a source has been accepted
//     by the receiver, or is in the synced part of the log at or after the sink's position.
//   * Recovery: from every reachable state there is a failure-free schedule after which the
//     receiver holds every acknowledged event. That this schedule eventually runs (the disk has
//     space again, the network and receiver come back) is a fairness assumption, not proven.
//
// Storage assumptions:
//   * A write reaches the page cache and may be partial. A process crash keeps the page cache.
//   * Power loss keeps everything synced, plus an arbitrary prefix of what was not. Torn
//     records are detected by checksum, so they count as not written.
//   * A successful sync is durable, including the file's directory entry. A failed sync is
//     treated as power loss (the unsynced pages cannot be trusted).
//   * Synced records are never corrupted. Files are deleted only below the saved checkpoint.
//   * The saved checkpoint may fall back to any older value on power loss.
//
// Network assumptions: requests and responses may be lost, delayed, duplicated or reordered,
// and may outlive the process that sent them. A success response means the receiver has
// durably accepted the event. Any other response is retried and never drops the event.
//
// Design rules the code must follow (the proof depends on both):
//   R1. Acknowledge an event to its source only after its record is synced.
//   R2. Send a record to the receiver only after it is synced.

use vstd::prelude::*;

verus! {

pub type Event = int;

pub struct State {
    pub running: bool,
    pub mem: Seq<Event>,         // buffered in the writer, lost on any crash
    pub log: Seq<Event>,         // records in the data files, as the page cache sees them
    pub synced: int,             // log[..synced] is durable
    pub pos: int,                // records the sink has had confirmed, in order
    pub ckpt: int,               // saved copy of `pos`
    pub gc: int,                 // log[..gc] has been deleted
    pub requests: Set<int>,      // log positions in flight to the receiver
    pub responses: Set<int>,     // success responses in flight back
    pub acked: Set<Event>,       // events acknowledged to sources
    pub received: Set<Event>,    // events the receiver has accepted
}

pub enum Step {
    Accept(Event),
    Write(int),                  // move the oldest n buffered events into the log
    Sync,
    Ack(int),
    Send(int),
    LoseRequest(int),
    LoseResponse(int),
    Receive(int),
    Confirm,
    SaveCheckpoint(int),
    Delete(int),
    ProcessCrash,                // also: kill -9, or exit because the disk is full
    PowerLoss(int, int),         // surviving log length, surviving checkpoint
    Restart,
}

pub open spec fn init() -> State {
    State {
        running: true,
        mem: Seq::empty(),
        log: Seq::empty(),
        synced: 0,
        pos: 0,
        ckpt: 0,
        gc: 0,
        requests: Set::empty(),
        responses: Set::empty(),
        acked: Set::empty(),
        received: Set::empty(),
    }
}

pub open spec fn max(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

pub open spec fn enabled(s: State, a: Step) -> bool {
    match a {
        Step::Accept(_) => s.running,
        Step::Write(n) => s.running && 0 <= n <= s.mem.len(),
        Step::Sync => s.running,
        Step::Ack(i) => s.running && 0 <= i < s.synced,                 // R1
        Step::Send(i) => s.running && s.gc <= i < s.synced,             // R2
        Step::LoseRequest(_) => true,
        Step::LoseResponse(_) => true,
        Step::Receive(i) => s.requests.contains(i),
        Step::Confirm => s.running && s.responses.contains(s.pos),
        Step::SaveCheckpoint(n) => s.running && s.ckpt <= n <= s.pos,
        Step::Delete(n) => s.running && s.gc <= n <= s.ckpt,
        Step::ProcessCrash => true,
        Step::PowerLoss(len, c) => s.synced <= len <= s.log.len() && 0 <= c <= s.ckpt,
        Step::Restart => !s.running,
    }
}

pub open spec fn apply(s: State, a: Step) -> State {
    match a {
        Step::Accept(e) => State { mem: s.mem.push(e), ..s },
        Step::Write(n) => State {
            log: s.log + s.mem.subrange(0, n),
            mem: s.mem.subrange(n, s.mem.len() as int),
            ..s
        },
        Step::Sync => State { synced: s.log.len() as int, ..s },
        Step::Ack(i) => State { acked: s.acked.insert(s.log[i]), ..s },
        Step::Send(i) => State { requests: s.requests.insert(i), ..s },
        Step::LoseRequest(i) => State { requests: s.requests.remove(i), ..s },
        Step::LoseResponse(i) => State { responses: s.responses.remove(i), ..s },
        // The request stays in flight, so it can be delivered again.
        Step::Receive(i) => State {
            received: s.received.insert(s.log[i]),
            responses: s.responses.insert(i),
            ..s
        },
        Step::Confirm => State { pos: s.pos + 1, ..s },
        Step::SaveCheckpoint(n) => State { ckpt: n, ..s },
        Step::Delete(n) => State { gc: n, ..s },
        Step::ProcessCrash => State { running: false, mem: Seq::empty(), pos: s.ckpt, ..s },
        Step::PowerLoss(len, c) => State {
            running: false,
            mem: Seq::empty(),
            log: s.log.subrange(0, len),
            synced: len,
            // Deleted files show how far the checkpoint had got.
            ckpt: max(c, s.gc),
            pos: max(c, s.gc),
            ..s
        },
        Step::Restart => State { running: true, ..s },
    }
}

pub open spec fn inv(s: State) -> bool {
    &&& 0 <= s.gc <= s.ckpt <= s.pos <= s.synced <= s.log.len()
    &&& forall|i: int| 0 <= i < s.pos ==> s.received.contains(#[trigger] s.log[i])
    &&& forall|i: int| #[trigger] s.requests.contains(i) ==> 0 <= i < s.synced
    &&& forall|i: int|
            #[trigger] s.responses.contains(i) ==> 0 <= i < s.synced && s.received.contains(s.log[i])
    &&& forall|e: Event|
            #[trigger] s.acked.contains(e) ==> exists|i: int|
                0 <= i < s.synced && #[trigger] s.log[i] == e
}

pub proof fn init_has_inv()
    ensures inv(init()),
{
}

pub proof fn step_keeps_inv(s: State, a: Step)
    requires inv(s), enabled(s, a),
    ensures inv(apply(s, a)),
{
    let t = apply(s, a);
    // No step changes the synced part of the log.
    assert forall|i: int| 0 <= i < s.synced implies #[trigger] t.log[i] == s.log[i] by {}
    assert forall|e: Event| #[trigger] t.acked.contains(e) implies exists|i: int|
        0 <= i < t.synced && #[trigger] t.log[i] == e by {
        if s.acked.contains(e) {
            let i = choose|i: int| 0 <= i < s.synced && #[trigger] s.log[i] == e;
            assert(t.log[i] == e);
        } else {
            match a {
                Step::Ack(i) => { assert(t.log[i] == e); },
                _ => {},
            }
        }
    }
}

pub open spec fn run(s: State, steps: Seq<Step>) -> State
    decreases steps.len(),
{
    if steps.len() == 0 {
        s
    } else {
        apply(run(s, steps.drop_last()), steps.last())
    }
}

pub open spec fn valid(s: State, steps: Seq<Step>) -> bool
    decreases steps.len(),
{
    steps.len() == 0 || (valid(s, steps.drop_last())
        && enabled(run(s, steps.drop_last()), steps.last()))
}

/// Every reachable state satisfies the invariant, for executions of any length.
pub proof fn reachable_has_inv(steps: Seq<Step>)
    requires valid(init(), steps),
    ensures inv(run(init(), steps)),
    decreases steps.len(),
{
    if steps.len() > 0 {
        reachable_has_inv(steps.drop_last());
        step_keeps_inv(run(init(), steps.drop_last()), steps.last());
    }
}

/// Safety: an acknowledged event is delivered, or durably waiting to be.
pub proof fn no_acked_event_is_lost(steps: Seq<Step>, e: Event)
    requires valid(init(), steps), run(init(), steps).acked.contains(e),
    ensures ({
        let s = run(init(), steps);
        s.received.contains(e) || exists|i: int| s.pos <= i < s.synced && #[trigger] s.log[i] == e
    }),
{
    reachable_has_inv(steps);
    let s = run(init(), steps);
    let i = choose|i: int| 0 <= i < s.synced && #[trigger] s.log[i] == e;
    if i < s.pos {
        assert(s.received.contains(s.log[i]));
    }
}

pub open spec fn extends(s: State, steps: Seq<Step>, t: State) -> bool {
    valid(s, steps) && run(s, steps) == t
}

proof fn then(s: State, steps: Seq<Step>, a: Step) -> (r: Seq<Step>)
    requires valid(s, steps), enabled(run(s, steps), a),
    ensures r == steps.push(a), extends(s, r, apply(run(s, steps), a)),
{
    let r = steps.push(a);
    assert(r.drop_last() =~= steps);
    r
}

/// Sends, receives and confirms every remaining synced record.
proof fn drain(s: State) -> (steps: Seq<Step>)
    requires inv(s), s.running,
    ensures
        valid(s, steps),
        inv(run(s, steps)),
        run(s, steps).pos == s.synced,
        run(s, steps).synced == s.synced,
        run(s, steps).log == s.log,
        run(s, steps).acked == s.acked,
    decreases s.synced - s.pos,
{
    if s.pos == s.synced {
        Seq::empty()
    } else {
        let i = s.pos;
        let e = Seq::<Step>::empty();
        let a = then(s, e, Step::Send(i));
        step_keeps_inv(s, Step::Send(i));
        let b = then(s, a, Step::Receive(i));
        step_keeps_inv(run(s, a), Step::Receive(i));
        let c = then(s, b, Step::Confirm);
        step_keeps_inv(run(s, b), Step::Confirm);
        let mid = run(s, c);
        let rest = drain(mid);
        concat(s, c, rest);
        c + rest
    }
}

proof fn concat(s: State, x: Seq<Step>, y: Seq<Step>)
    requires valid(s, x), valid(run(s, x), y),
    ensures valid(s, x + y), run(s, x + y) == run(run(s, x), y),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        concat(s, x, y.drop_last());
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
    }
}

/// Recovery: whatever failures have happened, delivery of everything acknowledged is still
/// possible, using only restart, send, receive and confirm.
pub proof fn can_always_deliver(history: Seq<Step>) -> (steps: Seq<Step>)
    requires valid(init(), history),
    ensures ({
        let s = run(init(), history);
        valid(s, steps) && s.acked.subset_of(run(s, steps).received)
    }),
{
    reachable_has_inv(history);
    let s = run(init(), history);
    let start = if s.running {
        Seq::<Step>::empty()
    } else {
        then(s, Seq::<Step>::empty(), Step::Restart)
    };
    if !s.running {
        step_keeps_inv(s, Step::Restart);
    }
    let up = run(s, start);
    let rest = drain(up);
    concat(s, start, rest);
    let t = run(s, start + rest);
    assert forall|e: Event| s.acked.contains(e) implies t.received.contains(e) by {
        assert(t.acked.contains(e));
        let i = choose|i: int| 0 <= i < t.synced && #[trigger] t.log[i] == e;
        assert(t.received.contains(t.log[i]));
    }
    start + rest
}

} // verus!

fn main() {}
