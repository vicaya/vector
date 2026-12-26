Fixed sources acknowledging events that were still queued when a disk buffer failed, such as on a full disk. Those events were dropped on shutdown but counted as delivered, so a file source could move its checkpoint past them.

authors: vicaya
