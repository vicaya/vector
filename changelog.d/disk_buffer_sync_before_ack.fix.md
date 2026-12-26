Fixed disk buffers acknowledging events before they were durably written, which could lose acknowledged events when the disk filled up or power failed. Data is now synchronized to disk before it is acknowledged or sent. This can lower throughput; the new `sync_delay_ms` buffer option gathers writes into fewer synchronizations.

authors: vicaya
