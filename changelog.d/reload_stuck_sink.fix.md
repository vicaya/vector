A configuration reload no longer hangs when a changed sink cannot finish sending, for example because
its destination is down. After 30 seconds, a sink with a disk buffer is stopped and its unacknowledged
events are sent again by the replacement. A sink with a memory buffer is left to finish in the
background while its replacement starts. Sinks with chained buffers, or that hold a port needed by the
new configuration, are still waited for.

authors: vicaya
