On Linux, disk buffers now reserve space for the data file being written, so that another process filling the disk does not stop writes to that file. If the space cannot be reserved, the buffer logs a warning and uses what is left.

authors: vicaya
