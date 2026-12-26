// Shows the hazard: clang inserts library calls the source never names.
struct Big { char b[2048]; }; void sink(struct Big *);
void suspending_with_big_local(void) { struct Big x = {0}; sink(&x); }
