CFLAGS = -O2 -Wall -Wextra -g
all: fibers probe
tasks_split.o: tasks.c fib.h
	clang $(CFLAGS) -DSPLIT -fstack-usage -c tasks.c -o $@
tasks_direct.o: tasks.c fib.h
	clang $(CFLAGS) -c tasks.c -o $@
size.c: tasks_split.o size.py
	python3 size.py tasks_split.su tasks_split.o > $@
fibers: main.c leaf.c size.c switch.S tasks_split.o tasks_direct.o fib.h
	clang $(CFLAGS) main.c leaf.c size.c switch.S tasks_split.o tasks_direct.o -o $@
probe: helper_probe.c
	clang $(CFLAGS) -c helper_probe.c -o helper_probe.o && echo "calls clang made in helper_probe:" && nm -u helper_probe.o
run: fibers
	./fibers
	for m in machine split guarded; do ./fibers $$m 100000; done
	for m in machine split; do ./fibers $$m 1000000; done
clean:
	rm -rf *.o *.su size.c fibers *.dSYM
.PHONY: all probe run clean
