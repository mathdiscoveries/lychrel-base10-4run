# Second program for the carry automata

**What it computes.** `second_automaton.c` searches the same carry automata as
`carry_transducer.c`, written without reading it. The paper compares the two,
state for state.

**Which statements rest on them.** Certificates E1 (periods 8, 11, 12, 14, 15)
and E2 (periods 16, 22, 24).

**How to run it.**

    cc -O2 -o second_automaton second_automaton.c
    ./second_automaton -h
    ./second_automaton -M outer -b 10 -p 11 -w 1136

**Expected output.** 18,061 states for the last command.

**What was rerun, on 25 December 2026, with both programs.** The census of
all periods up to 16, with the recorded largest searches (182,837 states at
period 14, 33,089 at period 15). At period 16 one search stops at the limit of
16,000,000 states, as recorded, so 2,461 of 2,462 are decided. Period 11:
18,061 outer states and 23,924 center states. Period 22: 24,682, 1,315,896 and
21,543,824 states at depths 1, 2 and 3. The three streams of period 24, at
depths 1 and 2, among them 6,910 and 388,508 states for the stream 0x5a9. The
two programs agree everywhere, and all agrees with the numbers in the paper.
