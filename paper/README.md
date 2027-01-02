# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verifier for Base-10 Lychrel multi-run carry-transducer no-go. | Sections 4, 6 | 1 s |
| `paper/data/carry_transducer.c` | Exact outside-in carry-transducer automaton engine for Base-10 Lychrel multi-run template no-go verification (lychrel-base10-4run). | Section 4 | used by `compute.py` |
| `paper/data/verify_predicates.c` | Decides the four finite-automaton statements that Theorem 4 of the paper assumes: the fields of HighStateAutomatonCerts10Spec in LychrelBase10NoGo/Defs.lean. | Section 4 | used by `compute.py` |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Master All-Width Base-10 k-Run No-Go for 1 <= p <= 15 (Theorem 4): given four atomic cyclic BFS reachability predicates, no valid Base-10 k-run template closes at any period p <= 15 | Lean proof assuming four atomic cyclic BFS reachability predicates (p <= 15) Pure-kernel Lean 4 reduction (including unconditional buffer-one junction soundness at p = 11, 12 and buffer-two center soundness at p = 11) conditional on four purely atomic finite-automaton cyclic BFS reachability predicates for p in {8, 11, 12, 14, 15}. Lean does not prove these four. The C program data/verify_predicates.c decides them by direct search, and data/verify_predicates.json is its record (E1). | none named |
| External Search E1 (Predicates (1)-(4)): the C program data/verify_predicates.c, written from the Lean definitions, finds that all four predicates hold. Predicates (1)-(3) range over the 2,138 canonical end-true necklaces at p in {8, 11, 12, 14, 15}, with searches of 1 to 244,785 states. Predicate (4) concerns one junction root with buffer two at p = 11 | The full claim relies on a certificate. Outside pure-kernel Lean 4 (external_compute_scale): decided by the archived C program data/verify_predicates.c over all reachable states of the Lean representatives; its output data/verify_predicates.json lists every representative and every hit with all phase slots, and compute.py checks that output without repeating the searches. The receipts of data/carry_transducer.c, which starts from smallest-integer rotations, record the same state maxima and hit totals. | `paper/compute.py` (Checker of the recorded searches E1 and E2 and of the manuscript tables. The searches themselves are repeated by compiling and running data/verify_predicates.c (predicates (1)-(4), about one minute) and data/carry_transducer.c.) |
| Prop. 37 (External Search E2, Higher Periods p in {16, 22, 24}): 2,461/2,462 necklaces decided at p = 16 and acyclic strict-rooted junction trees on 2x doubled p = 22, 24 outer streams (up to 21,543,824 states) | The full claim relies on a certificate. Outside pure-kernel Lean 4 (external_compute_scale): searches by data/carry_transducer.c at p = 16 (2,461/2,462 decided; (01)^8 capped at 16,000,000 states) and on 2x period-doubled p = 22, 24 streams (d_buf in {1, 2} in m1_receipt.json and blind_receipt.json; p = 22 d_buf = 3 with 21,543,824 states, 0 cycles, 0 hits in dual_blind_supplemental_receipt.json). The receipts report equal counts from a program that is not archived. | `paper/compute.py` (Checker of the recorded searches E1 and E2 and of the manuscript tables. The searches themselves are repeated by compiling and running data/verify_predicates.c (predicates (1)-(4), about one minute) and data/carry_transducer.c.) |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Checks the recorded output of data/verify_predicates.c (data/verify_predicates.json) for the four predicates of HighStateAutomatonCerts10Spec: the 2,138 representatives are those of canonEndTrueNecklaces at p in {8, 11, 12, 14, 15}, all four fields are recorded as holding, the phase slots of the four hits are those of base10P11ABits and the three base10P12ABits vectors, and the four recorded walks (29 and 53 columns) lead from the root to these slots. Checks SHA-256 integrity and the agreement of the summaries (state counts, depths, cycle, cap and hit flags) in three receipts (m1_receipt.json, blind_receipt.json, dual_blind_supplemental_receipt.json (the same file is here as `paper/data/dual_blind_supplemental_receipt.json`)) of data/carry_transducer.c (the same file is here as `paper/data/carry_transducer.c`) and of a program that is not archived: all 4,792 p <= 15 necklaces, the p = 11 outer and center searches (18,061 / 23,924 / 24,200 states), p = 16 (2,461/2,462 decided), and the p = 22, 24 doubled junction searches (including p = 22 d_buf = 3 with 21,543,824 states, 0 cycles, 0 hits). Exact Python checks of the 360-case col0Pot10 inequality, Burnside counts, slope budgets, and positive controls. For Theorems 1-3 it checks only finite cases: the carry cases in the seven bases 2, 4, 6, 8, 10, 12 and 26, the transition graphs of bases 10 and 6 up to depth 3, and the stream charges at p = 11 and 12. It repeats none of the C searches.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.
The programs in C need a C compiler.

## Copies with changes

Read by `compute.py`:

- `data/m1_receipt.json`: a copy; our names of the working step are taken out; `payload_sha256` in it is that of the original. SHA-256 of the original: `6c952b13a134373ee4f1f17505042c72d1f0f33e2088a75128dfa386f1fce683`; of this copy: `e0c7c914f59047753af332242e087ddc913df28c881ba226440a2286c3bd8482`.
- `data/blind_receipt.json`: a copy; our names of the working step are taken out; `payload_sha256` in it is that of the original. SHA-256 of the original: `8b64e2ed0f648afc82e6e32fbdb3130f41298bc743cd0ad0bf0a7f18b9fb6775`; of this copy: `0d004e90321ab96be1da3a53e336dbdcc6d82991719ffa56d331bbe05b01c7c6`.
- `data/dual_blind_supplemental_receipt.json`: the original.

These files belong to the edition 2026-12-30-v7 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-30-v9 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `265831ae4300bbe6afb47ae0f74316501679110d36a03ed7b9e2f4276ef10675`; of this copy: `df18d8efc8f357991e8de046497ff38a8f8c1fe975f21f925e4520e36dc09840`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
