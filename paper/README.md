# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verifier for Base-10 Lychrel multi-run carry-transducer no-go. | Sections 4, 6 | 1 s |
| `paper/data/carry_transducer.c` | Exact outside-in carry-transducer automaton engine for Base-10 Lychrel multi-run template no-go verification (lychrel-base10-4run). | Section 4 | used by `compute.py` |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| External Certificate E1 (Dual-Blind Cyclic BFS Discharge for p in {8, 11, 12, 14, 15}): dual-blind C engines (one archived, one receipt-attested) confirm all four atomic BFS predicates across the 2,138-necklace domain (18,061 to 244,785 states) | The full claim relies on a certificate. Outside pure-kernel Lean 4 (external_compute_scale): discharged independently by two zero-shared-code C carry-transducer engines whose summaries agree (one archived in data/carry_transducer.c for standalone BFS regeneration; the second attested via pinned receipts m1_receipt.json, blind_receipt.json, and dual_blind_supplemental_receipt.json; receipts cross-checked by compute.py). | `paper/compute.py` (Hermetic exact receipt cross-checker and algebraic verifier for external BFS certificates (E1-E2) and manuscript tables (full BFS regeneration compiles and runs data/carry_transducer.c).) |
| Prop. 37 (External Certificate E2, Higher-Period C BFS Sweeps at p in {16, 22, 24}): 2,461/2,462 necklaces decided at p = 16 and acyclic strict-rooted junction trees on 2x doubled p = 22, 24 outer streams (up to 21,543,824 states) | The full claim relies on a certificate. Outside pure-kernel Lean 4 (external_compute_scale): dual-blind C BFS sweeps (one engine archived in data/carry_transducer.c, the second receipt-attested) at p = 16 (2,461/2,462 decided; (01)^8 capped at 16,000,000 states) and 2x period-doubled p = 22, 24 streams (d_buf in {1, 2} in m1_receipt.json and blind_receipt.json; p = 22 d_buf = 3 with 21,543,824 states, 21,543,823 edges, 0 cycles, 0 hits in dual_blind_supplemental_receipt.json). | `paper/compute.py` (Hermetic exact receipt cross-checker and algebraic verifier for external BFS certificates (E1-E2) and manuscript tables (full BFS regeneration compiles and runs data/carry_transducer.c).) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output, with the records that are named below. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.
The programs in C need a C compiler.

## Records that are not here as they were

A program below also reads records of how the paper was made. We do not publish them as they are. The program was run with them, ended without an error and gave its recorded output; with the files of this folder alone it stops where it reads them.

- `compute.py` reads `data/m1_receipt.json`, of which the copy here differs, see Checksums
- `compute.py` reads `data/blind_receipt.json`, of which the copy here differs, see Checksums

## Copies with changes

Read by `compute.py`:

- `data/m1_receipt.json`: a copy; our names of the working step are taken out; `payload_sha256` in it is that of the original. SHA-256 of the original: `6c952b13a134373ee4f1f17505042c72d1f0f33e2088a75128dfa386f1fce683`; of this copy: `e0c7c914f59047753af332242e087ddc913df28c881ba226440a2286c3bd8482`.
- `data/blind_receipt.json`: a copy; our names of the working step are taken out; `payload_sha256` in it is that of the original. SHA-256 of the original: `8b64e2ed0f648afc82e6e32fbdb3130f41298bc743cd0ad0bf0a7f18b9fb6775`; of this copy: `0d004e90321ab96be1da3a53e336dbdcc6d82991719ffa56d331bbe05b01c7c6`.
- `data/dual_blind_supplemental_receipt.json`: the original.

These files belong to the edition 2026-12-28-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `9ad99840d9b6e33e567d5fdafbcd98063429bef5bd4ee6aba65ee6c291c56f3e`; of this copy: `d5fdfa4e11e15af9516706c627af4407ad9ce9c1b4e4c7e942b653efe17e9bdc`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
