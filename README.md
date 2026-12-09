# Carry-Transducer No-Go Theorems for Base-10 Multi-Run Lychrel Templates

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion preprint:** https://doi.org/10.5281/zenodo.24802023
- **Companion page:** https://mathdiscoveries.org/results/lychrel-base10-4run
- **Repository:** https://github.com/mathdiscoveries/lychrel-base10-4run
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Scope and Trust Boundary

- `Challenge.lean` and `Solution.lean` expose 34 compared theorems (`comparator.json`) across 11 `.lean` files (`Challenge.lean` intentionally holds 34 `sorry` specification placeholders; `Solution.lean` and the proved `LychrelBase10NoGo/` library modules use `0 sorry`, `0 native_decide`, and standard axioms `propext`, `Quot.sound`, `Classical.choice` only), checked locally with `LychrelBase10NoGo/Verify.lean` (`248` public theorems and lemmas) and `LychrelBase10NoGo/Sanity.lean` (`200` theorems in `Sanity.lean`: `81` affirmative definition tests, `81` negative definition tests, `27` non-vacuity witnesses, and `11` private helper theorems; local kernel build, axiom-check, and specification-comparison results are recorded in `LychrelBase10NoGo/receipt.json`).
- 33 of the 34 declarations selected by Comparator are 100% unconditional pure-kernel proofs: all-base (`b ≥ 2`) Lychrel induction, Lemma 2.1 global length growth, and outer `(0, 0)/(b - 1, b - 1)` impossibility; even-base (`b ≥ 2`) Theorem 1 band rigidity and outer rotation soundness; Base-10 Theorem 2 unique 4-cycle & period-8 quantization vs Base-6 self-loops; Base-10 `OUTER_PROP` Theorem 3 mod-9 quantization; Base-10 `2Λ ≤ p`; Base-10 no-go across all 10 strict-tree periods `p ∈ {1..7, 9, 10, 13}` and `21/22` of `p = 8`; 29-column (`p = 11`) and 53-column (`p = 12`) outer witnesses & buffer-one (`d_buf = 1`) long-walk exclusions (`base10_p11_0x665_no_long_junction_walk`, `base10_p12_streams_no_long_junction_walk`); and three concrete positive controls. Separately, the buffer-one junction soundness reduction at `p = 11` and `12` and the period-11 buffer-two center soundness reduction (`stepCenterPhases` / `isCenterHit`) are proved unconditionally in pure-kernel Lean 4 as supporting lemmas in `LychrelBase10NoGo/AllWidthObstruction.lean` (not counted among the 33 Comparator-selected declarations).
- The 34th Comparator-selected theorem (`base10_no_krun_template_le_15_nogo`) explicitly takes `HighStateAutomatonCerts10Spec` as a named hypothesis containing four purely atomic finite-automaton BFS reachability predicates (`outer_p8_p14_p15_empty`, `outer_p11_unique`, `outer_p12_unique`, `p11_center_empty`; selected high-state searches of `18,061–244,785` states within the `2,138`-necklace domain at `p ∈ {8, 11, 12, 14, 15}`, where `outer_p8_p14_p15_empty` ranges over all `22` period-8 representatives even though `base10_p8_non_alt01_outer_empty` already proves `21` unconditionally). External C/Python checks of these four reachability hypotheses are reported in the companion preprint (https://doi.org/10.5281/zenodo.24802023) and companion archive (https://mathdiscoveries.org/results/lychrel-base10-4run), but those external engines, receipts, and barrier notes are absent from this Lean repository snapshot and are reported external checks whose results cannot be independently confirmed from the supplied record. No claim in the ledger settles whether 196, or any base-10 integer, is Lychrel.

## Prior Work and Antecedents

- **C. W. Trigg**, *"Palindromes by Addition"* (`https://doi.org/10.1080/0025570X.1967.11975758`) — Early systematic study of base-10 reverse-and-add trajectories and the 196 Lychrel problem.
- **David J. Seal**, *"Proofs similar to base 2 for base 4, 11, 17 and 26 (Base-4 CYCLE2, 1996)"* (`https://www.mathpages.com/home/dseal.htm`) — Source of the base-4 1-run CYCLE2 family (1996), included here strictly as a positive calibration control (`seal_1996_base4_cycle2_closes`), which independently proves template validity and six-step closure on N with parameter shift three (`Valid` and `Closes 6 3`); palindrome avoidance across the six phases (and hence Lychrel behavior) is not proved by this compared theorem.
- **OEIS Foundation Inc.**, *"OEIS Sequence A058042: Trajectory of binary number 10110 under Reverse and Add in base 2"* (`https://oeis.org/A058042`) — Archival record of the classical binary 2-run Lychrel family (10 1^m 01 0^m)_2 (Duncan / Sprague / Brockhaus) included as positive calibration control `duncan_base2_tworun_lychrel`.

## Provenance and Review Status

Generated and checked by AI systems. Local Lean 4 kernel build, axiom-check, and specification-comparison results are recorded in `LychrelBase10NoGo/receipt.json` (no completed Palomar mechanical report is pinned here; package not yet submitted to the Palomar Registry). No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline upon submission.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
