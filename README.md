# Base-10 Lychrel Multi-Run Carry-Transducer No-Go (Theorems 1–4)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Planned companion page (not yet published):** https://mathdiscoveries.org/results/lychrel-base10-4run
- **Planned standalone repository (not yet published):** https://github.com/mathdiscoveries/lychrel-base10-4run
- **Current catalog location:** `findings/lychrel-base10-4run/lean` (`published_on_site: false`, `github_repo: null`, `palomar_status: not_submitted`, `paper.status: none`)
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Scope and Trust Boundary

- `Challenge.lean` and `Solution.lean` expose 34 compared theorems (`comparator.json`) across 11 `.lean` files, audited with `LychrelBase10NoGo/Verify.lean` (`248` declarations) and `LychrelBase10NoGo/Sanity.lean` (`200` theorems in `Sanity.lean`: `81` affirmative definition tests, `81` negative definition tests, `27` non-vacuity witnesses, and `11` private helper theorems; `0 sorry` in proved modules, `0 native_decide`, standard axioms `propext`, `Quot.sound`, `Classical.choice` only).
- 33 of 34 compared theorems are 100% unconditional pure-kernel proofs: all-base (`b ≥ 2`) Lychrel induction, Lemma 2.1 global length growth, and outer `(0, 0)/(b - 1, b - 1)` impossibility; even-base (`b ≥ 2`) Theorem 1 band rigidity and outer rotation soundness; Base-10 Theorem 2 unique 4-cycle & period-8 quantization vs Base-6 self-loops; Base-10 `OUTER_PROP` Theorem 3 mod-9 quantization; Base-10 `2Λ ≤ p`; Base-10 no-go across all 10 strict-tree periods `p ∈ {1..7, 9, 10, 13}` and `21/22` of `p = 8`; 29-column (`p = 11`) and 53-column (`p = 12`) outer witnesses & buffer-one (`d_buf = 1`) junction eliminations; and three concrete positive controls. Buffer-one junction soundness at `p = 11` and `12`, and buffer-two center soundness at `p = 11` (`stepCenterPhases` / `isCenterHit`), are proved unconditionally in pure-kernel Lean 4.
- The 34th theorem (`base10_no_krun_template_le_15_nogo`) explicitly takes `HighStateAutomatonCerts10Spec` as a named hypothesis containing four purely atomic finite-automaton BFS reachability predicates (`outer_p8_p14_p15_empty`, `outer_p11_unique`, `outer_p12_unique`, `p11_center_empty`; selected high-state searches of `18,061–244,785` states within the `2,138`-necklace domain at `p ∈ {8, 11, 12, 14, 15}`, where `outer_p8_p14_p15_empty` ranges over all `22` period-8 representatives even though `C25` already handles `21`; documented in `../BARRIERS.md`). No claim in the ledger settles whether 196, or any base-10 integer, is Lychrel.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Batch #70 compiled the package and the Palomar Comparator matched 34/34 statements; no Palomar Registry submission has been filed yet (`palomar_status: not_submitted`). Once submitted, independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
