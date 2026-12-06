# `LychrelBase10NoGo`: Base-10 Lychrel Multi-Run Carry-Transducer No-Go

Self-contained pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of `lychrel-base10-4run`: **Even-Base Band Rigidity (all even `b ≥ 2`, all `p ≥ 1`), Space-Time SFT Period-8 Quantization of `(01)^r` (Base 10 4-Cycle vs Base 6 Fixed Point), Mod-9 Inner-Block Charge & Slope Quantization, and All-Width `1 ≤ p ≤ 15` Carry-Transducer Obstruction**.

## Main Results Formalized

1. **Unfolded `k`-Run Periodic Templates, Lemma 2.1, Theorem 1 (Even-Base Band Rigidity), 5/33 Steady-State SCCs & Outer `(0, 0) / (b - 1, b - 1)` No-Go (`BandRigidity.lean`)**:
   - **Digit-Level Reverse-and-Add Semantics**: Base-`b` digit reversal `revNat b`, single reverse-and-add step `revAddStep b`, valid non-empty MSB-first digit words `ValidMSB b`, evaluation `ofDigitsMSB b` (bijective from canonical nonempty `ValidMSB b` words to positive natural numbers at `b ≥ 2`), 1-digit local carry stabilization (`addLSBAux_replicate_prop`, `addLSBAux_replicate_absorb`, `addLSBAux_replicate_gen`), and unfolded symbolic `k`-run (`k ≥ 1`) periodic templates `KRunTemplate` (`W_0(m) = A_0 d_1^{c_1 m + e_1} A_1 ⋯ A_{k-1} d_k^{c_k m + e_k} A_k` with arbitrary finite blocks `A_0, ..., A_k` of arbitrary widths `∈ ℕ`, arbitrary positive integer slopes `(c_1, ..., c_k) ∈ ℕ_{≥ 1}^k`, period `p ≥ 1`, and growth `Δ ≥ 1`).
   - **Lemma 2.1 (`global_growth_identity`)**: Unconditional proof that `(∑_{j=1}^k c_j) * Δ = ∑_{t=0}^{p-1} λ_t` with `λ_t ∈ {0, 1}`, hence `k * Δ ≤ Λ ≤ p`.
   - **Theorem 1 (`even_base_band_rigidity`, `palindromic_slope_band_rigidity`, `all_slope_band_rigidity` — 100% UNCONDITIONAL for ALL even `b ≥ 2` and ALL `p ≥ 1`)**:
     In every even base `b = 2 * h ≥ 2` and every period `p ≥ 1`, any closed outermost growing run pair `(u_t, v_t)` (even under non-palindromic slope vectors!) is locked at **every** phase `0 ≤ t ≤ p` to either:
     1. Extremal **`OUTER_PROP`**: `{u_t, v_t} = {0, b - 1}` (ruling out `(1, 8), (2, 7), (3, 6), (4, 5)` in Base 10 across all `p ≥ 1`), or
     2. Symmetric **`OUTER_SYM`**: `u_t = v_t = d_t` with `2 * d_t ≠ b - 1`, `d_{t+1} = symDigitMap b d_t`, and `(symDigitMap b)^[p] d_0 = d_0` (partitioning Base 10 into `0`, `9`, the period-2 firewall `{3, 6}`, and the 6-cycle `{1, 2, 4, 8, 7, 5}`).
     Under palindromic slope vectors `c_j = c_{k + 1 - j}`, every interior mirror-paired growing band `(j, k + 1 - j)` satisfies the same `PROP` vs `SYM` dichotomy (`palindromic_slope_band_rigidity`).
   - **Steady-State SCCs (`base10_two_run_sccs_verified`, `base10_four_run_sccs_verified`) & Outer Extremal No-Go (`outer_zero_zero_impossible`, `outer_max_max_impossible`)**:
     Pure-kernel verification of all `5` non-trivial 2-run SCCs (`12` states) and all `33` non-trivial 4-run SCCs (`144` states: `4 × 1 + 10 × 2 + 3 × 4 + 14 × 6 + 2 × 12`), plus unconditional all-period proofs across every base `b ≥ 2` and `p ≥ 1` that `(u_0, v_0) = (0, 0)` and `(u_0, v_0) = (b - 1, b - 1)` are impossible (`b^K`-divisibility / leading-digit contradiction).

2. **Theorem 2: Space-Time SFT Period-8 Quantization of `(01)^r` in Base 10 vs Base 6 Fixed Point (`SpaceTimeSFT.lean` — 100% UNCONDITIONAL for ALL `r ≥ 1`)**:
   - Formalizes the exact unfolded 3-column space-time Shift of Finite Type `P_0` (`b^2` states), `P_1` (`b^4` states), and `P_2` (`b^6` states; `1,000,000` tuples in Base 10) for carry-bit profiles `λ = (1, 0)^r` and `(0, 1)^r` (`p = 2 * r`, `2 * Λ = p`) **without** assuming `OUTER_PROP` or symmetric pairwords (`krun_alt10_induces_closed_p2_walk`, `krun_alt01_induces_closed_p2_walk`).
   - **Base-10 Unique 4-Cycle & `8 ∣ p` (`base10_alt01_sft_four_cycle`, `base10_alt01_eight_dvd_period`)**:
     Via kernel-verified condensation Lyapunov rank certificates (`rkP0`, `rkP1`, `rkP2`), proves 100% unconditionally that in Base 10 **every** closed walk in `P_2` is confined to the **unique directed 4-cycle**
     `((9, 8), (3, 2), (0, 0)) → ((9, 8), (3, 3), (5, 6)) → ((9, 8), (4, 4), (8, 9)) → ((9, 8), (7, 6), (7, 7)) → ((9, 8), (3, 2), (0, 0))`,
     forcing `4 ∣ r` and **`8 ∣ p`** for every closed Base-10 `k`-run template with `λ ∈ {(1, 0)^r, (0, 1)^r}` (unconditionally killing `(01)^r` at `p = 2, 6, 10, 14, 18, 22, ...` across all widths `|A_i| ∈ ℕ` and all `k ≥ 1`).
   - **Base-6 Period-1 Self-Loop Contrast (`base6_alt01_fixed_point_exists`, `base6_alt01_closed_walk_every_r`)**:
     Verifies the explicit self-looping vertices `((5, 4), (2, 1), (2, 2))` and `((5, 4), (2, 1), (2, 3))` in Base 6, proving closed `P_2` walks exist for **every** `r ≥ 1` in Base 6 (removing the 3-column SFT graph obstruction to `r = 6`, where `4 ∤ 6`; `base6_alt01_closed_walk_every_r` alone supplies no numerical template family).

3. **Theorem 3: Mod-9 Inner-Block Charge & Slope Quantization (`ModNineCharge.lean` — 100% UNCONDITIONAL for ALL `p ≥ 1`)**:
   - Formalizes `digitSumMod9`, `KRunTemplate.IsOuterProp10`, and the inner growing digit-sum slope `KRunTemplate.innerSlopeMod9` (`μ := ∑_{j=2}^{k-1} c_j d_j mod 9`).
   - **Unconditional Mod-9 Quantization (`mod9_slope_quantization`, `mod9_slope_quantization_nat`, `mod9_charge_quantization`)**:
     For every closed Base-10 `OUTER_PROP` `k`-run (`k ≥ 2`) template of period `p ≥ 1` and growth `Δ ≥ 1`, proves `((2 : ZMod 9) ^ p - 1) * μ = 0` (`((2 ^ p - 1) * μ) % 9 = 0`) and `((2 : ZMod 9) ^ p - 1) * S_9(W_0(m)) = μ * Δ` for all `m ≥ m_0`.
   - **Corollaries (`mod9_inner_slope_zero_of_odd`, `mod9_slope_mul_delta_zero_of_six_dvd`, `three_run_central_digit_forced_extremal_of_six_dvd`, `base10_p11_p12_stream_charges_verified`)**:
     1. When `Odd p`, `IsUnit ((2 : ZMod 9) ^ p - 1)` and `μ = 0` in `ZMod 9`.
     2. When `6 ∣ p` (`p = 6, 12, 18, 24, ...`), `(2 : ZMod 9) ^ p = 1` and **`μ * Δ = 0` in `ZMod 9` unconditionally** (independent of all finite blocks `A_0, ..., A_k`), forcing `d_0 ∈ {0, 9}` and killing all 8 central digits `{1, 2, 3, 4, 5, 6, 7, 8}` (including the `{3, 6}` firewall) for any 3-run `OUTER_PROP` template with `Nat.Coprime (c_2 * Δ) 9`.

4. **Theorem 4: Universal Carry-Transducer Semantics & All-Width `1 ≤ p ≤ 15` Obstruction (`AllWidthObstruction.lean`)**:
   - **Carry-Budget Inequality (`base10_two_lambda_le_period`, `base10_no_krun_period_1` — 100% UNCONDITIONAL for ALL `p ≥ 1`)**:
     Proves `2 * Λ ≤ p` (`2 * (∑_{j=1}^k c_j) * Δ ≤ p`) for every closed Base-10 `k`-run template, eliminating `p = 1` immediately and eliminating all `2,219` overflow necklaces with `2Λ > p` across `1 ≤ p ≤ 15`.
   - **Carry-Transducer Semantics & Rotation Soundness (`CarryTransducer`, `outerStep`, `junctionStep`, `ValidOuterWalk`, `ValidJunctionWalk`, `outer_rotation_soundness` — 100% UNCONDITIONAL)**:
     Proves every closed `k`-run template in any even base `b ≥ 2` induces a non-empty `ValidOuterWalk` from `outerRootState` to `isOuterAnyHit` on every cyclic rotation of its overflow vector.
   - **Pure-Kernel Exhaustion of 10 Complete Periods (`base10_no_krun_small_tree_periods` — 100% UNCONDITIONAL)**:
     Pure-kernel (`decide`, zero `native_decide`) exhaustion proving **no** closed Base-10 `k`-run template of **any** block widths exists at any period `p ∈ {1, 2, 3, 4, 5, 6, 7, 9, 10, 13}`, plus `21 / 22` of `p = 8` (`base10_p8_non_alt01_outer_empty`).
   - **Base-10 `p = 11, 12` Outer Witnesses, Strict-Tree Junction Elimination, & Positive Calibration Controls (`base10_p11_p12_outer_witnesses_verified`, `base10_p11_0x665_no_junction_walk`, `base10_p12_streams_no_junction_walk`, `seal_1996_base4_cycle2_verified`, `duncan_base2_tworun_verified`, `as4_base2_fourrun_zerodrift_verified`)**:
     Verifies genuine `ValidOuterWalk`s for the 29-column (`p = 11`) and 53-column (`p = 12`) `OUTER_PROP` witnesses, proves via strict-tree exhaustion that **no** `ValidJunctionWalk` of length `≥ 5` (`p = 11`) or `≥ 4` (`p = 12`) exists on any of the surviving streams (`d_buf = 1`, killing all `k ≥ 3` 3-run/4-run firewall templates and asymmetric `k = 2`), and verifies David Seal's (1996) Base-4 `CYCLE2` 1-run family (`p = 6, Δ = 3`), Duncan's Base-2 2-run family (`p = 4, Δ = 1`), and a base-2 family with two growing runs and a fixed zero-drift inner shield (`k = 2` growing runs plus constant-width inner `0^4, 1^4` runs, `p = 4, Δ = 1`).
   - **Master `1 ≤ p ≤ 15` All-Width No-Go (`base10_no_krun_template_le_15` / `base10_no_krun_template_le_15_nogo`)**:
     Combines the 33 unconditional Comparator-selected proofs above and supporting lemmas in `AllWidthObstruction.lean` (including buffer-one junction soundness at `p = 11` and `12`, and period-11 buffer-two center soundness `stepCenterPhases` / `isCenterHit`, not counted among the 33 Comparator-selected declarations) with the four purely atomic finite-automaton BFS predicates in `HighStateAutomatonCerts10Spec` (selected high-state searches of `18,061–244,785` states within the `2,138`-necklace domain at `p ∈ {8, 11, 12, 14, 15}`).

## File Layout

- `lean/Challenge.lean` & `lean/Solution.lean` — Palomar Comparator specification and re-export exposing all `34` compared theorems (`lean/comparator.json`).
- `lean/LychrelBase10NoGo.lean` — Root library re-exporting `Defs`, `BandRigidity`, `SpaceTimeSFT`, `ModNineCharge`, `AllWidthObstruction`, and `MainTheorems`.
- `lean/LychrelBase10NoGo/Defs.lean` — Shared specification definitions aligned verbatim with `Challenge.lean` for Palomar Comparator parity.
- `lean/LychrelBase10NoGo/BandRigidity.lean` — Digit-level reverse-and-add semantics, `KRunTemplate`, Lemma 2.1, **Theorem 1** (Even-Base Band Rigidity for all even `b ≥ 2, p ≥ 1`), 5/33 steady-state SCCs, and `(0, 0) / (b - 1, b - 1)` outer No-Go.
- `lean/LychrelBase10NoGo/SpaceTimeSFT.lean` — **Theorem 2**: unfolded 3-column space-time SFT `P_0, P_1, P_2`, Base-10 unique directed 4-cycle & `8 ∣ p`, and Base-6 period-1 self-loop contrast.
- `lean/LychrelBase10NoGo/ModNineCharge.lean` — **Theorem 3**: `digitSumMod9`, `KRunTemplate.innerSlopeMod9`, unconditional mod-9 charge & slope quantization, `Odd p` & `6 ∣ p` corollaries, and `p = 11, 12` exterior carry charges.
- `lean/LychrelBase10NoGo/AllWidthObstruction.lean` — **Theorem 4**: `CarryTransducer`, `base10_two_lambda_le_period`, `outer_rotation_soundness_strong`, `outer_rotation_soundness`, pure-kernel `p ∈ {1..7, 9, 10, 13}` + `p = 8` non-`(01)^4` exhaustion, 29-column (`p = 11`) and 53-column (`p = 12`) witnesses & strict-tree junction elimination, buffer-one junction soundness at `p = 11` and `12` and buffer-two center soundness at `p = 11`, 3 positive controls, and `base10_no_krun_template_le_15`.
- `lean/LychrelBase10NoGo/MainTheorems.lean` — Wrappers aligning all `34` compared theorem signatures in `Challenge.lean` (`krun_template_all_lychrel` through `base10_no_krun_template_le_15_nogo`).
- `lean/LychrelBase10NoGo/Sanity.lean` — 200 theorems in `Sanity.lean`: 81 affirmative definition tests, 81 negative definition tests, 27 non-vacuity witnesses, and 11 private helper theorems (covering all `81` non-Sort defs/inductives and all `27` binder-bearing compared theorems in `Challenge.lean`).
- `lean/LychrelBase10NoGo/Verify.lean` — Kernel `#print axioms` audit across 100% (`248 / 248`) of audited public theorems and lemmas in `LychrelBase10NoGo`.
- `lean/LychrelBase10NoGo/receipt.json` & `lean/LychrelBase10NoGo/fidelity.json` — Machine-checkable kernel verification receipt and statement-fidelity audit record.

## Theorem-to-Lean Mapping

| English Theorem / Claim | Lean Declaration | Module |
|---|---|---|
| Base-`b` reverse-and-add step, MSB evaluation & 1-digit carry stabilization | `revNat`, `revAddStep`, `ValidMSB`, `ofDigitsMSB`, `ofDigitsMSB_revAddWord`, `revAddStep_iterate_ofDigitsMSB`, `addLSBAux_replicate_prop`, `addLSBAux_replicate_absorb`, `addLSBAux_replicate_gen` | `BandRigidity.lean` |
| Unfolded `k`-run (`k ≥ 1`) periodic template `W_0(m)` & closure `W_p(m) = W_0(m + Δ)` | `KRunTemplate`, `KRunTemplate.Valid`, `KRunTemplate.Closes` | `BandRigidity.lean` |
| **Lemma 2.1** (Global length-growth identity `Δ ∑ c_j = ∑ λ_t`, `k Δ ≤ Λ ≤ p`) | `global_growth_identity` | `BandRigidity.lean` |
| **Theorem 1** (Even-Base Band Rigidity, ALL even `b ≥ 2, p ≥ 1`, arbitrary non-palindromic slopes) | `even_base_band_rigidity`, `all_slope_band_rigidity` | `BandRigidity.lean` |
| **Theorem 1 (Interior Dichotomy)** (Palindromic-slope paired interior band `PROP` vs `SYM`) | `palindromic_slope_band_rigidity` | `BandRigidity.lean` |
| Base-10 symmetric orbits (`0`, `9`, `{3, 6}`, `{1, 2, 4, 8, 7, 5}`) & 5/33 steady-state SCCs | `base10_symDigitMap_orbits`, `base10_two_run_sccs_verified`, `base10_four_run_sccs_verified` | `BandRigidity.lean` |
| **All-Period Outer Extremal No-Go** (Outer `(0, 0)` and `(b - 1, b - 1)` impossibility) | `outer_zero_zero_impossible`, `outer_max_max_impossible` | `BandRigidity.lean` |
| **Theorem 2 (Soundness)** (`λ = (1,0)^r` or `(0,1)^r` induces `r`-periodic closed walk in `P_2`) | `krun_alt10_induces_closed_p2_walk`, `krun_alt01_induces_closed_p2_walk` | `SpaceTimeSFT.lean` |
| **Theorem 2 (Base 10)** (`P_2` collapses to unique 4-cycle; `4 ∣ r` and **`8 ∣ p`** unconditionally) | `base10_alt01_sft_four_cycle`, `base10_alt01_eight_dvd_period` | `SpaceTimeSFT.lean` |
| **Theorem 2 (Base 6 Contrast)** (`((5,4),(2,1),(2,2))` self-loop; closed walks exist for ALL `r ≥ 1`) | `base6_alt01_fixed_point_exists`, `base6_alt01_closed_walk_every_r` | `SpaceTimeSFT.lean` |
| **Theorem 3** (`((2^p - 1) * μ) % 9 = 0` and `(2^p - 1) S_9(W_0(m)) ≡ μ Δ (mod 9)` for ALL `p ≥ 1`) | `mod9_slope_quantization`, `mod9_slope_quantization_nat`, `mod9_charge_quantization` | `ModNineCharge.lean` |
| **Theorem 3 Corollaries** (Base-10 `OUTER_PROP`: `Odd p ⇒ μ = 0`; `6 ∣ p ⇒ μ Δ = 0`; for `k = 3` and `coprime(c_2 · Δ, 9)`, killing central digits `d_2 ∈ {1..8}` incl. `{3, 6}`) | `mod9_inner_slope_zero_of_odd`, `mod9_slope_mul_delta_zero_of_six_dvd`, `three_run_central_digit_forced_extremal_of_six_dvd`, `base10_p11_p12_stream_charges_verified` | `ModNineCharge.lean` |
| All-period Base-10 carry budget `2 Λ ≤ p` & immediate `p = 1` No-Go | `base10_two_lambda_le_period`, `base10_no_krun_period_1` | `AllWidthObstruction.lean` |
| **Theorem 4 Step 1** (`outerStep` / `outerRootState` cyclic-rotation walk soundness for ALL even `b ≥ 2, p ≥ 1`) | `CarryTransducer`, `ValidOuterWalk`, `ValidJunctionWalk`, `stepCenterPhases`, `isCenterHit`, `outer_rotation_soundness_strong`, `outer_rotation_soundness` | `AllWidthObstruction.lean` |
| **Theorem 4A** (100% unconditional Base-10 No-Go across 10 complete periods `p ∈ {1..7, 9, 10, 13}` + `21/22` of `p = 8`) | `base10_no_krun_small_tree_periods`, `base10_p8_non_alt01_outer_empty` | `AllWidthObstruction.lean` |
| Base-10 29-column (`p = 11`) & 53-column (`p = 12`) `OUTER_PROP` walks + strict-tree `d_buf = 1` junction elimination (`k ≥ 3`, asym `k = 2`) | `base10_p11_p12_outer_witnesses_verified`, `base10_p11_p12_junction_trees_verified`, `slope_budget_p11_lambda4`, `slope_budget_p12_lambda3`, `base10_p11_0x665_no_junction_walk`, `base10_p12_streams_no_junction_walk` | `AllWidthObstruction.lean` |
| Positive calibration controls: Seal (1996) Base-4 `CYCLE2`, Duncan Base-2 2-run, and base-2 family with two growing runs and fixed inner shield | `seal_1996_base4_cycle2_verified`, `duncan_base2_tworun_verified`, `as4_base2_fourrun_zerodrift_verified` | `AllWidthObstruction.lean` |
| **Theorem 4 Master (`1 ≤ p ≤ 15`)** (All-width Base-10 `k`-run No-Go given the 4 atomic BFS predicates of `HighStateAutomatonCerts10Spec`, using supporting lemmas in `AllWidthObstruction.lean` for buffer-one junction soundness at `p = 11` and `12` and period-11 buffer-two center soundness) | `HighStateAutomatonCerts10Spec`, `base10_no_krun_template_le_15` | `AllWidthObstruction.lean` |

## Prior-Work Attribution

Following the prior-work review in the companion write-up:
- **David Seal (1996)** (and `taco-jpg/p196-algorithm` `UniformBandLeftEndsT24.md`, `HYBRID.md` §5, `periods33to48/FINAL.md`) is credited for the classic 13-digit Base-4 `CYCLE2` 1-run Lychrel family `(2133010213211 1^m 1113213003312)_4` (`seal_1996_base4_cycle2_verified`), included strictly as a positive calibration control.
- **Duncan / Sprague** is credited for the classic Base-2 2-run Lychrel family `(10 1^m 01 0^m)_2` (`duncan_base2_tworun_verified`).
- **`dew-web/lychrel-self-similar`** (Kusayama, 2026) is credited for 2-run `PROP` exhaustion (`p ≤ 23`) and 1-run uniform exhaustion (`p ≤ 22`).
- **`taco-jpg/p196-algorithm`** is credited for `2Λ ≤ p` (`CertificateCarryBudget.lean`, `REPORT_205` §7), 6-cycle mod-9 quantization (`REPORT_205`), folded-pairword `(01)^r ⇒ 8 ∣ p` (`EXTERIOR.md` §2), folded-pairword `K = 7` window-relaxation converter exclusions on `p11, p12, p22` (`NeutralBandNoCapAllPeriods.md`, `P11P12PeriodicLeftPartsNoCentre.md`), and companion exterior carry-charge congruences (`THEORY.md` Theorem 9 / Corollary 9a).
- **This formalization** contributes the unfolded digit-level non-palindromic-slope Even-Base Band Rigidity (Theorem 1), unfolded digit-pair depth-3 `(01)^r` SFT paired with the Base-6 period-1 self-loop survival mechanism (Theorem 2), direct all-`p` `OUTER_PROP` inner-slope mod-9 quantization killing `{3, 6}` at `6 ∣ p` (Theorem 3), 5/33 steady-state SCC classification & all-`p` `(0, 0) / (b - 1, b - 1)` outer No-Go, and unfolded strict-tree carry-transducer certificates across `1 ≤ p ≤ 15` (Theorem 4).

## Trust Boundary

1. **Zero Forbidden Constructs & Standard 3 Axioms Only**:
   - All `248` public theorems and lemmas audited in `Verify.lean` (including all `34` compared theorems in `Challenge.lean`) use strictly pure-kernel Lean 4 (`0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `unsafe`, `0` `implemented_by`, `0` `@[extern]`, `0` `native_decide`, `0` `set_option` in proved modules), depending strictly on a subset of `{propext, Classical.choice, Quot.sound}`.
2. **100% Unconditional Kernel Theorems (Zero External Certificate Hypotheses)**:
   - **33 of the 34 declarations selected by Comparator (`Challenge.lean`)** are **100% unconditional** in Lean's kernel: **Lemma 2.1 (`global_growth_identity`)**, **Theorem 1 (`even_base_band_rigidity`, `palindromic_slope_band_rigidity`, `all_slope_band_rigidity`)**, **outer `(0, 0) / (b - 1, b - 1)` No-Go (`outer_zero_zero_impossible`, `outer_max_max_impossible`)**, **Theorem 2 (`base10_alt01_sft_four_cycle`, `base10_alt01_eight_dvd_period`, `base6_alt01_fixed_point_exists`, `base6_alt01_closed_walk_every_r`)**, **Theorem 3 (`mod9_slope_quantization`, `mod9_charge_quantization`, and all `Odd p` / `6 ∣ p` corollaries)**, **Base-10 Carry-Budget `2Λ ≤ p` (`base10_two_lambda_le_period`, killing all `2,219` `2Λ > p` necklaces for `p ≤ 15` and `p = 1`)**, **Carry-Transducer Rotation Soundness (`outer_rotation_soundness`)**, **Theorem 4A (`base10_no_krun_small_tree_periods` for all 10 complete periods `p ∈ {1, 2, 3, 4, 5, 6, 7, 9, 10, 13}`) + `21/22` of `p = 8` (`base10_p8_non_alt01_outer_empty`)**, **29-column (`p = 11`) & 53-column (`p = 12`) `ValidOuterWalk` witnesses (`base10_p11_p12_outer_witnesses_verified`)**, **all `p = 11, 12` strict-tree `d_buf = 1` long-walk exclusions (`base10_p11_0x665_no_long_junction_walk`, `base10_p12_streams_no_long_junction_walk`)**, and **all 3 positive controls**. Separately, supporting lemmas proved unconditionally inside `AllWidthObstruction.lean` (not counted among the 33 Comparator-selected declarations) include the buffer-one junction soundness reduction at `p = 11` and `12`, the period-11 buffer-two center soundness reduction, `base10_two_run_sccs_verified` / `base10_four_run_sccs_verified`, `outerTreeSkipList10_sound`, and `junctionTreeEndTrueFast10_no_long_walk`.
3. **Explicit Purely Atomic Finite-Automaton Certificate Boundary (`HighStateAutomatonCerts10Spec`) in `base10_no_krun_template_le_15_nogo`**:
   - For the remaining cyclic/high-state finite-automaton BFS sweeps (selected high-state searches of `18,061` to `244,785` states within the `2,138`-necklace domain at `p ∈ {8, 11, 12, 14, 15}`), which exceed pure-kernel unmemoized tree `whnf` budgets without `native_decide`, `base10_no_krun_template_le_15_nogo` takes `hCert : HighStateAutomatonCerts10Spec` containing **four purely atomic finite-automaton BFS reachability predicates** (zero quantification over `KRunTemplate`, zero unformalized soundness assumptions):
     1. `outer_p8_p14_p15_empty`: outer-automaton emptiness across all `22` canonical `2Λ ≤ 8` end-`true` necklaces at `p = 8` (where `base10_p8_non_alt01_outer_empty` already proves `21` unconditionally, leaving `(01)^4` with `244,785` states as the additional case) and canonical `2Λ ≤ p` end-`true` necklaces at `p = 14` (`≤ 182,837` states) and `p = 15` (`≤ 33,089` states);
     2. `outer_p11_unique`: every `p = 11` canonical `2Λ ≤ 11` end-`true` outer hit occurs on `ov = base10P11Ov` (`0x470`, rotation by `7` of `0x47`) with `stEnd.phases = (junctionRootState 10 base10P11Ov base10P11ABits 0).phases` (`base10P11ABits` = `0x65c`, rotation by `7` of `0x665`; `≤ 29,537` states);
     3. `outer_p12_unique`: every `p = 12` canonical `2Λ ≤ 12` end-`true` outer hit occurs on `ov = base10P12Ov` (`0x888`, rotation by `9` of `0x111`) with `stEnd.phases = (junctionRootState 10 base10P12Ov aBits 0).phases` for some `aBits ∈ [base10P12ABits_5a9, base10P12ABits_95a, base10P12ABits_a95]` (rotations by `9` of `{0x5a9, 0x95a, 0xa95}`; `≤ 136,653` states);
     4. `p11_center_empty`: no `ValidJunctionWalk` on `(base10P11Ov, base10P11ABits, d_buf = 2)` hits `isCenterHit 10` (`23,924` states on rotated `0x470/0x65c`; `24,200` states on unrotated `0x47/0x665`, `0` hits in both).
   - External C/Python checks of these four reachability hypotheses are reported in the companion preprint (`https://doi.org/10.5281/zenodo.24802023`) and companion archive (`https://mathdiscoveries.org/results/lychrel-base10-4run`), but those external engines, receipts, and barrier notes are absent from this Lean repository snapshot; accordingly, they are reported external checks whose results cannot be independently confirmed from the supplied record.

## Build & Verification Commands

```bash
cd lean && lake build LychrelBase10NoGo
```
