# `TwoMirrors`: Formalization of Two Mirrors (`XO01`) — Pell Gate Lemma, Pronic-Pairing Equivalence, Modulo-4 Cycles, Pell-Level 4-Cycles, and Settled Neighbour Mirror Pairs

Unconditional Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the Two Mirrors discovery (internal project identifier `XO01`): the involution and permutation structure of `f = mirrorA ∘ mirrorD`, the modulo-4 cycle-length theorem, the Pell Gate Lemma and its three consequences (uniqueness of any runaway orbit, gate reduction, and pronic-pairing equivalence), concrete kernel-checked periodicity up to `g = 1681` (the original `PellGate.lean` milestone, since extended in `MaxLeanGates.lean` to `all_periodic_lt_g25 : ∀ n < g_25 = 3,441,313,796,169,221,281, IsPeriodic f n`), the universal Pell-level 4-cycle family (Phase-4 Lemma 6), and all three settled neighbour mirror pairs (triangular, pronic, and `4m^2`).

## Main Results Formalized

Let `mirrorA n = 2*s*(s + 1) - n` (`s = Nat.sqrt n`, reversing each square block `[s^2, (s+1)^2 - 1]`), `mirrorD n = (2*m + 1)^2 - n` (`m = Nat.sqrt (n / 2)`, reversing each doubled-square block `[2*m^2, 2*(m+1)^2 - 1]`), and `f n = mirrorA (mirrorD n)` with permutation wrapper `fEquiv : Equiv.Perm ℕ`.

1. **Involution, Fixed-Point, Wall, and Modulo-4 Structure (`Defs.lean`)**:
   - `mirrorA_involutive`, `mirrorD_involutive`, and `fEquiv : Equiv.Perm ℕ`.
   - `mirrorA_fixed_iff_pronic`: `mirrorA n = n ↔ IsPronic n`.
   - `mirrorD_no_fixed`: `∀ n, mirrorD n ≠ n`.
   - `no_exact_walls`: `∀ s m, 0 < m → s ^ 2 ≠ 2 * m ^ 2`.
   - `f_sub_mod_four`: `∀ n, ((f n : ℤ) - (n : ℤ)) % 4 = 3` (hence `f_no_fixed`).
   - `cycle_length_dvd_four`: `∀ n L, f^[L] n = n → 4 ∣ L` (Phase-4 Lemma 3).
2. **Pell Gate Lemma & Three Consequences (`PellGate.lean`)**:
   - Pell recurrence `(pellS k, pellM k)` starting at `(1, 1)` with `(s, m) ↦ (s + 2*m, s + m)`, proving `(pellS k : ℤ)^2 - 2*(pellM k : ℤ)^2 = (-1)^(k + 1)` (`pell_eq`) and strict monotonicity of `pellG k = min (pellS k ^ 2) (2 * pellM k ^ 2)` (`pellG_strictMono`).
   - **Pell Gate Lemma (`pell_gate_lemma`)**: For every `s, m ≥ 1` with `s^2 - 2*m^2 = ±1` and `g = min (s^2) (2*m^2)`, there is a unique `x < g` with `g ≤ f x`, a unique `y ≥ g` with `f y < g`, and `g` lies in the `ℤ`-orbit of both `x` and `y`.
   - **Orbit Separation (`orbit_separated_by_pell_gate`)**: Every `n` outside the `ℤ`-orbit of `g` stays wholly in `[0, g)` or wholly in `[g, ∞)` under all iterates of `f` and `f⁻¹`.
   - **Consequence 1 (`at_most_one_infinite_orbit`)**: Any two non-periodic starts lie in the same `ℤ`-orbit of `f`.
   - **Consequence 2 (`all_below_periodic_iff_gate_periodic`, `all_periodic_iff_all_pellG_periodic`)**: `(∀ n < g, IsPeriodic f n) ↔ IsPeriodic f g`, hence `(∀ n, IsPeriodic f n) ↔ (∀ k, IsPeriodic f (pellG k))`.
   - **Consequence 3 (`all_periodic_iff_every_pronic_pairs`, `at_most_one_unpaired_pronic`)**: Every `n : ℕ` is periodic iff every pronic pairs with a second distinct pronic under alternating `D, A, D, ...` swaps (`altStep`), and at most one pronic can fail to pair (Phase-4 Lemmas 1 & 2).
   - **Concrete Pell-level checks**: Pure-kernel proofs of `IsPeriodic f 1` (period 4), `IsPeriodic f 8` (period 28), `IsPeriodic f 49` (period 28), `IsPeriodic f 288` (period 128), and `IsPeriodic f 1681` (period 92); Gate Reduction (`all_below_periodic_iff_gate_periodic`) applied to the computed returns at `g = 288` and `g = 1681` then proves `all_periodic_lt_288 : ∀ n < 288, IsPeriodic f n` and `all_periodic_lt_1681 : ∀ n < 1681, IsPeriodic f n`.
3. **Pell-Level 4-Cycles & Settled Neighbour Pairs (`Neighbours.lean`)**:
   - **Lemma 6 (`pell_level_four_cycle`, `pellG_four_cycle_full`, `pellG_four_cycle`, `pell_four_cycle_g8`)**: At every Pell level `g = min (s^2) (2*m^2)`, the pronics `(g - 1)*g` and `(g + 1)*(g + 2)` pair in three swaps (`altStep 3 ((g - 1)*g) = (g + 1)*(g + 2)`) and form an exact 4-cycle of `f` (`p₀ < D(p₀) < f(p₀) < p₁`, including `56 → 79 → 90 → 65 → 56` at `g = 8`).
   - **Neighbour 1 (`triangular_all_periodic`)**: `mirrorA ∘ mirrorB` (triangular blocks `[t(t+1)/2, (t+1)(t+2)/2 - 1]`) has infinitely many exact square-triangular walls `(pellS k * pellM k)^2 = tri (pellG k)`, so every `n : ℕ` is periodic.
   - **Neighbour 2 (`pronic_no_periodic`)**: `mirrorA ∘ mirrorC` (pronic blocks `[s(s+1), (s+1)(s+2) - 1]`) increases `pronicPhi n = (n - s^2) - s` by `1` at every step, so no `n : ℕ` is periodic.
   - **Neighbour 3 (`quadSquare_all_periodic`)**: `mirrorA ∘ mirror4` (`4*m^2` blocks) has exact walls at every `4*m^2 = (2*m)^2`, so every `n : ℕ` is periodic.

## File Layout

- `TwoMirrors.lean` — Root library file re-exporting all modules.
- `TwoMirrors/Defs.lean` — Faithful mirror definitions, involutions, fixed-point and irrationality lemmas, `fEquiv`, dihedral conjugation, modulo-4 step and cycle-length theorems, bounded-orbit periodicity, and verified structural-recursion evaluator `isqrtAux` / `checkOrbitFast`.
- `TwoMirrors/PellGate.lean` — Pell recurrence, Pell Gate Lemma (both sign cases), orbit separation, uniqueness of any infinite orbit, gate reduction, pronic-pairing equivalence, and kernel-checked concrete Pell-level periodicity up to `g = 1681` (the current frontier `all_periodic_lt_g25` lives in `MaxLeanGates.lean`).
- `TwoMirrors/Neighbours.lean` — Pell-level 4-cycle theorem (Lemma 6) and the three settled neighbour mirror pairs (`mirrorB`, `mirrorC`, `mirror4`).
- `TwoMirrors/Verify.lean` — Kernel axiom audit: `347` explicitly listed `#print axioms` queries, one for each public `theorem` / `lemma` declared in the 12 `TwoMirrors.*` modules of the `TwoMirrors` import closure. Private helper lemmas, the theorems of `TwoMirrors/Sanity.lean` (outside that closure), and `Challenge.lean` / `Solution.lean` are not queried there.
- `TwoMirrors/receipt.json` — Fail-closed verification receipt from the build-time axiom check.

## Theorem-to-Lean Mapping

| English statement | Lean declaration | Module |
|---|---|---|
| `mirrorA` and `mirrorD` are involutions; `fEquiv : Equiv.Perm ℕ` | `mirrorA_involutive`, `mirrorD_involutive`, `fEquiv` | `Defs.lean` |
| Fixed points of `mirrorA` are exactly pronics; `mirrorD` has no fixed points | `mirrorA_fixed_iff_pronic`, `mirrorD_no_fixed` | `Defs.lean` |
| No exact walls between squares and doubled squares (`s^2 ≠ 2*m^2` for `m > 0`) | `no_exact_walls` | `Defs.lean` |
| Every step satisfies `f n - n ≡ 3 (mod 4)` (no fixed points) | `f_sub_mod_four`, `f_no_fixed` | `Defs.lean` |
| Every cycle of `f` has length divisible by 4 (Phase-4 Lemma 3) | `cycle_length_dvd_four` | `Defs.lean` |
| Verified binary `isqrtAux` and bounded orbit checker `checkOrbitFast` | `isqrtAux_eq_sqrt`, `checkOrbitFast_sound` | `Defs.lean` |
| Pell recurrence identity `(pellS k)^2 - 2*(pellM k)^2 = (-1)^(k+1)` and unboundedness of `pellG` | `pell_eq`, `pellG_strictMono`, `exists_pellG_gt` | `PellGate.lean` |
| **Pell Gate Lemma** (unique exit, unique entrance, both in `ℤ`-orbit of `g`) | `pell_gate_case_pos`, `pell_gate_case_neg`, `pell_gate_lemma` | `PellGate.lean` |
| Orbit separation by a Pell gate `g` | `orbit_separated_by_pell_gate` | `PellGate.lean` |
| **At most one runaway orbit**: any two non-periodic starts share a `ℤ`-orbit | `at_most_one_infinite_orbit` | `PellGate.lean` |
| **Gate Reduction**: `(∀ n < g, IsPeriodic f n) ↔ IsPeriodic f g` (and global `pellG` form) | `all_below_periodic_iff_gate_periodic`, `all_periodic_iff_all_pellG_periodic` | `PellGate.lean` |
| **Pronic-Pairing Equivalence** & at most one unpaired pronic (Phase-4 Lemmas 1 & 2) | `pronic_pairs_iff_periodic`, `infinite_orbit_has_unique_pronic`, `at_most_one_unpaired_pronic`, `all_periodic_iff_every_pronic_pairs` | `PellGate.lean` |
| Concrete Pell-level periodicity for `g = 1, 8, 49, 288, 1681` and `∀ n < 1681, IsPeriodic f n` | `isPeriodic_pellG_0`..`isPeriodic_pellG_4`, `all_periodic_lt_288`, `all_periodic_lt_1681` | `PellGate.lean` |
| **Phase-4 Lemma 6**: Pell-level 4-cycle pairing `(g-1)g` and `(g+1)(g+2)` in 3 swaps (`g = 8`: `56 → 79 → 90 → 65 → 56`) | `pell_product_identity`, `pell_level_four_cycle`, `pellG_four_cycle_full`, `pellG_four_cycle`, `pell_four_cycle_g8` | `Neighbours.lean` |
| **Neighbour 1 (triangular `mirrorB`)**: infinitely many square-triangular walls ⇒ every `n` periodic | `mirrorB_involutive`, `sqTri_eq`, `exists_sqTri_gt`, `triangular_all_periodic` | `Neighbours.lean` |
| **Neighbour 2 (pronic `mirrorC`)**: `pronicPhi` increases by 1 per step ⇒ no `n` periodic | `mirrorC_involutive`, `mirrorA_mirrorC_formula`, `pronicPhi_step`, `pronic_no_periodic` | `Neighbours.lean` |
| **Neighbour 3 (`4*m^2` `mirror4`)**: exact walls at `4*m^2` ⇒ every `n` periodic | `mirror4_involutive`, `quadSquare_all_periodic` | `Neighbours.lean` |

## Trust Boundary & Honest Scope

- **Axioms**: Every theorem depends ONLY on Lean 4's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`/`implemented_by`/`@[extern]`, and zero `native_decide` (`Lean.ofReduceBool` and `Lean.trustCompiler` are absent).
- **Kernel evaluation**: Concrete small checks (`mirrorA_examples`, `mirrorD_examples`, `pell_four_cycle_g8`, and `f_iter_*` up to `g = 1681` in `PellGate.lean`) are verified inside the Lean 4 kernel via the proved-sound structural-recursion `isqrtAux` / `checkOrbitFast` bridge without `native_decide`. The larger gate results in `MaxLeanGates.lean` use a different method: Euclidean meander certificates (`MaxLeanGatesCert.lean`) checked through the soundness theorem `checkGateChain_sound` (`MaxLeanMeander.lean`) give the exact gate orbits `g_1..g_15` (indexing `g_k = pellG (k - 1)`, so `g_1 = 1`, `g_5 = 1681` and `g_15 = 76,069,501,249`); at level 25 a right-half certificate and `isPeriodic_of_rightNeg_half` give periodicity of the gate `g_25` alone, and `all_periodic_lt_g25` then follows by Pell gate reduction (`all_below_periodic_iff_gate_periodic`), with no separate orbit computation for levels 16 to 24.
- **Open conjecture & external computation**: The universal Two Mirrors conjecture (`∀ n : ℕ, IsPeriodic f n`, equivalently every pronic pairs / every Pell level returns) remains **OPEN** and is NOT claimed or assumed here. The Phase-4 computer-assisted check up to the 1000th Pell level `g_1000 ≈ 8.9 × 10^764` (via block-cancelling C/Python programs) is a reported external computation: its programs and outputs are not shipped or pinned in this package, it has not been audited here, and no claim of this package depends on it; inside Lean we unconditionally certify periodicity below `g_25 = 3,441,313,796,169,221,281` (`all_periodic_lt_g25`, `MaxLeanGates.lean`); the earlier milestone `all_periodic_lt_1681` (below `g_5 = pellG 4 = 1681`, `PellGate.lean`) is retained as a compared theorem.
