/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors.Defs
public import TwoMirrors.PellGate
public import TwoMirrors.Neighbours
public import TwoMirrors.MaxLeanMeanderEngine
public import TwoMirrors.MaxLeanMeander
public import TwoMirrors.MaxLeanLeakEngine
public import TwoMirrors.MaxLeanLeak
public import TwoMirrors.MaxLeanGatesCert
public import TwoMirrors.MaxLeanGates
public import TwoMirrors.MaxLeanCensusCert
public import TwoMirrors.MaxLeanCensus

import Mathlib.Tactic

/-!
# Full Pure-Kernel Formalization of `two-mirrors` (`TwoMirrors.MaxLean`, 11/11 Unconditional)

Top-level facade uniting the Draft-1 Lean 4 library (`TwoMirrors`, 10/11 claims) with the
complete unconditional pure-kernel formalization of Claim 11 (**Proposition 12**,
`prop:compute-checks`), elevating `#34 two-mirrors` from `10/11` to **`11/11` (100% of all
proved claims)** with zero `sorry`, zero `native_decide`, and standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`) ONLY:

1. **Item 1 (`MaxLeanGates`, `MaxLeanGatesCert`)**: Exact gate-orbit periods (with exact
   minimality), exact orbit minima/maxima, and exact pronic pairs for all 15 Pell levels
   `g_1..g_15` (Table 1, `gate_orbit_1`..`gate_orbit_15`), plus `all_periodic_lt_g15`
   (`∀ n < 76,069,501,249, IsPeriodic f n`, by Gate Reduction from the computed `g_15` orbit).
2. **Item 2 (`MaxLeanCensus`, `MaxLeanCensusCert`)**: Full cycle census on `[0, 100,000]`
   (`census_AD_100000`: exactly `450` cycles, every length divisible by `4` and `≤ 4,392`,
   longest cycle `[65,537, 77,256]` of length `4,392` in `longest_cycle_100000`, unique
   largest `max/min` ratio `47/2 = 23.5` on the 28-cycle `[2, 47]` in `cycle_of_2_full`).
3. **Item 3 (`MaxLeanLeak`, `MaxLeanLeakEngine`)**: Exact leak profile on `[1, 100,000]`
   (`leak_profile_100000_pellG`: `1 ≤ leak x ≤ 496`, maximum `496` at `x = 99,954`, and
   `leak x = 1` at precisely the 14 integers `g_k, g_k + 1` for `k = 1..7`).
4. **Item 4 (`MaxLeanCensus`, `MaxLean`)**: Full `A ∘ B` cycle census on `[0, 100,000]`
   (`census_AB_100000`: exactly `727` cycles), universal `A ∘ C` formula & invariant step
   (`mirrorA_mirrorC_formula`, `pronicPhi_step`), universal `A ∘ M_4` block confinement
   (`quadSquare_block_confined`), and concrete cross-checks (`f_first_25`, `cycle_of_0`,
   `neighbour_AC_orbit_10`, `sqTri_walls_first_5`, `pell_four_cycles_first_6`).
5. **Bonus Pure-Kernel Extensions (`two_mirrors_max_lean_extensions`)**:
   - `all_periodic_lt_g25`: every `n < g_25 = 3,441,313,796,169,221,281` is periodic under `f`
     (Gate Reduction from the certified periodicity of the gate `g_25`).
   - `leak_profile_2000000_pellG`: exact leak profile on `[1, 2,000,000]` (`1 ≤ leak x ≤ 2,258`,
     maximum at `x = 1,994,266`, `leak x = 1` at precisely the 18 integers `g_k, g_k + 1`
     for `k = 1..9`).
-/

@[expose] public section

namespace TwoMirrors

/-- Universal block confinement for Neighbour 3 (`mirrorA ∘ mirror4`): every `n : ℕ` stays
inside its own quad-square block `[4*m^2, 4*(m+1)^2 - 1]`. -/
theorem quadSquare_block_confined (n : ℕ) :
    let m := Nat.sqrt (n / 4)
    4 * m ^ 2 ≤ (mirrorA ∘ mirror4) n ∧ (mirrorA ∘ mirror4) n < 4 * (m + 1) ^ 2 := by
  intro m
  have hm : 4 * m ^ 2 ≤ n ∧ n < 4 * (m + 1) ^ 2 := sqrt_div_four_eq_iff.mp rfl
  have h4 := mirror4_mem_block hm.1 hm.2
  have hwall_lo : 4 * m ^ 2 = (2 * m) ^ 2 := by ring
  have hwall_hi : 4 * (m + 1) ^ 2 = (2 * (m + 1)) ^ 2 := by ring
  constructor
  · by_contra hlt
    push Not at hlt
    have hlt' : mirrorA (mirror4 n) < (2 * m) ^ 2 := by
      rw [← hwall_lo]
      exact hlt
    have hlt4 := (mirrorA_lt_sq_iff (mirror4 n) (2 * m)).mp hlt'
    omega
  · change mirrorA (mirror4 n) < 4 * (m + 1) ^ 2
    rw [hwall_hi, mirrorA_lt_sq_iff, ← hwall_hi]
    exact h4.2

/-- Exact leak profile on `[1, 100,000]` stated directly in terms of `pellG 0..6`:
`1 ≤ leak x ≤ 496`, maximum `496` at `x = 99,954`, and `leak x = 1` occurs at precisely the
14 distinct integers `pellG k` and `pellG k + 1` (`k = 0..6`). -/
theorem leak_profile_100000_pellG :
    let L :=
      [pellG 0, pellG 0 + 1, pellG 1, pellG 1 + 1, pellG 2, pellG 2 + 1,
       pellG 3, pellG 3 + 1, pellG 4, pellG 4 + 1, pellG 5, pellG 5 + 1,
       pellG 6, pellG 6 + 1]
    L.length = 14 ∧ L.Nodup ∧
    (∀ x, 1 ≤ x → x ≤ 100000 → 1 ≤ leak x) ∧
    (∀ x, 1 ≤ x → x ≤ 100000 → leak x ≤ 496) ∧
    (1 ≤ 99954 ∧ 99954 ≤ 100000 ∧ leak 99954 = 496) ∧
    (∀ x, 1 ≤ x → x ≤ 100000 → (leak x = 1 ↔ x ∈ L)) := by
  intro L
  obtain ⟨hmin, hmax, hatt, hmem⟩ := leak_profile_100000
  rw [leak1List100k_eq_pellG] at hmem
  exact ⟨by decide, by decide, hmin, hmax, hatt, hmem⟩

/-- Extended leak profile on `[1, 2,000,000]` stated directly in terms of `pellG 0..8`:
`1 ≤ leak x ≤ 2,258`, maximum `2,258` at `x = 1,994,266`, and `leak x = 1` occurs at precisely
the 18 distinct integers `pellG k` and `pellG k + 1` (`k = 0..8`). -/
theorem leak_profile_2000000_pellG :
    let L :=
      [pellG 0, pellG 0 + 1, pellG 1, pellG 1 + 1, pellG 2, pellG 2 + 1,
       pellG 3, pellG 3 + 1, pellG 4, pellG 4 + 1, pellG 5, pellG 5 + 1,
       pellG 6, pellG 6 + 1, pellG 7, pellG 7 + 1, pellG 8, pellG 8 + 1]
    L.length = 18 ∧ L.Nodup ∧
    (∀ x, 1 ≤ x → x ≤ 2000000 → 1 ≤ leak x) ∧
    (∀ x, 1 ≤ x → x ≤ 2000000 → leak x ≤ 2258) ∧
    (1 ≤ 1994266 ∧ 1994266 ≤ 2000000 ∧ leak 1994266 = 2258) ∧
    (∀ x, 1 ≤ x → x ≤ 2000000 → (leak x = 1 ↔ x ∈ L)) := by
  intro L
  obtain ⟨hmin, hmax, hatt, hmem⟩ := leak_profile_2000000
  rw [leak1List2M_eq_pellG] at hmem
  exact ⟨by decide, by decide, hmin, hmax, hatt, hmem⟩

/-- Bundle of all 15 exact Pell-level gate orbits (`g_1..g_15`, Table 1 of Draft 1) together with
the unconditional periodicity theorem `∀ n < 76,069,501,249, IsPeriodic f n`. -/
theorem gate_orbits_1_to_15 :
    (pellG 0 = 1 ∧ PellGateOrbitSpec 1 4 0 6 0 6) ∧
    (pellG 1 = 8 ∧ PellGateOrbitSpec 8 28 2 47 2 12) ∧
    (pellG 2 = 49 ∧ PellGateOrbitSpec 49 28 19 161 30 132) ∧
    (pellG 3 = 288 ∧ PellGateOrbitSpec 288 128 204 390 210 342) ∧
    (pellG 4 = 1681 ∧ PellGateOrbitSpec 1681 92 1473 1905 1640 1722) ∧
    (pellG 5 = 9800 ∧ PellGateOrbitSpec 9800 472 8507 10812 8556 10100) ∧
    (pellG 6 = 57121 ∧ PellGateOrbitSpec 57121 548 55809 59528 56406 57360) ∧
    (pellG 7 = 332928 ∧ PellGateOrbitSpec 332928 1272 327200 347763 331200 335820) ∧
    (pellG 8 = 1940449 ∧ PellGateOrbitSpec 1940449 8588 1905161 1948134 1908542 1947420) ∧
    (pellG 9 = 11309768 ∧ PellGateOrbitSpec 11309768 6788 11262869 11356760 11286240 11333322) ∧
    (pellG 10 = 65918161 ∧ PellGateOrbitSpec 65918161 99556 65762890 66238781 65877572 66235182) ∧
    (pellG 11 = 384199200 ∧ PellGateOrbitSpec 384199200 11048 383824187 384472463 383905242 384258006) ∧
    (pellG 12 = 2239277041 ∧ PellGateOrbitSpec 2239277041 862132 2237008528 2241544865 2238188790 2239986912) ∧
    (pellG 13 = 13051463048 ∧ PellGateOrbitSpec 13051463048 169552 13049278148 13054368031 13050891840 13053633756) ∧
    (pellG 14 = 76069501249 ∧ PellGateOrbitSpec 76069501249 399692 76064224545 76078849198 76065915800 76073086782) ∧
    (∀ n < 76069501249, IsPeriodic f n) :=
  ⟨gate_orbit_1, gate_orbit_2, gate_orbit_3, gate_orbit_4, gate_orbit_5,
   gate_orbit_6, gate_orbit_7, gate_orbit_8, gate_orbit_9, gate_orbit_10,
   gate_orbit_11, gate_orbit_12, gate_orbit_13, gate_orbit_14, gate_orbit_15,
   all_periodic_lt_g15⟩

/-- **Complete Proposition 12 (`prop:compute-checks`, Claim 11/11 — 100% Pure-Kernel Lean 4)**:
Discharges every computational item formerly checked only by `recompute.py` unconditionally
inside Lean 4's pure kernel (`0 sorry`, `0 native_decide`, standard 3 axioms only):
1. All 15 Pell-level gate orbits `g_1..g_15` close with exact lengths, extrema, and pronic
   pairs, yielding `∀ n < 76,069,501,249, IsPeriodic f n`.
2. Full `A ∘ D` cycle census on `[0, 100,000]` (`450` cycles, every length divisible by `4` and
   `≤ 4,392`, longest cycle `[65,537, 77,256]` of length `4,392`, unique max ratio `47/2` on
   the 28-cycle `[2, 47]`).
3. Exact leak profile on `[1, 100,000]` (`1 ≤ leak x ≤ 496`, max `496` at `99,954`, and
   `leak x = 1` at precisely the 14 integers `pellG k, pellG k + 1` for `k = 0..6`).
4. Full `A ∘ B` cycle census on `[0, 100,000]` (`727` cycles), the universal `pronicPhi` step
   `+1` for the `A ∘ C` neighbour (this bundle states only the `pronicPhi` increment; the full
   universal `A ∘ C` formula is the separately compared theorem `mirrorA_mirrorC_formula`),
   universal `A ∘ M_4` quad-square block confinement, and all concrete
   cross-checks (`f(0..24)`, 4-cycle of `0`, `A ∘ C` orbit of `10`, first 5 square-triangular
   walls, and first 6 Pell-level 4-cycles). -/
theorem prop_compute_checks_complete :
    -- Item 1: gate orbits g_1..g_15 + periodicity below g_15 = 76,069,501,249
    ((pellG 0 = 1 ∧ PellGateOrbitSpec 1 4 0 6 0 6) ∧
     (pellG 1 = 8 ∧ PellGateOrbitSpec 8 28 2 47 2 12) ∧
     (pellG 2 = 49 ∧ PellGateOrbitSpec 49 28 19 161 30 132) ∧
     (pellG 3 = 288 ∧ PellGateOrbitSpec 288 128 204 390 210 342) ∧
     (pellG 4 = 1681 ∧ PellGateOrbitSpec 1681 92 1473 1905 1640 1722) ∧
     (pellG 5 = 9800 ∧ PellGateOrbitSpec 9800 472 8507 10812 8556 10100) ∧
     (pellG 6 = 57121 ∧ PellGateOrbitSpec 57121 548 55809 59528 56406 57360) ∧
     (pellG 7 = 332928 ∧ PellGateOrbitSpec 332928 1272 327200 347763 331200 335820) ∧
     (pellG 8 = 1940449 ∧ PellGateOrbitSpec 1940449 8588 1905161 1948134 1908542 1947420) ∧
     (pellG 9 = 11309768 ∧ PellGateOrbitSpec 11309768 6788 11262869 11356760 11286240 11333322) ∧
     (pellG 10 = 65918161 ∧ PellGateOrbitSpec 65918161 99556 65762890 66238781 65877572 66235182) ∧
     (pellG 11 = 384199200 ∧ PellGateOrbitSpec 384199200 11048 383824187 384472463 383905242 384258006) ∧
     (pellG 12 = 2239277041 ∧ PellGateOrbitSpec 2239277041 862132 2237008528 2241544865 2238188790 2239986912) ∧
     (pellG 13 = 13051463048 ∧ PellGateOrbitSpec 13051463048 169552 13049278148 13054368031 13050891840 13053633756) ∧
     (pellG 14 = 76069501249 ∧ PellGateOrbitSpec 76069501249 399692 76064224545 76078849198 76065915800 76073086782) ∧
     (∀ n < 76069501249, IsPeriodic f n)) ∧
    -- Item 2: A ∘ D cycle census on [0, 100,000], longest cycle, and max-ratio cycle [2, 47]
    ((∃ S : Finset ℕ,
        S.card = 450 ∧
        (∀ m ∈ S, IsCycleMax mirrorA_involutive mirrorD_involutive m) ∧
        (∀ m₁ ∈ S, ∀ m₂ ∈ S, (∃ z : ℤ, (fEquiv ^ z) m₁ = m₂) → m₁ = m₂) ∧
        (∀ m ∈ S, ∃ z : ℤ, (fEquiv ^ z) m ≤ 100000) ∧
        (∀ v ≤ 100000, ∃! m, m ∈ S ∧ ∃ z : ℤ, (fEquiv ^ z) m = v) ∧
        (∀ m ∈ S, ∃ L, 0 < L ∧ 4 ∣ L ∧ L ≤ 4392 ∧ f^[L] m = m) ∧
        (∀ m ∈ S, (∀ z : ℤ, 0 < (fEquiv ^ z) m) →
          m = 47 ∨ ∀ z : ℤ, 2 * m < 47 * (fEquiv ^ z) m)) ∧
     (f^[4392] 65537 = 65537 ∧
      (∀ j, 0 < j → j < 4392 → f^[j] 65537 ≠ 65537) ∧
      (∀ z : ℤ, 65537 ≤ (fEquiv ^ z) 65537 ∧ (fEquiv ^ z) 65537 ≤ 77256) ∧
      (∃ z : ℤ, (fEquiv ^ z) 65537 = 77256)) ∧
     (f^[28] 2 = 2 ∧
      (∀ j, 0 < j → j < 28 → f^[j] 2 ≠ 2) ∧
      (∀ z : ℤ, 2 ≤ (fEquiv ^ z) 2 ∧ (fEquiv ^ z) 2 ≤ 47) ∧
      (∃ z : ℤ, (fEquiv ^ z) 2 = 47) ∧
      f^[14] 2 = 12 ∧ IsPronic 2 ∧ IsPronic 12)) ∧
    -- Item 3: exact leak profile on [1, 100,000]
    (let L :=
       [pellG 0, pellG 0 + 1, pellG 1, pellG 1 + 1, pellG 2, pellG 2 + 1,
        pellG 3, pellG 3 + 1, pellG 4, pellG 4 + 1, pellG 5, pellG 5 + 1,
        pellG 6, pellG 6 + 1]
     L.length = 14 ∧ L.Nodup ∧
     (∀ x, 1 ≤ x → x ≤ 100000 → 1 ≤ leak x) ∧
     (∀ x, 1 ≤ x → x ≤ 100000 → leak x ≤ 496) ∧
     (1 ≤ 99954 ∧ 99954 ≤ 100000 ∧ leak 99954 = 496) ∧
     (∀ x, 1 ≤ x → x ≤ 100000 → (leak x = 1 ↔ x ∈ L))) ∧
    -- Item 4: universal involutions/mod-4/neighbours + 727 A ∘ B cycles + concrete checks
    ((Function.Involutive mirrorA ∧ Function.Involutive mirrorD ∧
      (∀ n, mirrorA n = n ↔ IsPronic n) ∧ (∀ n, mirrorD n ≠ n) ∧
      (∀ n, ((f n : ℤ) - (n : ℤ)) % 4 = 3)) ∧
     (∃ S : Finset ℕ,
        S.card = 727 ∧
        (∀ m ∈ S, IsCycleMax mirrorA_involutive mirrorB_involutive m) ∧
        (∀ m₁ ∈ S, ∀ m₂ ∈ S, (∃ z : ℤ, (fTriEquiv ^ z) m₁ = m₂) → m₁ = m₂) ∧
        (∀ m ∈ S, ∃ z : ℤ, (fTriEquiv ^ z) m ≤ 100000) ∧
        (∀ v ≤ 100000, ∃! m, m ∈ S ∧ ∃ z : ℤ, (fTriEquiv ^ z) m = v)) ∧
     (∀ n : ℕ, pronicPhi ((mirrorA ∘ mirrorC) n) = pronicPhi n + 1) ∧
     (∀ n : ℕ, let m := Nat.sqrt (n / 4)
        4 * m ^ 2 ≤ (mirrorA ∘ mirror4) n ∧ (mirrorA ∘ mirror4) n < 4 * (m + 1) ^ 2) ∧
     ((List.range 25).map f =
        [3, 0, 5, 6, 7, 8, 1, 2, 23, 24, 9, 10, 11, 12, 13, 14, 15, 4, 29, 30, 31, 32, 33, 34, 35]) ∧
     (f 0 = 3 ∧ f 3 = 6 ∧ f 6 = 1 ∧ f 1 = 0 ∧ f^[4] 0 = 0) ∧
     ((mirrorA ∘ mirrorC) 10 = 5 ∧ (mirrorA ∘ mirrorC) 5 = 2 ∧
      (mirrorA ∘ mirrorC) 2 = 7 ∧ (mirrorA ∘ mirrorC) 7 = 14 ∧ (mirrorA ∘ mirrorC) 14 = 23) ∧
     ((List.range 5).map (fun k => (pellS k * pellM k) ^ 2) = [1, 36, 1225, 41616, 1413721] ∧
      ∀ k < 5, (pellS k * pellM k) ^ 2 = tri (pellG k)) ∧
     (∀ k < 6, let g := pellG k
        altStep 3 ((g - 1) * g) = (g + 1) * (g + 2) ∧ f^[4] ((g - 1) * g) = (g - 1) * g)) :=
  ⟨gate_orbits_1_to_15,
   ⟨census_AD_100000, longest_cycle_100000, cycle_of_2_full⟩,
   leak_profile_100000_pellG,
   ⟨⟨mirrorA_involutive, mirrorD_involutive, mirrorA_fixed_iff_pronic, mirrorD_no_fixed, f_sub_mod_four⟩,
    census_AB_100000, pronicPhi_step, quadSquare_block_confined,
    f_first_25, cycle_of_0, neighbour_AC_orbit_10, sqTri_walls_first_5, pell_four_cycles_first_6⟩⟩

/-- **Bonus Pure-Kernel Extensions Beyond Draft 1's Proposition 12**:
1. Periodicity for every `n < g_25 = 3,441,313,796,169,221,281` (covering all 25 Pell levels
   in `gate_orbits.out`): the gate `g_25 = pellG 24` itself is certified periodic by the
   1,531-step right-half Euclidean meander certificate and the Right-Only Periodicity Theorem
   (`isPeriodic_pellG_24`), and Gate Reduction (`all_below_periodic_iff_gate_periodic`) then
   proves periodicity throughout `n < g_25` (`all_periodic_lt_g25`).
2. Exact leak profile on `[1, 2,000,000]` (matching `leak.out`: `1 ≤ leak x ≤ 2,258`, maximum
   at `x = 1,994,266`, and `leak x = 1` at precisely the 18 integers `g_k, g_k + 1` for
   `k = 1..9`). -/
theorem two_mirrors_max_lean_extensions :
    (pellG 24 = 3441313796169221281 ∧ ∀ n < 3441313796169221281, IsPeriodic f n) ∧
    (let L :=
       [pellG 0, pellG 0 + 1, pellG 1, pellG 1 + 1, pellG 2, pellG 2 + 1,
        pellG 3, pellG 3 + 1, pellG 4, pellG 4 + 1, pellG 5, pellG 5 + 1,
        pellG 6, pellG 6 + 1, pellG 7, pellG 7 + 1, pellG 8, pellG 8 + 1]
     L.length = 18 ∧ L.Nodup ∧
     (∀ x, 1 ≤ x → x ≤ 2000000 → 1 ≤ leak x) ∧
     (∀ x, 1 ≤ x → x ≤ 2000000 → leak x ≤ 2258) ∧
     (1 ≤ 1994266 ∧ 1994266 ≤ 2000000 ∧ leak 1994266 = 2258) ∧
     (∀ x, 1 ≤ x → x ≤ 2000000 → (leak x = 1 ↔ x ∈ L))) :=
  ⟨⟨isPeriodic_pellG_24.1, all_periodic_lt_g25⟩, leak_profile_2000000_pellG⟩

end TwoMirrors
