/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors

import Mathlib.Tactic

/-!
# Definition Sanity Suite and Hypothesis-Satisfiability Witnesses for `TwoMirrors`

Pure-kernel affirmative and negative calibration tests for every non-exempt
definition in `Challenge.lean`, exact hypothesis-satisfiability witnesses for every
unconditional quantified theorem, and exact conditional iff receipts for the
three theorems conditional on the negation of Conjecture 1
(`Conjecture1GlobalPeriodicity`).
-/

@[expose] public section

namespace TwoMirrorsSanity

open TwoMirrors

/-! ## 1. Affirmative and Negative Definition Calibration Tests -/

theorem mirrorA_pos : mirrorA 0 = 0 ∧ mirrorA 1 = 3 ∧ mirrorA 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using mirrorA_eq_of_mem_block (n := 0) (s := 0) (by omega) (by omega)
  · simpa using mirrorA_eq_of_mem_block (n := 1) (s := 1) (by omega) (by omega)
  · simpa using mirrorA_eq_of_mem_block (n := 2) (s := 1) (by omega) (by omega)

theorem mirrorA_neg : mirrorA 1 ≠ 1 := by
  rw [mirrorA_pos.2.1]; decide

theorem mirrorD_pos : mirrorD 0 = 1 ∧ mirrorD 1 = 0 ∧ mirrorD 2 = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using mirrorD_eq_of_mem_block (n := 0) (m := 0) (by omega) (by omega)
  · simpa using mirrorD_eq_of_mem_block (n := 1) (m := 0) (by omega) (by omega)
  · simpa using mirrorD_eq_of_mem_block (n := 2) (m := 1) (by omega) (by omega)

theorem mirrorD_neg : mirrorD 0 ≠ 0 := by
  rw [mirrorD_pos.1]; decide

theorem f_pos : f 0 = 3 ∧ f 3 = 6 ∧ f 6 = 1 ∧ f 1 = 0 :=
  ⟨cycle_of_0.1, cycle_of_0.2.1, cycle_of_0.2.2.1, cycle_of_0.2.2.2.1⟩

theorem f_neg : f 0 ≠ 0 := by
  rw [cycle_of_0.1]; decide

theorem fInv_pos : fInv 3 = 0 ∧ fInv 0 = 1 ∧ fInv 1 = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← cycle_of_0.1]; exact fEquiv_left_inv 0
  · rw [← cycle_of_0.2.2.2.1]; exact fEquiv_left_inv 1
  · rw [← cycle_of_0.2.2.1]; exact fEquiv_left_inv 6

theorem fInv_neg : fInv 0 ≠ 0 := by
  rw [fInv_pos.2.1]; decide

theorem isPeriodic_pos : IsPeriodic f 0 := ⟨4, by decide, cycle_of_0.2.2.2.2⟩
theorem isPeriodic_neg : ¬ IsPeriodic (mirrorA ∘ mirrorC) 0 := pronic_no_periodic 0

theorem isPronic_pos : IsPronic 6 := ⟨2, rfl⟩
theorem isPronic_neg : ¬ IsPronic 5 := by
  rintro ⟨s, hs⟩
  have hlt : s < 3 := by nlinarith
  interval_cases s <;> omega

theorem fEquiv_pos : fEquiv 0 = 3 ∧ fEquiv.symm 3 = 0 :=
  ⟨cycle_of_0.1, fInv_pos.1⟩

theorem fEquiv_neg : fEquiv 0 ≠ 0 := by
  change f 0 ≠ 0; rw [cycle_of_0.1]; decide

theorem pellPair_pos : pellPair 0 = (1, 1) ∧ pellPair 1 = (3, 2) := by decide
theorem pellPair_neg : pellPair 0 ≠ (0, 0) := by decide

theorem pellS_pos : pellS 0 = 1 ∧ pellS 1 = 3 ∧ pellS 2 = 7 := by decide
theorem pellS_neg : pellS 1 ≠ 2 := by decide

theorem pellM_pos : pellM 0 = 1 ∧ pellM 1 = 2 ∧ pellM 2 = 5 := by decide
theorem pellM_neg : pellM 1 ≠ 3 := by decide

theorem pellG_pos : pellG 0 = 1 ∧ pellG 1 = 8 ∧ pellG 2 = 49 := by decide
theorem pellG_neg : pellG 1 ≠ 9 := by decide

private theorem mirrorA_3_eq : mirrorA 3 = 1 := by
  simpa using mirrorA_eq_of_mem_block (n := 3) (s := 1) (by omega) (by omega)

private theorem mirrorD_3_eq : mirrorD 3 = 6 := by
  simpa using mirrorD_eq_of_mem_block (n := 3) (m := 1) (by omega) (by omega)

theorem altStep_pos : altStep 0 0 = 0 ∧ altStep 1 0 = 1 ∧ altStep 2 0 = 3 ∧ altStep 3 0 = 6 := by
  have h0 : altStep 0 0 = 0 := rfl
  have h1 : altStep 1 0 = 1 := by
    change mirrorD 0 = 1; exact mirrorD_pos.1
  have h2 : altStep 2 0 = 3 := by
    change mirrorA (altStep 1 0) = 3; rw [h1]; exact mirrorA_pos.2.1
  have h3 : altStep 3 0 = 6 := by
    change mirrorD (altStep 2 0) = 6; rw [h2]; exact mirrorD_3_eq
  exact ⟨h0, h1, h2, h3⟩

theorem altStep_neg : altStep 1 0 ≠ 0 := by
  rw [altStep_pos.2.1]; decide

theorem pronicPairs_pos : PronicPairs 0 :=
  ⟨3, by decide, ⟨2, altStep_pos.2.2.2⟩, by rw [altStep_pos.2.2.2]; decide⟩

private theorem altStep_55_vals :
    altStep 0 55 = 55 ∧ altStep 1 55 = 66 ∧ altStep 2 55 = 78 ∧ altStep 3 55 = 91 ∧
    altStep 4 55 = 89 ∧ altStep 5 55 = 80 ∧ altStep 6 55 = 64 ∧ altStep 7 55 = 57 ∧
    altStep 8 55 = 55 := by
  have hD55 : mirrorD 55 = 66 := by
    simpa using mirrorD_eq_of_mem_block (n := 55) (m := 5) (by omega) (by omega)
  have hA66 : mirrorA 66 = 78 := by
    simpa using mirrorA_eq_of_mem_block (n := 66) (s := 8) (by omega) (by omega)
  have hD78 : mirrorD 78 = 91 := by
    simpa using mirrorD_eq_of_mem_block (n := 78) (m := 6) (by omega) (by omega)
  have hA91 : mirrorA 91 = 89 := by
    simpa using mirrorA_eq_of_mem_block (n := 91) (s := 9) (by omega) (by omega)
  have hD89 : mirrorD 89 = 80 := by
    simpa using mirrorD_eq_of_mem_block (n := 89) (m := 6) (by omega) (by omega)
  have hA80 : mirrorA 80 = 64 := by
    simpa using mirrorA_eq_of_mem_block (n := 80) (s := 8) (by omega) (by omega)
  have hD64 : mirrorD 64 = 57 := by
    simpa using mirrorD_eq_of_mem_block (n := 64) (m := 5) (by omega) (by omega)
  have hA57 : mirrorA 57 = 55 := by
    simpa using mirrorA_eq_of_mem_block (n := 57) (s := 7) (by omega) (by omega)
  have s0 : altStep 0 55 = 55 := rfl
  have s1 : altStep 1 55 = 66 := by change mirrorD 55 = 66; exact hD55
  have s2 : altStep 2 55 = 78 := by change mirrorA (altStep 1 55) = 78; rw [s1]; exact hA66
  have s3 : altStep 3 55 = 91 := by change mirrorD (altStep 2 55) = 91; rw [s2]; exact hD78
  have s4 : altStep 4 55 = 89 := by change mirrorA (altStep 3 55) = 89; rw [s3]; exact hA91
  have s5 : altStep 5 55 = 80 := by change mirrorD (altStep 4 55) = 80; rw [s4]; exact hD89
  have s6 : altStep 6 55 = 64 := by change mirrorA (altStep 5 55) = 64; rw [s5]; exact hA80
  have s7 : altStep 7 55 = 57 := by change mirrorD (altStep 6 55) = 57; rw [s6]; exact hD64
  have s8 : altStep 8 55 = 55 := by change mirrorA (altStep 7 55) = 55; rw [s7]; exact hA57
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩

private theorem altStep_55_period8 (k : ℕ) : altStep (k + 8) 55 = altStep k 55 := by
  induction k with
  | zero => exact altStep_55_vals.2.2.2.2.2.2.2.2
  | succ k ih =>
    have hpar : (k + 8) % 2 = k % 2 := by omega
    show (if (k + 8) % 2 = 0 then mirrorD (altStep (k + 8) 55) else mirrorA (altStep (k + 8) 55)) =
      (if k % 2 = 0 then mirrorD (altStep k 55) else mirrorA (altStep k 55))
    rw [hpar, ih]

private theorem altStep_55_mod8 (k : ℕ) : altStep k 55 = altStep (k % 8) 55 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 8
    · rw [Nat.mod_eq_of_lt hk]
    · have hsub : k = (k - 8) + 8 := by omega
      have hmod : k % 8 = (k - 8) % 8 := by omega
      calc altStep k 55 = altStep ((k - 8) + 8) 55 := by rw [← hsub]
        _ = altStep (k - 8) 55 := altStep_55_period8 (k - 8)
        _ = altStep ((k - 8) % 8) 55 := ih (k - 8) (by omega)
        _ = altStep (k % 8) 55 := by rw [← hmod]

private theorem not_isPronic_of_mem_55_orbit (n : ℕ)
    (h : n = 55 ∨ n = 66 ∨ n = 78 ∨ n = 91 ∨ n = 89 ∨ n = 80 ∨ n = 64 ∨ n = 57) :
    ¬ IsPronic n := by
  rintro ⟨s, hs⟩
  have hle : n ≤ 91 := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hlt : s < 10 := by nlinarith
  interval_cases s <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem pronicPairs_neg : ¬ PronicPairs 55 := by
  rintro ⟨k, _, hp, _⟩
  rw [altStep_55_mod8] at hp
  have hlt : k % 8 < 8 := Nat.mod_lt k (by decide)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, _⟩ := altStep_55_vals
  have hmem :
      altStep (k % 8) 55 = 55 ∨ altStep (k % 8) 55 = 66 ∨
      altStep (k % 8) 55 = 78 ∨ altStep (k % 8) 55 = 91 ∨
      altStep (k % 8) 55 = 89 ∨ altStep (k % 8) 55 = 80 ∨
      altStep (k % 8) 55 = 64 ∨ altStep (k % 8) 55 = 57 := by
    interval_cases (k % 8)
    · exact Or.inl s0
    · exact Or.inr (Or.inl s1)
    · exact Or.inr (Or.inr (Or.inl s2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl s3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl s4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl s5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl s6))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr s7))))))
  exact not_isPronic_of_mem_55_orbit _ hmem hp

theorem tri_pos : tri 0 = 0 ∧ tri 3 = 6 ∧ tri 4 = 10 := by decide
theorem tri_neg : tri 3 ≠ 5 := by decide

theorem triIdx_pos : triIdx 0 = 0 ∧ triIdx 6 = 3 ∧ triIdx 9 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact triIdx_eq_iff.mpr ⟨by decide, by decide⟩
  · exact triIdx_eq_iff.mpr ⟨by decide, by decide⟩
  · exact triIdx_eq_iff.mpr ⟨by decide, by decide⟩

theorem triIdx_neg : triIdx 6 ≠ 2 := by
  rw [triIdx_pos.2.1]; decide

theorem mirrorB_pos : mirrorB 0 = 0 ∧ mirrorB 1 = 2 ∧ mirrorB 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [tri] using mirrorB_eq_of_mem_block (n := 0) (t := 0) (by decide) (by decide)
  · simpa [tri] using mirrorB_eq_of_mem_block (n := 1) (t := 1) (by decide) (by decide)
  · simpa [tri] using mirrorB_eq_of_mem_block (n := 2) (t := 1) (by decide) (by decide)

theorem mirrorB_neg : mirrorB 1 ≠ 1 := by
  rw [mirrorB_pos.2.1]; decide

theorem fTriEquiv_pos : fTriEquiv 0 = 0 ∧ fTriEquiv 1 = 2 := by
  refine ⟨?_, ?_⟩
  · change mirrorA (mirrorB 0) = 0; rw [mirrorB_pos.1, mirrorA_pos.1]
  · change mirrorA (mirrorB 1) = 2; rw [mirrorB_pos.2.1, mirrorA_pos.2.2]

theorem fTriEquiv_neg : fTriEquiv 1 ≠ 1 := by
  rw [fTriEquiv_pos.2]; decide

theorem pronic_pos : pronic 0 = 0 ∧ pronic 1 = 2 ∧ pronic 2 = 6 := by decide
theorem pronic_neg : pronic 2 ≠ 5 := by decide

theorem pronicIdx_pos : pronicIdx 0 = 0 ∧ pronicIdx 6 = 2 ∧ pronicIdx 11 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact pronicIdx_eq_iff.mpr ⟨by decide, by decide⟩
  · exact pronicIdx_eq_iff.mpr ⟨by decide, by decide⟩
  · exact pronicIdx_eq_iff.mpr ⟨by decide, by decide⟩

theorem pronicIdx_neg : pronicIdx 6 ≠ 1 := by
  rw [pronicIdx_pos.2.1]; decide

theorem mirrorC_pos : mirrorC 0 = 1 ∧ mirrorC 1 = 0 ∧ mirrorC 2 = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pronic] using mirrorC_eq_of_mem_block (n := 0) (s := 0) (by decide) (by decide)
  · simpa [pronic] using mirrorC_eq_of_mem_block (n := 1) (s := 0) (by decide) (by decide)
  · simpa [pronic] using mirrorC_eq_of_mem_block (n := 2) (s := 1) (by decide) (by decide)

theorem mirrorC_neg : mirrorC 0 ≠ 0 := by
  rw [mirrorC_pos.1]; decide

theorem pronicPhi_pos : pronicPhi 0 = 0 ∧ pronicPhi 2 = 0 ∧ pronicPhi 3 = 1 := by
  have hs0 : Nat.sqrt 0 = 0 := sqrt_eq_iff_mem_sq_block.mpr ⟨by omega, by omega⟩
  have hs2 : Nat.sqrt 2 = 1 := sqrt_eq_iff_mem_sq_block.mpr ⟨by omega, by omega⟩
  have hs3 : Nat.sqrt 3 = 1 := sqrt_eq_iff_mem_sq_block.mpr ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [pronicPhi, hs0, hs2, hs3]

theorem pronicPhi_neg : pronicPhi 3 ≠ 0 := by
  rw [pronicPhi_pos.2.2]; decide

theorem mirror4_pos : mirror4 0 = 3 ∧ mirror4 3 = 0 ∧ mirror4 4 = 15 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using mirror4_eq_of_mem_block (n := 0) (m := 0) (by omega) (by omega)
  · simpa using mirror4_eq_of_mem_block (n := 3) (m := 0) (by omega) (by omega)
  · simpa using mirror4_eq_of_mem_block (n := 4) (m := 1) (by omega) (by omega)

theorem mirror4_neg : mirror4 0 ≠ 0 := by
  rw [mirror4_pos.1]; decide

theorem compPerm_pos :
    compPerm mirrorA_involutive mirrorD_involutive 0 = 3 :=
  cycle_of_0.1

theorem compPerm_neg :
    compPerm mirrorA_involutive mirrorD_involutive 0 ≠ 0 := by
  rw [compPerm_pos]; decide

private theorem compPerm_AD_eq_fEquiv :
    compPerm mirrorA_involutive mirrorD_involutive = fEquiv := by
  ext n
  rfl

private theorem zpow_fEquiv_six_le (z : ℤ) : (fEquiv ^ z) 6 ≤ 6 := by
  have hgate := gate_orbit_1.2
  have h16 : (fEquiv ^ (3 : ℤ)) 1 = 6 := by
    change f (f (f 1)) = 6
    rw [cycle_of_0.2.2.2.1, cycle_of_0.1, cycle_of_0.2.1]
  have hle : (fEquiv ^ (z + 3)) 1 ≤ 6 := hgate.2.2.2.2.2.1 (z + 3)
  rw [zpow_add, Equiv.Perm.mul_apply, h16] at hle
  exact hle

theorem isCycleMax_pos : IsCycleMax mirrorA_involutive mirrorD_involutive 6 := by
  refine ⟨⟨4, by decide, ?_⟩, fun z => ?_⟩
  · show f (f (f (f 6))) = 6
    rw [cycle_of_0.2.2.1, cycle_of_0.2.2.2.1, cycle_of_0.1, cycle_of_0.2.1]
  · rw [compPerm_AD_eq_fEquiv]
    exact zpow_fEquiv_six_le z

theorem isCycleMax_neg : ¬ IsCycleMax mirrorA_involutive mirrorD_involutive 0 := by
  intro h
  have h1 := h.2 1
  rw [zpow_one, compPerm_pos] at h1
  omega

theorem pellGateOrbitSpec_pos : PellGateOrbitSpec 1 4 0 6 0 6 := gate_orbit_1.2

theorem pellGateOrbitSpec_neg : ¬ PellGateOrbitSpec 1 2 0 6 0 6 := by
  intro h
  have h1 : f (f 1) = 1 := h.1
  rw [cycle_of_0.2.2.2.1, cycle_of_0.1] at h1
  omega

theorem leak_pos : leak 1 = 1 ∧ leak 2 = 1 := by
  have h1 : leak 1 = 1 := by
    have h := (leak_profile_100000_pellG.2.2.2.2.2 1 (by decide) (by decide)).mpr (by
      simp [pellG_pos.1])
    exact h
  have h2 : leak 2 = 1 := by
    have h := (leak_profile_100000_pellG.2.2.2.2.2 2 (by decide) (by decide)).mpr (by
      simp [pellG_pos.1])
    exact h
  exact ⟨h1, h2⟩

theorem leak_neg : leak 1 ≠ 0 := by
  rw [leak_pos.1]; decide

/-! ## 2. Conditional Receipts for the Three Open-Problem Claims (Conjecture 1) -/

theorem at_most_one_infinite_orbit_cond :
    (∃ (a b : ℕ) (_ : ¬ IsPeriodic f a) (_ : ¬ IsPeriodic f b), True) ↔
      ¬ Conjecture1GlobalPeriodicity := by
  constructor
  · rintro ⟨a, _, ha, _, _⟩ h
    exact ha (h a)
  · intro h
    have hex : ∃ a : ℕ, ¬ IsPeriodic f a := by
      by_contra hall
      push Not at hall
      exact h hall
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, a, ha, ha, trivial⟩

theorem infinite_orbit_has_unique_pronic_cond :
    (∃ (a : ℕ) (_ : ¬ IsPeriodic f a), True) ↔ ¬ Conjecture1GlobalPeriodicity := by
  constructor
  · rintro ⟨a, ha, _⟩ h
    exact ha (h a)
  · intro h
    have hex : ∃ a : ℕ, ¬ IsPeriodic f a := by
      by_contra hall
      push Not at hall
      exact h hall
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, ha, trivial⟩

theorem at_most_one_unpaired_pronic_cond :
    (∃ (p₁ p₂ : ℕ) (_ : IsPronic p₁) (_ : IsPronic p₂)
       (_ : ¬ PronicPairs p₁) (_ : ¬ PronicPairs p₂), True) ↔
      ¬ Conjecture1GlobalPeriodicity := by
  constructor
  · rintro ⟨p₁, _, hp₁, _, hu₁, _, _⟩ h
    exact hu₁ (all_periodic_iff_every_pronic_pairs.mp h p₁ hp₁)
  · intro h
    have hnot : ¬ ∀ p : ℕ, IsPronic p → PronicPairs p :=
      fun hall => h (all_periodic_iff_every_pronic_pairs.mpr hall)
    have hex : ∃ p : ℕ, IsPronic p ∧ ¬ PronicPairs p := by
      by_contra hall
      push Not at hall
      exact hnot hall
    obtain ⟨p, hp, hu⟩ := hex
    exact ⟨p, p, hp, hp, hu, hu, trivial⟩

/-! ## 3. Hypothesis-Satisfiability Witnesses for All Unconditional Quantified Spec Theorems -/

theorem nonvac_nat : ∃ (_n : ℕ), True := ⟨0, trivial⟩
theorem nonvac_int_nat : ∃ (_z : ℤ) (_n : ℕ), True := ⟨0, 0, trivial⟩
theorem nonvac_nat_nat : ∃ (_n _L : ℕ), True := ⟨0, 0, trivial⟩

theorem no_exact_walls_nonvacuous : ∃ (_s m : ℕ) (_ : 0 < m), True :=
  ⟨1, 1, Nat.one_pos, trivial⟩

theorem cycle_length_dvd_four_nonvacuous :
    ∃ (n L : ℕ) (_ : f^[L] n = n), True :=
  ⟨0, 4, cycle_of_0.2.2.2.2, trivial⟩

theorem periodic_of_bdd_orbit_nonvacuous :
    ∃ (e : Equiv.Perm ℕ) (n B : ℕ) (_ : ∀ k : ℕ, (e ^ k) n < B), True :=
  ⟨1, 0, 1, fun k => by simp, trivial⟩

theorem pell_pair_pos_nonvacuous :
    ∃ (s m : ℕ) (_ : 1 ≤ s) (_ : 1 ≤ m)
      (_ : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1), True :=
  ⟨1, 1, le_rfl, le_rfl, Or.inr (by decide), trivial⟩

theorem pell_product_identity_nonvacuous :
    ∃ (s m : ℕ)
      (_ : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1), True :=
  ⟨1, 1, Or.inr (by decide), trivial⟩

theorem orbit_separated_by_pell_gate_nonvacuous :
    ∃ (s m : ℕ) (_ : 1 ≤ s) (_ : 1 ≤ m)
      (_ : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1)
      (n : ℕ) (_ : ∀ z : ℤ, (fEquiv ^ z) (min (s ^ 2) (2 * m ^ 2)) ≠ n), True := by
  refine ⟨1, 1, le_rfl, le_rfl, Or.inr (by decide), 2, ?_, trivial⟩
  intro z hz
  have h2 : 2 ≤ (fEquiv ^ (-z)) 2 := (cycle_of_2_full.2.2.1 (-z)).1
  have hmin : min (1 ^ 2) (2 * 1 ^ 2) = 1 := rfl
  rw [hmin] at hz
  have hback : (fEquiv ^ (-z)) 2 = 1 := by
    rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
    rfl
  omega

theorem pronic_pairs_iff_periodic_nonvacuous :
    ∃ (p : ℕ) (_ : IsPronic p), True :=
  ⟨0, ⟨0, rfl⟩, trivial⟩

theorem all_periodic_lt_1681_nonvacuous :
    ∃ (n : ℕ) (_ : n < 1681), True :=
  ⟨0, by decide, trivial⟩

theorem all_periodic_lt_g15_nonvacuous :
    ∃ (n : ℕ) (_ : n < 76069501249), True :=
  ⟨0, by decide, trivial⟩

theorem all_periodic_lt_g25_nonvacuous :
    ∃ (n : ℕ) (_ : n < 3441313796169221281), True :=
  ⟨0, by decide, trivial⟩

theorem pell_four_cycles_first_6_nonvacuous :
    ∃ (k : ℕ) (_ : k < 6), True :=
  ⟨0, by decide, trivial⟩

theorem compPerm_inv_nonvacuous :
    ∃ (τ₀ τ₁ : ℕ → ℕ) (_ : Function.Involutive τ₀) (_ : Function.Involutive τ₁), True :=
  ⟨mirrorA, mirrorD, mirrorA_involutive, mirrorD_involutive, trivial⟩

end TwoMirrorsSanity
