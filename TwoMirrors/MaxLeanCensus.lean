/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors.MaxLeanMeander
public import TwoMirrors.MaxLeanCensusCert
public import TwoMirrors.Neighbours

import Mathlib.Tactic

/-!
# Pure-Kernel Cycle Censuses (`A ∘ D` & `A ∘ B` on `[0, 100,000]`) & Concrete Spot Checks

Combines the Euclidean meander census soundness theorem (`MaxLeanMeander`) with the `Init`-only
certificates (`MaxLeanCensusCert`) to prove unconditionally in pure-kernel Lean 4:
1. **Full `A ∘ D` Cycle Census on `[0, 100,000]` (`census_AD_100000`)**:
   - Exactly **450** cycles of `f = mirrorA ∘ mirrorD` meet `[0, 100,000]`.
   - Every cycle length is divisible by 4 and at most **4,392**, attained by the exact
     4,392-cycle `[65,537, 77,256]` (`longest_cycle_100000`).
   - Among all positive-minimum cycles meeting `[0, 100,000]`, every cycle satisfies
     `max / min ≤ 47 / 2 = 23.5` (i.e., `2 * max ≤ 47 * min`), with equality uniquely
     attained by the 28-cycle of `2` spanning `[2, 47]` (`cycle_of_2_full`).
2. **Full `A ∘ B` (Triangular Neighbour) Cycle Census on `[0, 100,000]` (`census_AB_100000`)**:
   - Exactly **727** cycles of `mirrorA ∘ mirrorB` meet `[0, 100,000]`.
3. **Concrete Cross-Checks (`recompute.py`)**:
   - `f_first_25`, `cycle_of_0`, `cycle_of_2_full`, `neighbour_AC_orbit_10`,
     `sqTri_walls_first_5`, `pell_four_cycles_first_6`.
-/

@[expose] public section

namespace TwoMirrors

/-! ### Binary-Tree Hinted Orbit Soundness (`evalADOrbitTree` & `evalABOrbitTree`) -/

private theorem mNatMax_eq (a b : ℕ) : mNatMax a b = max a b := by
  unfold mNatMax
  cases h : Nat.ble a b
  · have hle : b ≤ a := by
      have : ¬ a ≤ b := fun hab => by rw [Nat.ble_eq.mpr hab] at h; cases h
      omega
    simp only [Bool.false_eq_true, ite_false]; omega
  · have hle : a ≤ b := Nat.ble_eq.mp h
    simp only [ite_true]; omega

private theorem orbitTreeResBeq_eq {a b : OrbitTreeRes} (h : orbitTreeResBeq a b = true) : a = b := by
  rcases a with ⟨ok1, s1, e1, lo1, hi1, nh1⟩
  rcases b with ⟨ok2, s2, e2, lo2, hi2, nh2⟩
  unfold orbitTreeResBeq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h1' : ok1 = ok2 := by cases ok1 <;> cases ok2 <;> first | rfl | cases h1
  have h2' : s1 = s2 := Nat.eq_of_beq_eq_true h2
  have h3' : e1 = e2 := Nat.eq_of_beq_eq_true h3
  have h4' : lo1 = lo2 := Nat.eq_of_beq_eq_true h4
  have h5' : hi1 = hi2 := Nat.eq_of_beq_eq_true h5
  have h6' : nh1 = nh2 := by cases nh1 <;> cases nh2 <;> first | rfl | cases h6
  subst h1'; subst h2'; subst h3'; subst h4'; subst h5'; subst h6'; rfl

private theorem evalADOrbitLeaf_sound (word target : ℕ)
    (hok : (evalADOrbitLeaf word target).ok = true) :
    let r := evalADOrbitLeaf word target
    f r.startX = r.endX ∧ r.minX = r.startX ∧ r.maxX = r.startX ∧
    (r.noHit = true → r.startX ≠ target) := by
  unfold evalADOrbitLeaf at hok ⊢
  dsimp only at hok ⊢
  set x := word % 1048576
  set r1 := word / 1048576
  set m := r1 % 16384
  set s := r1 / 16384
  set d := (2 * m + 1) * (2 * m + 1) - x
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hm1, hm2⟩, ⟨hs1, hs2⟩⟩ := hok
  have hm_lo : 2 * m ^ 2 ≤ x := by
    rw [sq, ← Nat.mul_assoc]; exact Nat.ble_eq.mp hm1
  have hm_hi : x < 2 * (m + 1) ^ 2 := by
    rw [sq, ← Nat.mul_assoc]; exact Nat.blt_eq.mp hm2
  have hD : mirrorD x = d := by
    rw [mirrorD_eq_of_mem_block hm_lo hm_hi]; simp only [d, sq]
  have hs_lo : s ^ 2 ≤ d := by
    rw [sq]; exact Nat.ble_eq.mp hs1
  have hs_hi : d < (s + 1) ^ 2 := by
    rw [sq]; exact Nat.blt_eq.mp hs2
  have hA : mirrorA d = 2 * s * (s + 1) - d := mirrorA_eq_of_mem_block hs_lo hs_hi
  refine ⟨by change mirrorA (mirrorD x) = _; rw [hD, hA], rfl, rfl, ?_⟩
  intro hnh heq
  rw [heq, Nat.beq_refl] at hnh; cases hnh

/-- Soundness of `evalADOrbitTree`: verifies `len` consecutive steps of `f = mirrorA ∘ mirrorD`,
tracking exact start, end, min, max, and non-hitting of `target`. -/
theorem evalADOrbitTree_sound :
    ∀ (fuel len packed target : ℕ),
      (evalADOrbitTree fuel len packed target).ok = true →
      let r := evalADOrbitTree fuel len packed target
      0 < len ∧
      f^[len] r.startX = r.endX ∧
      (∀ j < len, r.minX ≤ f^[j] r.startX ∧ f^[j] r.startX ≤ r.maxX) ∧
      (∃ j < len, f^[j] r.startX = r.minX) ∧
      (∃ j < len, f^[j] r.startX = r.maxX) ∧
      (r.noHit = true → ∀ j < len, f^[j] r.startX ≠ target) := by
  intro fuel
  induction fuel with
  | zero => intro len packed target hok; cases hok
  | succ fuel ih =>
    intro len packed target hok
    match len with
    | 0 => cases hok
    | 1 =>
      simp only [evalADOrbitTree] at hok ⊢
      have hl := evalADOrbitLeaf_sound packed target hok
      refine ⟨by omega, by simpa using hl.1, ?_, ⟨0, by omega, hl.2.1.symm⟩,
              ⟨0, by omega, hl.2.2.1.symm⟩, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simp [hl.2.1, hl.2.2.1]
      · intro hnh j hj
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using hl.2.2.2 hnh
    | n + 2 =>
      simp only [evalADOrbitTree, mergeOrbitTree] at hok ⊢
      set half := (n + 2) / 2
      set shift := 1 <<< (48 * half)
      set L := evalADOrbitTree fuel half (packed % shift) target
      set R := evalADOrbitTree fuel (n + 2 - half) (packed / shift) target
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hokL, hokR⟩, hlink⟩ := hok
      have hendL : L.endX = R.startX := Nat.eq_of_beq_eq_true hlink
      obtain ⟨hposL, hiterL, hbdL, ⟨jMinL, hjMinL, hMinL⟩, ⟨jMaxL, hjMaxL, hMaxL⟩, hnhL⟩ :=
        ih half (packed % shift) target hokL
      obtain ⟨hposR, hiterR, hbdR, ⟨jMinR, hjMinR, hMinR⟩, ⟨jMaxR, hjMaxR, hMaxR⟩, hnhR⟩ :=
        ih (n + 2 - half) (packed / shift) target hokR
      have htot : half + (n + 2 - half) = n + 2 := by omega
      have hiter : f^[n + 2] L.startX = R.endX := by
        rw [← htot, add_comm, Function.iterate_add_apply, hiterL, hendL, hiterR]
      refine ⟨by omega, hiter, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [mNatMin_eq, mNatMax_eq]
        by_cases hlt : j < half
        · have h := hbdL j hlt
          exact ⟨le_trans (min_le_left _ _) h.1, le_trans h.2 (le_max_left _ _)⟩
        · have h := hbdR (j - half) (by omega)
          have hstep : f^[j] L.startX = f^[j - half] R.startX := by
            conv_lhs => rw [show j = (j - half) + half by omega]
            rw [Function.iterate_add_apply, hiterL, hendL]
          rw [hstep]
          exact ⟨le_trans (min_le_right _ _) h.1, le_trans h.2 (le_max_right _ _)⟩
      · rw [mNatMin_eq]
        rcases le_total L.minX R.minX with hle | hle
        · rw [min_eq_left hle]; exact ⟨jMinL, by omega, hMinL⟩
        · rw [min_eq_right hle]
          refine ⟨half + jMinR, by omega, ?_⟩
          rw [add_comm, Function.iterate_add_apply, hiterL, hendL, hMinR]
      · rw [mNatMax_eq]
        rcases le_total L.maxX R.maxX with hle | hle
        · rw [max_eq_right hle]
          refine ⟨half + jMaxR, by omega, ?_⟩
          rw [add_comm, Function.iterate_add_apply, hiterL, hendL, hMaxR]
        · rw [max_eq_left hle]; exact ⟨jMaxL, by omega, hMaxL⟩
      · intro hnh j hj
        simp only [Bool.and_eq_true] at hnh
        by_cases hlt : j < half
        · exact hnhL hnh.1 j hlt
        · have hstep : f^[j] L.startX = f^[j - half] R.startX := by
            conv_lhs => rw [show j = (j - half) + half by omega]
            rw [Function.iterate_add_apply, hiterL, hendL]
          rw [hstep]; exact hnhR hnh.2 (j - half) (by omega)

private theorem evalABOrbitLeaf_sound (word target : ℕ)
    (hok : (evalABOrbitLeaf word target).ok = true) :
    let r := evalABOrbitLeaf word target
    (mirrorA ∘ mirrorB) r.startX = r.endX ∧ r.minX = r.startX ∧ r.maxX = r.startX ∧
    (r.noHit = true → r.startX ≠ target) := by
  unfold evalABOrbitLeaf at hok ⊢
  dsimp only at hok ⊢
  set x := word % 1048576
  set r1 := word / 1048576
  set t := r1 % 16384
  set s := r1 / 16384
  set t0 := t * (t + 1) / 2
  set t1 := (t + 1) * (t + 2) / 2
  set b := t0 + (t1 - 1) - x
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨ht1, ht2⟩, ⟨hs1, hs2⟩⟩ := hok
  have ht_lo : tri t ≤ x := Nat.ble_eq.mp ht1
  have ht_hi : x < tri (t + 1) := Nat.blt_eq.mp ht2
  have hB : mirrorB x = b := mirrorB_eq_of_mem_block ht_lo ht_hi
  have hs_lo : s ^ 2 ≤ b := by rw [sq]; exact Nat.ble_eq.mp hs1
  have hs_hi : b < (s + 1) ^ 2 := by rw [sq]; exact Nat.blt_eq.mp hs2
  have hA : mirrorA b = 2 * s * (s + 1) - b := mirrorA_eq_of_mem_block hs_lo hs_hi
  refine ⟨by change mirrorA (mirrorB x) = _; rw [hB, hA], rfl, rfl, ?_⟩
  intro hnh heq
  rw [heq, Nat.beq_refl] at hnh; cases hnh

/-- Soundness of `evalABOrbitTree`: verifies `len` consecutive steps of `mirrorA ∘ mirrorB`. -/
theorem evalABOrbitTree_sound :
    ∀ (fuel len packed target : ℕ),
      (evalABOrbitTree fuel len packed target).ok = true →
      let r := evalABOrbitTree fuel len packed target
      0 < len ∧
      (mirrorA ∘ mirrorB)^[len] r.startX = r.endX ∧
      (∀ j < len, r.minX ≤ (mirrorA ∘ mirrorB)^[j] r.startX ∧ (mirrorA ∘ mirrorB)^[j] r.startX ≤ r.maxX) ∧
      (∃ j < len, (mirrorA ∘ mirrorB)^[j] r.startX = r.minX) ∧
      (∃ j < len, (mirrorA ∘ mirrorB)^[j] r.startX = r.maxX) := by
  intro fuel
  induction fuel with
  | zero => intro len packed target hok; cases hok
  | succ fuel ih =>
    intro len packed target hok
    match len with
    | 0 => cases hok
    | 1 =>
      simp only [evalABOrbitTree] at hok ⊢
      have hl := evalABOrbitLeaf_sound packed target hok
      refine ⟨by omega, by simpa using hl.1, ?_, ⟨0, by omega, hl.2.1.symm⟩, ⟨0, by omega, hl.2.2.1.symm⟩⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [hl.2.1, hl.2.2.1]
    | n + 2 =>
      simp only [evalABOrbitTree, mergeOrbitTree] at hok ⊢
      set half := (n + 2) / 2
      set shift := 1 <<< (48 * half)
      set L := evalABOrbitTree fuel half (packed % shift) target
      set R := evalABOrbitTree fuel (n + 2 - half) (packed / shift) target
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨hokL, hokR⟩, hlink⟩ := hok
      have hendL : L.endX = R.startX := Nat.eq_of_beq_eq_true hlink
      obtain ⟨hposL, hiterL, hbdL, ⟨jMinL, hjMinL, hMinL⟩, ⟨jMaxL, hjMaxL, hMaxL⟩⟩ :=
        ih half (packed % shift) target hokL
      obtain ⟨hposR, hiterR, hbdR, ⟨jMinR, hjMinR, hMinR⟩, ⟨jMaxR, hjMaxR, hMaxR⟩⟩ :=
        ih (n + 2 - half) (packed / shift) target hokR
      have htot : half + (n + 2 - half) = n + 2 := by omega
      have hiter : (mirrorA ∘ mirrorB)^[n + 2] L.startX = R.endX := by
        rw [← htot, add_comm, Function.iterate_add_apply, hiterL, hendL, hiterR]
      refine ⟨by omega, hiter, ?_, ?_, ?_⟩
      · intro j hj
        rw [mNatMin_eq, mNatMax_eq]
        by_cases hlt : j < half
        · have h := hbdL j hlt
          exact ⟨le_trans (min_le_left _ _) h.1, le_trans h.2 (le_max_left _ _)⟩
        · have h := hbdR (j - half) (by omega)
          have hstep : (mirrorA ∘ mirrorB)^[j] L.startX = (mirrorA ∘ mirrorB)^[j - half] R.startX := by
            conv_lhs => rw [show j = (j - half) + half by omega]
            rw [Function.iterate_add_apply, hiterL, hendL]
          rw [hstep]
          exact ⟨le_trans (min_le_right _ _) h.1, le_trans h.2 (le_max_right _ _)⟩
      · rw [mNatMin_eq]
        rcases le_total L.minX R.minX with hle | hle
        · rw [min_eq_left hle]; exact ⟨jMinL, by omega, hMinL⟩
        · rw [min_eq_right hle]
          refine ⟨half + jMinR, by omega, ?_⟩
          rw [add_comm, Function.iterate_add_apply, hiterL, hendL, hMinR]
      · rw [mNatMax_eq]
        rcases le_total L.maxX R.maxX with hle | hle
        · rw [max_eq_right hle]
          refine ⟨half + jMaxR, by omega, ?_⟩
          rw [add_comm, Function.iterate_add_apply, hiterL, hendL, hMaxR]
        · rw [max_eq_left hle]; exact ⟨jMaxL, by omega, hMaxL⟩

/-! ### Helper: `ℤ`-orbit Reduction for Any Periodic Point of a Permutation -/

private theorem zpow_red_of_periodic {e : Equiv.Perm ℕ} {x L : ℕ}
    (hL : 0 < L) (hper : (e ^ L) x = x) (z : ℤ) :
    ∃ j < L, (e ^ z) x = (e ^ j) x := by
  set PZ : ℤ := (L : ℤ)
  have hPZ : 0 < PZ := by positivity
  let rem := z % PZ
  let quo := z / PZ
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (ne_of_gt hPZ)
  have hrem_lt : rem < PZ := Int.emod_lt_of_pos z hPZ
  have hdiv : PZ * quo + rem = z := Int.mul_ediv_add_emod z PZ
  have hgP : (e ^ PZ) x = x := by show (e ^ (L : ℤ)) x = x; rw [zpow_natCast]; exact hper
  have hgPq : (e ^ (PZ * quo)) x = x := by
    rw [zpow_mul]
    induction quo using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hgP]
    | pred k ih =>
      have : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
      rw [this, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
      apply (e ^ PZ).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id, hgP]
  refine ⟨rem.toNat, by omega, ?_⟩
  rw [← hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, hgPq]
  conv_lhs => rw [← Int.toNat_of_nonneg hrem_nn]
  rw [zpow_natCast]

private theorem fTriEquiv_pow_apply (k n : ℕ) : (fTriEquiv ^ k) n = (mirrorA ∘ mirrorB)^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']; rfl

/-! ### Stream Validity for Full `ℕ` (`mirrorA`, `mirrorD`, `mirrorB`) -/

private theorem streamAdvance_sqUp : ∀ n idx, streamAdvance .sqUp n idx (idx ^ 2) = (idx + n, (idx + n) ^ 2) := by
  intro n
  induction n with
  | zero => intro idx; simp [streamAdvance]
  | succ n ih =>
    intro idx
    simp only [streamAdvance, streamNext]
    rw [show idx ^ 2 + (2 * idx + 1) = (idx + 1) ^ 2 by ring, ih (idx + 1)]
    exact Prod.ext (by ring) (by ring)

private theorem streamAdvance_dblUp : ∀ n idx, streamAdvance .dblUp n idx (2 * idx ^ 2) = (idx + n, 2 * (idx + n) ^ 2) := by
  intro n
  induction n with
  | zero => intro idx; simp [streamAdvance]
  | succ n ih =>
    intro idx
    simp only [streamAdvance, streamNext]
    rw [show 2 * idx ^ 2 + (4 * idx + 2) = 2 * (idx + 1) ^ 2 by ring, ih (idx + 1)]
    exact Prod.ext (by ring) (by ring)

private theorem streamAdvance_triUp : ∀ n idx, streamAdvance .triUp n idx (tri idx) = (idx + n, tri (idx + n)) := by
  intro n
  induction n with
  | zero => intro idx; simp [streamAdvance]
  | succ n ih =>
    intro idx
    simp only [streamAdvance, streamNext]
    rw [← tri_succ idx, ih (idx + 1)]
    exact Prod.ext (by omega) (congrArg tri (by omega))

theorem streamValid_mirrorA (τ₁ : ℕ → ℕ) : StreamValid mirrorA τ₁ false .sqUp 0 0 := by
  intro n
  have h := streamAdvance_sqUp n 0
  change streamAdvance .sqUp n 0 0 = (0 + n, (0 + n) ^ 2) at h
  simp only [Nat.zero_add] at h
  rw [h]
  dsimp only [streamNext]
  refine ⟨by omega, ?_⟩
  intro k hk
  show mirrorA (n ^ 2 + k) = n ^ 2 + (2 * n + 1) - 1 - k
  have hlo : n ^ 2 ≤ n ^ 2 + k := by omega
  have hhi : n ^ 2 + k < (n + 1) ^ 2 := by nlinarith
  rw [mirrorA_eq_of_mem_block hlo hhi]
  have : 2 * n * (n + 1) = 2 * n ^ 2 + 2 * n := by ring
  omega

theorem streamValid_mirrorD (τ₀ : ℕ → ℕ) : StreamValid τ₀ mirrorD true .dblUp 0 0 := by
  intro n
  have h := streamAdvance_dblUp n 0
  change streamAdvance .dblUp n 0 0 = (0 + n, 2 * (0 + n) ^ 2) at h
  simp only [Nat.zero_add] at h
  rw [h]
  dsimp only [streamNext]
  refine ⟨by omega, ?_⟩
  intro k hk
  show mirrorD (2 * n ^ 2 + k) = 2 * n ^ 2 + (4 * n + 2) - 1 - k
  have hlo : 2 * n ^ 2 ≤ 2 * n ^ 2 + k := by omega
  have hhi : 2 * n ^ 2 + k < 2 * (n + 1) ^ 2 := by nlinarith
  rw [mirrorD_eq_of_mem_block hlo hhi]
  have : (2 * n + 1) ^ 2 = 4 * n ^ 2 + 4 * n + 1 := by ring
  omega

theorem streamValid_mirrorB (τ₀ : ℕ → ℕ) : StreamValid τ₀ mirrorB true .triUp 0 0 := by
  intro n
  have h := streamAdvance_triUp n 0
  simp only [tri, Nat.zero_mul, Nat.zero_div, Nat.zero_add] at h
  rw [h]
  dsimp only [streamNext]
  refine ⟨by omega, ?_⟩
  intro k hk
  show mirrorB (tri n + k) = tri n + (n + 1) - 1 - k
  have hlo : tri n ≤ tri n + k := by omega
  have hhi : tri n + k < tri (n + 1) := by rw [tri_succ]; omega
  rw [mirrorB_eq_of_mem_block hlo hhi, tri_succ]
  omega

/-! ### Concrete Orbit Verifications from `MaxLeanCensusCert` -/

/-- `overPath[0]` of the `A ∘ D` census (`100,806`) hits `99,857 ≤ 100,000` in 29 steps. -/
theorem ad_over0_hits_le_100000 : f^[29] 100806 = 99857 := by
  have heq := orbitTreeResBeq_eq adOver0_ok
  have hs := evalADOrbitTree_sound 12 29 adOver0Packed 0 (by rw [heq])
  rw [heq] at hs
  exact hs.2.1

/-- Complete characterization of the 28-cycle of `2` spanning `[2, 47]` (unique max-ratio cycle). -/
theorem cycle_of_2_full :
    f^[28] 2 = 2 ∧
    (∀ j, 0 < j → j < 28 → f^[j] 2 ≠ 2) ∧
    (∀ z : ℤ, 2 ≤ (fEquiv ^ z) 2 ∧ (fEquiv ^ z) 2 ≤ 47) ∧
    (∃ z : ℤ, (fEquiv ^ z) 2 = 47) ∧
    f^[14] 2 = 12 ∧
    IsPronic 2 ∧ IsPronic 12 := by
  have h0_eq := orbitTreeResBeq_eq adCycle2Step0_ok
  have h1_eq := orbitTreeResBeq_eq adCycle2Half1_ok
  have h2_eq := orbitTreeResBeq_eq adCycle2Half2_ok
  have hs0 := evalADOrbitTree_sound 12 1 adCycle2Step0Packed 0 (by rw [h0_eq])
  have hs1 := evalADOrbitTree_sound 12 13 adCycle2Half1Packed 2 (by rw [h1_eq])
  have hs2 := evalADOrbitTree_sound 12 14 adCycle2Half2Packed 2 (by rw [h2_eq])
  rw [h0_eq] at hs0; rw [h1_eq] at hs1; rw [h2_eq] at hs2
  dsimp only at hs0 hs1 hs2
  obtain ⟨_, hit0, hbd0, _, _, _⟩ := hs0
  obtain ⟨_, hit1, hbd1, _, _, hnh1⟩ := hs1
  obtain ⟨_, hit2, hbd2, _, ⟨jMax2, hjMax2, hMax2⟩, hnh2⟩ := hs2
  have hf14 : f^[14] 2 = 12 := by
    rw [show (14 : ℕ) = 13 + 1 by omega, Function.iterate_add_apply, hit0, hit1]
  have hf28 : f^[28] 2 = 2 := by
    rw [show (28 : ℕ) = 14 + 14 by omega, Function.iterate_add_apply, hf14, hit2]
  have hmin_per : ∀ j, 0 < j → j < 28 → f^[j] 2 ≠ 2 := by
    intro j hj1 hj2
    by_cases hlt1 : j < 14
    · rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, hit0]
      exact hnh1 rfl (j - 1) (by omega)
    · rw [show j = (j - 14) + 14 by omega, Function.iterate_add_apply, hf14]
      exact hnh2 rfl (j - 14) (by omega)
  have hbd_all : ∀ j < 28, 2 ≤ f^[j] 2 ∧ f^[j] 2 ≤ 47 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp
    · by_cases hlt1 : j < 14
      · rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, hit0]
        have h := hbd1 (j - 1) (by omega); omega
      · rw [show j = (j - 14) + 14 by omega, Function.iterate_add_apply, hf14]
        have h := hbd2 (j - 14) (by omega); omega
  have hbd_z : ∀ z : ℤ, 2 ≤ (fEquiv ^ z) 2 ∧ (fEquiv ^ z) 2 ≤ 47 := by
    intro z
    have hper28 : (fEquiv ^ (28 : ℕ)) 2 = 2 := by rw [fEquiv_pow_apply]; exact hf28
    obtain ⟨j, hj, hjeq⟩ := zpow_red_of_periodic (e := fEquiv) (L := 28) (by omega) hper28 z
    rw [hjeq, fEquiv_pow_apply]; exact hbd_all j hj
  have hatt47 : ∃ z : ℤ, (fEquiv ^ z) 2 = 47 := by
    refine ⟨((jMax2 + 14 : ℕ) : ℤ), ?_⟩
    rw [fEquiv_zpow_natCast, Function.iterate_add_apply, hf14, hMax2]
  exact ⟨hf28, hmin_per, hbd_z, hatt47, hf14, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩

/-- Complete characterization of the longest `A ∘ D` cycle meeting `[0, 100,000]`:
exact length `4,392`, spanning `[65,537, 77,256]`. -/
theorem longest_cycle_100000 :
    f^[4392] 65537 = 65537 ∧
    (∀ j, 0 < j → j < 4392 → f^[j] 65537 ≠ 65537) ∧
    (∀ z : ℤ, 65537 ≤ (fEquiv ^ z) 65537 ∧ (fEquiv ^ z) 65537 ≤ 77256) ∧
    (∃ z : ℤ, (fEquiv ^ z) 65537 = 77256) := by
  have heq0 := orbitTreeResBeq_eq adLongestStep0_ok
  have heq1 := orbitTreeResBeq_eq adLongestSeg0_ok
  have heq2 := orbitTreeResBeq_eq adLongestSeg1_ok
  have heq3 := orbitTreeResBeq_eq adLongestSeg2_ok
  have heq4 := orbitTreeResBeq_eq adLongestSeg3_ok
  have hs0 := evalADOrbitTree_sound 12 1 adLongestStep0Packed 0 (by rw [heq0])
  have hs1 := evalADOrbitTree_sound 12 1097 adLongestSeg0Packed 65537 (by rw [heq1])
  have hs2 := evalADOrbitTree_sound 12 1098 adLongestSeg1Packed 65537 (by rw [heq2])
  have hs3 := evalADOrbitTree_sound 12 1098 adLongestSeg2Packed 65537 (by rw [heq3])
  have hs4 := evalADOrbitTree_sound 12 1098 adLongestSeg3Packed 65537 (by rw [heq4])
  rw [heq0] at hs0; rw [heq1] at hs1; rw [heq2] at hs2; rw [heq3] at hs3; rw [heq4] at hs4
  dsimp only at hs0 hs1 hs2 hs3 hs4
  obtain ⟨_, hit0, _, _, _, _⟩ := hs0
  obtain ⟨_, hit1, hbd1, _, _, hnh1⟩ := hs1
  obtain ⟨_, hit2, hbd2, _, ⟨jm2, hjm2, hm2⟩, hnh2⟩ := hs2
  obtain ⟨_, hit3, hbd3, _, _, hnh3⟩ := hs3
  obtain ⟨_, hit4, hbd4, _, _, hnh4⟩ := hs4
  have h_1098 : f^[1098] 65537 = 73255 := by
    rw [show (1098 : ℕ) = 1097 + 1 by omega, Function.iterate_add_apply, hit0, hit1]
  have h_2196 : f^[2196] 65537 = 68189 := by
    rw [show (2196 : ℕ) = 1098 + 1098 by omega, Function.iterate_add_apply, h_1098, hit2]
  have h_3294 : f^[3294] 65537 = 71603 := by
    rw [show (3294 : ℕ) = 1098 + 2196 by omega, Function.iterate_add_apply, h_2196, hit3]
  have h_4392 : f^[4392] 65537 = 65537 := by
    rw [show (4392 : ℕ) = 1098 + 3294 by omega, Function.iterate_add_apply, h_3294, hit4]
  have hmin_per : ∀ j, 0 < j → j < 4392 → f^[j] 65537 ≠ 65537 := by
    intro j hj1 hj2
    by_cases h1 : j < 1098
    · rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, hit0]
      exact hnh1 rfl (j - 1) (by omega)
    · by_cases h2 : j < 2196
      · rw [show j = (j - 1098) + 1098 by omega, Function.iterate_add_apply, h_1098]
        exact hnh2 rfl (j - 1098) (by omega)
      · by_cases h3 : j < 3294
        · rw [show j = (j - 2196) + 2196 by omega, Function.iterate_add_apply, h_2196]
          exact hnh3 rfl (j - 2196) (by omega)
        · rw [show j = (j - 3294) + 3294 by omega, Function.iterate_add_apply, h_3294]
          exact hnh4 rfl (j - 3294) (by omega)
  have hbd_all : ∀ j < 4392, 65537 ≤ f^[j] 65537 ∧ f^[j] 65537 ≤ 77256 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp
    · by_cases h1 : j < 1098
      · rw [show j = (j - 1) + 1 by omega, Function.iterate_add_apply, hit0]
        have := hbd1 (j - 1) (by omega); omega
      · by_cases h2 : j < 2196
        · rw [show j = (j - 1098) + 1098 by omega, Function.iterate_add_apply, h_1098]
          have := hbd2 (j - 1098) (by omega); omega
        · by_cases h3 : j < 3294
          · rw [show j = (j - 2196) + 2196 by omega, Function.iterate_add_apply, h_2196]
            have := hbd3 (j - 2196) (by omega); omega
          · rw [show j = (j - 3294) + 3294 by omega, Function.iterate_add_apply, h_3294]
            have := hbd4 (j - 3294) (by omega); omega
  have hbd_z : ∀ z : ℤ, 65537 ≤ (fEquiv ^ z) 65537 ∧ (fEquiv ^ z) 65537 ≤ 77256 := by
    intro z
    have hper4392 : (fEquiv ^ (4392 : ℕ)) 65537 = 65537 := by rw [fEquiv_pow_apply]; exact h_4392
    obtain ⟨j, hj, hjeq⟩ := zpow_red_of_periodic (e := fEquiv) (L := 4392) (by omega) hper4392 z
    rw [hjeq, fEquiv_pow_apply]; exact hbd_all j hj
  have hatt : ∃ z : ℤ, (fEquiv ^ z) 65537 = 77256 :=
    ⟨((jm2 + 1098 : ℕ) : ℤ), by rw [fEquiv_zpow_natCast, Function.iterate_add_apply, h_1098, hm2]⟩
  exact ⟨h_4392, hmin_per, hbd_z, hatt⟩

/-- Helper: any closed `A ∘ B` binary-tree orbit with `minX > 100,000` stays strictly `> 100,000`. -/
private theorem ab_cycle_gt_100000 {len packed start lo hi : ℕ}
    (hok : orbitTreeResBeq (evalABOrbitTree 12 len packed 0) ⟨true, start, start, lo, hi, true⟩ = true)
    (hlo : 100000 < lo) :
    ∀ z : ℤ, 100000 < (fTriEquiv ^ z) start := by
  have heq := orbitTreeResBeq_eq hok
  have hs := evalABOrbitTree_sound 12 len packed 0 (by rw [heq])
  rw [heq] at hs
  dsimp only at hs
  obtain ⟨hpos, hper, hbd, _, _⟩ := hs
  intro z
  have hper' : (fTriEquiv ^ len) start = start := by rw [fTriEquiv_pow_apply]; exact hper
  obtain ⟨j, hj, hjeq⟩ := zpow_red_of_periodic (e := fTriEquiv) (L := len) hpos hper' z
  rw [hjeq, fTriEquiv_pow_apply]
  have := (hbd j hj).1
  omega

theorem ab_over0_gt_100000 : ∀ z : ℤ, 100000 < (fTriEquiv ^ z) 101700 :=
  ab_cycle_gt_100000 abOver0_ok (by omega)

theorem ab_over1_gt_100000 : ∀ z : ℤ, 100000 < (fTriEquiv ^ z) 102080 :=
  ab_cycle_gt_100000 abOver1_ok (by omega)

theorem ab_over2_gt_100000 : ∀ z : ℤ, 100000 < (fTriEquiv ^ z) 100172 :=
  ab_cycle_gt_100000 abOver2_ok (by omega)

/-! ### Full `A ∘ D` Cycle Census on `[0, 100,000]` (`450` exact cycles) -/

/-- **Full `A ∘ D` Cycle Census on `[0, 100,000]`**:
There exists a finset `S` of exact cycle maxima with `S.card = 450` such that:
1. Every `m ∈ S` is periodic under `f` and is the unique maximum of its `f`-orbit.
2. Distinct elements of `S` lie in distinct `f`-orbits.
3. Every `m ∈ S` meets `[0, 100,000]`.
4. Every `v ≤ 100,000` lies in the `f`-orbit of a unique `m ∈ S`.
5. Every cycle in `S` has length divisible by `4` and `≤ 4,392` (attained by `[65,537, 77,256]`).
6. Among positive-minimum cycles in `S` (i.e., excluding the 4-cycle of `0`, max `6`), every cycle
   satisfies `2 * m ≤ 47 * v` for all `v` in its orbit, with strict inequality `<` for every cycle
   other than the 28-cycle of `2` spanning `[2, 47]` (`m = 47`). -/
theorem census_AD_100000 :
    ∃ S : Finset ℕ,
      S.card = 450 ∧
      (∀ m ∈ S, IsCycleMax mirrorA_involutive mirrorD_involutive m) ∧
      (∀ m₁ ∈ S, ∀ m₂ ∈ S, (∃ z : ℤ, (fEquiv ^ z) m₁ = m₂) → m₁ = m₂) ∧
      (∀ m ∈ S, ∃ z : ℤ, (fEquiv ^ z) m ≤ 100000) ∧
      (∀ v ≤ 100000, ∃! m, m ∈ S ∧ ∃ z : ℤ, (fEquiv ^ z) m = v) ∧
      (∀ m ∈ S, ∃ L, 0 < L ∧ 4 ∣ L ∧ L ≤ 4392 ∧ f^[L] m = m) ∧
      (∀ m ∈ S, (∀ z : ℤ, 0 < (fEquiv ^ z) m) →
        m = 47 ∨ ∀ z : ℤ, 2 * m < 47 * (fEquiv ^ z) m) := by
  have hcomp : compPerm mirrorA_involutive mirrorD_involutive = fEquiv := by ext x; rfl
  have h0 := censusInit_inv mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true
    (streamValid_mirrorA mirrorD) (streamValid_mirrorD mirrorA)
  have h1  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADInit censusADChain0 h0 censusAD_ok0
  have h2  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid1 censusADChain1 h1 censusAD_ok1
  have h3  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid2 censusADChain2 h2 censusAD_ok2
  have h4  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid3 censusADChain3 h3 censusAD_ok3
  have h5  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid4 censusADChain4 h4 censusAD_ok4
  have h6  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid5 censusADChain5 h5 censusAD_ok5
  have h7  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid6 censusADChain6 h6 censusAD_ok6
  have h8  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid7 censusADChain7 h7 censusAD_ok7
  have h9  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid8 censusADChain8 h8 censusAD_ok8
  have h10 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid9 censusADChain9 h9 censusAD_ok9
  have h11 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid10 censusADChain10 h10 censusAD_ok10
  have h12 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid11 censusADChain11 h11 censusAD_ok11
  have h13 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid12 censusADChain12 h12 censusAD_ok12
  have h14 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid13 censusADChain13 h13 censusAD_ok13
  have h15 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid14 censusADChain14 h14 censusAD_ok14
  have h16 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid15 censusADChain15 h15 censusAD_ok15
  have h17 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid16 censusADChain16 h16 censusAD_ok16
  have h18 := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid17 censusADChain17 h17 censusAD_ok17
  have hF  := checkCensusChain_sound mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADMid18 censusADChain18 h18 censusAD_ok18
  change CensusInv mirrorA_involutive mirrorD_involutive .sqUp .dblUp 100000 true censusADFinal at hF
  obtain ⟨S, hcard, hmax, huniq, hcov, hlen, hrat, hover, _⟩ :=
    census_covers_all_le mirrorA_involutive mirrorD_involutive hF censusAD_sep
  rw [hcomp] at huniq hcov hrat hover
  refine ⟨S, hcard, hmax, huniq, ?_, hcov, ?_, ?_⟩
  · -- Every `m ∈ S` meets `[0, 100,000]`
    intro m hm
    by_cases hle : m ≤ 100000
    · exact ⟨0, by simpa using hle⟩
    · obtain ⟨op, hop, _, ⟨z0, hz0⟩, ⟨z1, hz1⟩, _⟩ := hover rfl m hm (by omega)
      change op ∈ [⟨100806, 102720, 1435, 103040⟩, ⟨99540, 98910, 1635, 103031⟩,
        ⟨102080, 96410, 1363, 103029⟩, ⟨98282, 92720, 1451, 100185⟩,
        ⟨93942, 97656, 1267, 100182⟩, ⟨94556, 88506, 2763, 100179⟩,
        ⟨97032, 90902, 627, 100178⟩, ⟨100172, 91506, 715, 100175⟩] at hop
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- `overPath[0]`: `ep0 = 100806`, `f^[29] 100806 = 99857 ≤ 100000`
        refine ⟨(29 : ℕ) + z0, ?_⟩
        rw [zpow_add, Equiv.Perm.mul_apply, hz0, fEquiv_zpow_natCast, ad_over0_hits_le_100000]; omega
      · exact ⟨z0, by rw [hz0]; dsimp only; omega⟩
      · exact ⟨z1, by rw [hz1]; dsimp only; omega⟩
      · exact ⟨z0, by rw [hz0]; dsimp only; omega⟩
      · exact ⟨z0, by rw [hz0]; dsimp only; omega⟩
      · exact ⟨z0, by rw [hz0]; dsimp only; omega⟩
      · exact ⟨z0, by rw [hz0]; dsimp only; omega⟩
      · exact ⟨z1, by rw [hz1]; dsimp only; omega⟩
  · -- Every cycle length is divisible by 4 and `≤ 4,392`
    intro m hm
    obtain ⟨L, hL1, hL2, hL3⟩ := hlen m hm
    exact ⟨L, hL1, cycle_length_dvd_four m L hL3, hL2, hL3⟩
  · -- Ratio bound among positive-minimum cycles
    intro m hm hpos
    rcases hrat rfl rfl m hm with rfl | rfl | hstrict
    · -- `m = 6` has `0` in its orbit (`f^[2] 0 = 6`), contradicting `hpos`!
      have hf2 : (fEquiv ^ (2 : ℤ)) 0 = 6 := by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, fEquiv_zpow_natCast]
        have h1 : f 0 = 3 := by rw [← fFast_eq (by decide) (by decide)]; decide
        have h2 : f 3 = 6 := by rw [← fFast_eq (by decide) (by decide)]; decide
        rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]
      have h0 : (fEquiv ^ (-2 : ℤ)) 6 = 0 := by
        rw [← hf2, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
      have := hpos (-2); omega
    · exact Or.inl rfl
    · exact Or.inr (fun z => (hstrict z).2)

/-! ### Full `A ∘ B` (Triangular Neighbour) Cycle Census on `[0, 100,000]` (`727` exact cycles) -/

/-- **Full `A ∘ B` Cycle Census on `[0, 100,000]`**:
There exists a finset `S` of exact `(mirrorA ∘ mirrorB)`-cycle maxima with `S.card = 727` such that:
1. Every `m ∈ S` is periodic under `mirrorA ∘ mirrorB` and is the unique maximum of its orbit.
2. Distinct elements of `S` lie in distinct `fTriEquiv`-orbits.
3. Every `m ∈ S` meets `[0, 100,000]`.
4. Every `v ≤ 100,000` lies in the `fTriEquiv`-orbit of a unique `m ∈ S`. -/
theorem census_AB_100000 :
    ∃ S : Finset ℕ,
      S.card = 727 ∧
      (∀ m ∈ S, IsCycleMax mirrorA_involutive mirrorB_involutive m) ∧
      (∀ m₁ ∈ S, ∀ m₂ ∈ S, (∃ z : ℤ, (fTriEquiv ^ z) m₁ = m₂) → m₁ = m₂) ∧
      (∀ m ∈ S, ∃ z : ℤ, (fTriEquiv ^ z) m ≤ 100000) ∧
      (∀ v ≤ 100000, ∃! m, m ∈ S ∧ ∃ z : ℤ, (fTriEquiv ^ z) m = v) := by
  have hcomp : compPerm mirrorA_involutive mirrorB_involutive = fTriEquiv := by ext x; rfl
  have h0 := censusInit_inv mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false
    (streamValid_mirrorA mirrorB) (streamValid_mirrorB mirrorA)
  have h1  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABInit censusABChain0 h0 censusAB_ok0
  have h2  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid1 censusABChain1 h1 censusAB_ok1
  have h3  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid2 censusABChain2 h2 censusAB_ok2
  have h4  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid3 censusABChain3 h3 censusAB_ok3
  have h5  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid4 censusABChain4 h4 censusAB_ok4
  have h6  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid5 censusABChain5 h5 censusAB_ok5
  have h7  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid6 censusABChain6 h6 censusAB_ok6
  have h8  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid7 censusABChain7 h7 censusAB_ok7
  have h9  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid8 censusABChain8 h8 censusAB_ok8
  have h10 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid9 censusABChain9 h9 censusAB_ok9
  have h11 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid10 censusABChain10 h10 censusAB_ok10
  have h12 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid11 censusABChain11 h11 censusAB_ok11
  have h13 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid12 censusABChain12 h12 censusAB_ok12
  have h14 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid13 censusABChain13 h13 censusAB_ok13
  have h15 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid14 censusABChain14 h14 censusAB_ok14
  have h16 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid15 censusABChain15 h15 censusAB_ok15
  have h17 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid16 censusABChain16 h16 censusAB_ok16
  have h18 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid17 censusABChain17 h17 censusAB_ok17
  have h19 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid18 censusABChain18 h18 censusAB_ok18
  have h20 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid19 censusABChain19 h19 censusAB_ok19
  have h21 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid20 censusABChain20 h20 censusAB_ok20
  have h22 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid21 censusABChain21 h21 censusAB_ok21
  have h23 := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid22 censusABChain22 h22 censusAB_ok22
  have hF  := checkCensusChain_sound mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABMid23 censusABChain23 h23 censusAB_ok23
  change CensusInv mirrorA_involutive mirrorB_involutive .sqUp .triUp 100000 false censusABFinal at hF
  obtain ⟨S_all, hcard, hmax, huniq, hcov, _, _, hover, hop_all⟩ :=
    census_covers_all_le mirrorA_involutive mirrorB_involutive hF censusAB_sep
  dsimp only [censusABFinal] at hcard
  rw [hcomp] at huniq hcov hover hop_all
  -- The 3 overPaths with `maxV ∈ {103683, 103676, 103569}` belong to `S_all` and stay strictly `> 100,000`
  have hmem0 := hop_all ⟨101700, 102604, 139, 103683⟩ (by dsimp only [censusABFinal]; simp)
  have hmem1 := hop_all ⟨102080, 102720, 709, 103676⟩ (by dsimp only [censusABFinal]; simp)
  have hmem2 := hop_all ⟨100172, 101442, 911, 103569⟩ (by dsimp only [censusABFinal]; simp)
  let drop : Finset ℕ := {103683, 103676, 103569}
  have hdrop_sub : drop ⊆ S_all := by
    intro x hx
    simp only [drop, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmem0.1
    · exact hmem1.1
    · exact hmem2.1
  have hdrop_card : drop.card = 3 := by decide
  let S := S_all \ drop
  have hS_card : S.card = 727 := by
    change (S_all \ drop).card = 727
    have := Finset.card_sdiff_add_card_eq_card hdrop_sub
    omega
  have hgt_drop : ∀ m ∈ drop, ∀ z : ℤ, 100000 < (fTriEquiv ^ z) m := by
    intro m hm z
    simp only [drop, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · obtain ⟨z0, hz0⟩ := hmem0.2.2.1
      dsimp only at hz0
      have h1 : (fTriEquiv ^ z) 103683 = (fTriEquiv ^ (z - z0)) 101700 := by
        rw [← hz0, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      rw [h1]; exact ab_over0_gt_100000 _
    · obtain ⟨z0, hz0⟩ := hmem1.2.2.1
      dsimp only at hz0
      have h1 : (fTriEquiv ^ z) 103676 = (fTriEquiv ^ (z - z0)) 102080 := by
        rw [← hz0, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      rw [h1]; exact ab_over1_gt_100000 _
    · obtain ⟨z0, hz0⟩ := hmem2.2.2.1
      dsimp only at hz0
      have h1 : (fTriEquiv ^ z) 103569 = (fTriEquiv ^ (z - z0)) 100172 := by
        rw [← hz0, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
      rw [h1]; exact ab_over2_gt_100000 _
  refine ⟨S, hS_card,
    fun m hm => hmax m (Finset.mem_sdiff.mp hm).1,
    fun m₁ hm1 m₂ hm2 h => huniq m₁ (Finset.mem_sdiff.mp hm1).1 m₂ (Finset.mem_sdiff.mp hm2).1 h,
    ?_, ?_⟩
  · -- Every `m ∈ S` meets `[0, 100,000]`
    intro m hm
    obtain ⟨hm_all, hm_ndrop⟩ := Finset.mem_sdiff.mp hm
    by_cases hle : m ≤ 100000
    · exact ⟨0, by simpa using hle⟩
    · obtain ⟨op, hop, hmeq, ⟨z0, hz0⟩, _, _⟩ := hover rfl m hm_all (by omega)
      change op ∈ [⟨101700, 102604, 139, 103683⟩, ⟨102080, 102720, 709, 103676⟩,
        ⟨100172, 101442, 911, 103569⟩, ⟨99904, 100806, 864, 103566⟩,
        ⟨99540, 100800, 324, 101471⟩, ⟨98124, 98910, 1106, 100477⟩] at hop
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; apply hm_ndrop; simp [drop, ← hmeq]
      · exfalso; apply hm_ndrop; simp [drop, ← hmeq]
      · exfalso; apply hm_ndrop; simp [drop, ← hmeq]
      · exact ⟨z0, by rw [hz0]; dsimp only; omega⟩
      · exact ⟨z0, by rw [hz0]; dsimp only; omega⟩
      · exact ⟨z0, by rw [hz0]; dsimp only; omega⟩
  · -- Every `v ≤ 100,000` lies in the `fTriEquiv`-orbit of a unique `m ∈ S`
    intro v hv
    obtain ⟨m, ⟨hm_all, z, hz⟩, huniq_m⟩ := hcov v hv
    have hm_ndrop : m ∉ drop := by
      intro hmem
      have hgt := hgt_drop m hmem z
      omega
    refine ⟨m, ⟨Finset.mem_sdiff.mpr ⟨hm_all, hm_ndrop⟩, z, hz⟩, ?_⟩
    rintro m' ⟨hm', z', hz'⟩
    exact huniq_m m' ⟨(Finset.mem_sdiff.mp hm').1, z', hz'⟩

/-! ### Concrete Cross-Checks from `recompute.py` -/

private theorem f_eq_of_fast {n r : ℕ} (h1 : n < 4 ^ 12) (h2 : mirrorDFast n < 4 ^ 12)
    (h3 : fFast n = r) : f n = r := by
  rw [← fFast_eq h1 h2]; exact h3

/-- First 25 values `f(0), f(1), ..., f(24)`. -/
theorem f_first_25 :
    (List.range 25).map f =
      [3, 0, 5, 6, 7, 8, 1, 2, 23, 24, 9, 10, 11, 12, 13, 14, 15, 4, 29, 30, 31, 32, 33, 34, 35] := by
  have heq : ∀ n < 25, f n = fFast n := fun n hn => by
    have h1 : n < 4 ^ 12 := by omega
    have hD : mirrorD n < 4 ^ 12 := by
      have hlo : 2 * (Nat.sqrt (n / 2)) ^ 2 ≤ n := (sqrt_div_two_eq_iff_mem_dbl_block.mp rfl).1
      have hhi : n < 2 * (Nat.sqrt (n / 2) + 1) ^ 2 := (sqrt_div_two_eq_iff_mem_dbl_block.mp rfl).2
      have hDb := (mirrorD_mem_block hlo hhi).2
      have hm : Nat.sqrt (n / 2) ≤ 12 := le_trans (Nat.sqrt_le_self (n / 2)) (by omega)
      nlinarith
    exact (fFast_eq h1 (by rw [mirrorDFast_eq h1]; exact hD)).symm
  rw [List.map_congr_left fun n hn => heq n (List.mem_range.mp hn)]
  decide

/-- The 4-cycle of `0`: `0 → 3 → 6 → 1 → 0`. -/
theorem cycle_of_0 : f 0 = 3 ∧ f 3 = 6 ∧ f 6 = 1 ∧ f 1 = 0 ∧ f^[4] 0 = 0 := by
  have h0 : f 0 = 3 := f_eq_of_fast (by decide) (by decide) (by decide)
  have h3 : f 3 = 6 := f_eq_of_fast (by decide) (by decide) (by decide)
  have h6 : f 6 = 1 := f_eq_of_fast (by decide) (by decide) (by decide)
  have h1 : f 1 = 0 := f_eq_of_fast (by decide) (by decide) (by decide)
  refine ⟨h0, h3, h6, h1, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one, h0, h3, h6, h1]

/-- Helper for evaluating `mirrorA ∘ mirrorC` via `mirrorA_mirrorC_formula`. -/
private theorem ac_step_eval {n s : ℕ} (hlo : s ^ 2 ≤ n) (hhi : n < (s + 1) ^ 2) :
    (mirrorA ∘ mirrorC) n =
      if s ≤ n - s ^ 2 then (s + 1) ^ 2 + (n - s ^ 2 + 2) else (s - 1) ^ 2 + (n - s ^ 2) := by
  have h := mirrorA_mirrorC_formula n
  dsimp only at h
  rw [sqrt_eq_iff_mem_sq_block.mpr ⟨hlo, hhi⟩] at h
  exact h

/-- Concrete `mirrorA ∘ mirrorC` orbit starting at `10`: `10 → 5 → 2 → 7 → 14 → 23`. -/
theorem neighbour_AC_orbit_10 :
    (mirrorA ∘ mirrorC) 10 = 5 ∧
    (mirrorA ∘ mirrorC) 5 = 2 ∧
    (mirrorA ∘ mirrorC) 2 = 7 ∧
    (mirrorA ∘ mirrorC) 7 = 14 ∧
    (mirrorA ∘ mirrorC) 14 = 23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ac_step_eval (s := 3) (by norm_num) (by norm_num)]; norm_num
  · rw [ac_step_eval (s := 2) (by norm_num) (by norm_num)]; norm_num
  · rw [ac_step_eval (s := 1) (by norm_num) (by norm_num)]; norm_num
  · rw [ac_step_eval (s := 2) (by norm_num) (by norm_num)]; norm_num
  · rw [ac_step_eval (s := 3) (by norm_num) (by norm_num)]; norm_num

/-- First five square-triangular walls for `mirrorA ∘ mirrorB`: `1, 36, 1225, 41616, 1413721`. -/
theorem sqTri_walls_first_5 :
    (List.range 5).map (fun k => (pellS k * pellM k) ^ 2) = [1, 36, 1225, 41616, 1413721] ∧
    ∀ k < 5, (pellS k * pellM k) ^ 2 = tri (pellG k) :=
  ⟨by decide, fun k _ => sqTri_eq k⟩

/-- Concrete Pell 4-cycles (Lemma 6) at levels `k = 0..5` (`g = 1, 8, 49, 288, 1681, 9800`). -/
theorem pell_four_cycles_first_6 :
    ∀ k < 6, let g := pellG k
      altStep 3 ((g - 1) * g) = (g + 1) * (g + 2) ∧ f^[4] ((g - 1) * g) = (g - 1) * g :=
  fun k _ => pellG_four_cycle k

end TwoMirrors
