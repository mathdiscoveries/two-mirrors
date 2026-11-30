/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors.MaxLeanMeander
public import TwoMirrors.MaxLeanGatesCert
public import TwoMirrors.PellGate

import Mathlib.Tactic

/-!
# Pure-Kernel Pell Gate Orbit Proofs (`g_1..g_15` Full + `g_25` Periodicity)

Combines the Euclidean meander soundness theorem (`MaxLeanMeander`) with the `Init`-only
chunked certificates (`MaxLeanGatesCert`) to prove unconditionally in pure-kernel Lean 4:
1. Exact gate-orbit periods (with exact minimality), exact orbit minima, exact orbit maxima,
   and exact pronic pairs for all 15 Pell levels `k = 1..15` (`pellG 0` through `pellG 14`),
   matching Table 1 of Draft 1 (`g_1 = 1` through `g_15 = 76,069,501,249`).
2. `all_periodic_lt_g15 : ∀ n < 76069501249, IsPeriodic f n` via Pell Gate Reduction.
3. Bonus right-half periodicity at `k = 25` (`g_25 = 3,441,313,796,169,221,281`), proving
   unconditionally `all_periodic_lt_g25 : ∀ n < 3441313796169221281, IsPeriodic f n`
   (every integer below `3.44 × 10^18` is periodic under `f`).
-/

@[expose] public section

namespace TwoMirrors

/-! ### General `streamAdvance` formulas -/

private theorem streamAdvance_sqUp :
    ∀ n s0 p0, streamAdvance .sqUp n s0 p0 = (s0 + n, p0 + (s0 + n) ^ 2 - s0 ^ 2) := by
  intro n
  induction n with
  | zero => intro s0 p0; simp [streamAdvance]
  | succ n ih =>
    intro s0 p0
    simp only [streamAdvance, streamNext, ih]
    have h1 : (s0 + 1) ^ 2 ≤ (s0 + 1 + n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : s0 ^ 2 ≤ (s0 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (s0 + 1) ^ 2 = s0 ^ 2 + (2 * s0 + 1) := by ring
    have h4 : (s0 + (n + 1)) ^ 2 = (s0 + 1 + n) ^ 2 := by ring
    exact Prod.ext (by omega) (by omega)

private theorem streamAdvance_dblUp :
    ∀ n m0 p0, streamAdvance .dblUp n m0 p0 = (m0 + n, p0 + 2 * (m0 + n) ^ 2 - 2 * m0 ^ 2) := by
  intro n
  induction n with
  | zero => intro m0 p0; simp [streamAdvance]
  | succ n ih =>
    intro m0 p0
    simp only [streamAdvance, streamNext, ih]
    have h1 : 2 * (m0 + 1) ^ 2 ≤ 2 * (m0 + 1 + n) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
    have h2 : 2 * m0 ^ 2 ≤ 2 * (m0 + 1) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
    have h3 : 2 * (m0 + 1) ^ 2 = 2 * m0 ^ 2 + (4 * m0 + 2) := by ring
    have h4 : 2 * (m0 + (n + 1)) ^ 2 = 2 * (m0 + 1 + n) ^ 2 := by ring
    exact Prod.ext (by omega) (by omega)

private theorem streamAdvance_sqDown :
    ∀ n s0 p0, streamAdvance .sqDown n s0 p0 =
      if n ≤ s0 then (s0 - n, p0 + (s0 + 1) ^ 2 - (s0 + 1 - n) ^ 2)
      else (0, p0 + (s0 + 1) ^ 2 + (n - (s0 + 1))) := by
  intro n
  induction n with
  | zero => intro s0 p0; simp [streamAdvance]
  | succ n ih =>
    intro s0 p0
    simp only [streamAdvance, streamNext, ih]
    by_cases hs0 : s0 = 0
    · subst hs0
      have h1 : ¬ n + 1 ≤ 0 := by omega
      simp only [Nat.zero_sub, h1, ite_false]
      split_ifs with hn0
      · have : n = 0 := by omega
        subst this; simp
      · exact Prod.ext rfl (by omega)
    · have hsub1 : s0 - 1 + 1 = s0 := by omega
      have hsq : (s0 + 1) ^ 2 = s0 ^ 2 + (2 * s0 + 1) := by ring
      by_cases hn : n ≤ s0 - 1
      · have hn1 : n + 1 ≤ s0 := by omega
        simp only [hn, hn1, ite_true]
        rw [hsub1]
        have hle1 : (s0 - n) ^ 2 ≤ s0 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hsub2 : s0 + 1 - (n + 1) = s0 - n := by omega
        rw [hsub2]
        exact Prod.ext (by omega) (by omega)
      · have hn1 : ¬ n + 1 ≤ s0 := by omega
        simp only [hn, hn1, ite_false]
        rw [hsub1]
        exact Prod.ext rfl (by omega)

private theorem streamAdvance_dblDown :
    ∀ n m0 p0, streamAdvance .dblDown n m0 p0 =
      if n ≤ m0 then (m0 - n, p0 + 2 * (m0 + 1) ^ 2 - 2 * (m0 + 1 - n) ^ 2)
      else (0, p0 + 2 * (m0 + 1) ^ 2 + 2 * (n - (m0 + 1))) := by
  intro n
  induction n with
  | zero => intro m0 p0; simp [streamAdvance]
  | succ n ih =>
    intro m0 p0
    simp only [streamAdvance, streamNext, ih]
    by_cases hm0 : m0 = 0
    · subst hm0
      have h1 : ¬ n + 1 ≤ 0 := by omega
      simp only [Nat.zero_sub, h1, ite_false]
      split_ifs with hn0
      · have : n = 0 := by omega
        subst this; simp
      · exact Prod.ext rfl (by omega)
    · have hsub1 : m0 - 1 + 1 = m0 := by omega
      have hsq : 2 * (m0 + 1) ^ 2 = 2 * m0 ^ 2 + (4 * m0 + 2) := by ring
      by_cases hn : n ≤ m0 - 1
      · have hn1 : n + 1 ≤ m0 := by omega
        simp only [hn, hn1, ite_true]
        rw [hsub1]
        have hle1 : 2 * (m0 - n) ^ 2 ≤ 2 * m0 ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
        have hsub2 : m0 + 1 - (n + 1) = m0 - n := by omega
        rw [hsub2]
        exact Prod.ext (by omega) (by omega)
      · have hn1 : ¬ n + 1 ≤ m0 := by omega
        simp only [hn, hn1, ite_false]
        rw [hsub1]
        exact Prod.ext rfl (by omega)

/-! ### Cut Involutions and Initial `GateInv` (Both Pell Sign Cases, Right & Left) -/

/-- Right-side cut involutions for Case Neg (`2 * m^2 = s^2 + 1`, `g = s^2`). -/
def rightNegTau0 (g i : ℕ) : ℕ := mirrorA (g + i) - g
def rightNegTau1 (g i : ℕ) : ℕ := if i = 0 then 0 else mirrorD (g + i) - g

theorem rightNegTau0_involutive {s : ℕ} : Function.Involutive (rightNegTau0 (s ^ 2)) := by
  intro i
  unfold rightNegTau0
  have hge : s ^ 2 ≤ mirrorA (s ^ 2 + i) := by
    by_contra hlt; push Not at hlt
    have := (mirrorA_lt_sq_iff (s ^ 2 + i) s).mp hlt; omega
  rw [show s ^ 2 + (mirrorA (s ^ 2 + i) - s ^ 2) = mirrorA (s ^ 2 + i) by omega,
      mirrorA_involutive]
  omega

theorem rightNegTau1_involutive {s m : ℕ} (h : 2 * m ^ 2 = s ^ 2 + 1) :
    Function.Involutive (rightNegTau1 (s ^ 2)) := by
  intro i
  unfold rightNegTau1
  by_cases hi : i = 0
  · subst hi; simp
  · simp only [hi, ite_false]
    have hge : 2 * m ^ 2 ≤ mirrorD (s ^ 2 + i) := by
      by_contra hlt; push Not at hlt
      have := (mirrorD_lt_dbl_sq_iff (s ^ 2 + i) m).mp hlt; omega
    have hne : mirrorD (s ^ 2 + i) - s ^ 2 ≠ 0 := by omega
    simp only [hne, ite_false]
    rw [show s ^ 2 + (mirrorD (s ^ 2 + i) - s ^ 2) = mirrorD (s ^ 2 + i) by omega,
        mirrorD_involutive]
    omega

theorem rightNeg_init_inv {s m : ℕ} (h : 2 * m ^ 2 = s ^ 2 + 1) :
    GateInv (rightNegTau0 (s ^ 2)) (rightNegTau1 (s ^ 2)) .sqUp .dblUp 0 true
      ⟨0, s, m, 0, 1, [], [initBlock 1 0], none⟩ := by
  refine ⟨rfl, ⟨initBlock_valid ⟨by omega, ?_⟩, rfl⟩, ?_, ?_, fun _ hc => by cases hc⟩
  · intro k hk; have hk0 : k = 0 := by omega
    subst hk0; simp [stepSide, rightNegTau1]
  · intro n
    rw [streamAdvance_sqUp]
    dsimp only [streamNext]
    refine ⟨by omega, ?_⟩
    intro k hk
    show rightNegTau0 (s ^ 2) (0 + (s + n) ^ 2 - s ^ 2 + k) =
      0 + (s + n) ^ 2 - s ^ 2 + (2 * (s + n) + 1) - 1 - k
    unfold rightNegTau0
    have hle : s ^ 2 ≤ (s + n) ^ 2 := by nlinarith
    have hsum : s ^ 2 + (0 + (s + n) ^ 2 - s ^ 2 + k) = (s + n) ^ 2 + k := by omega
    rw [hsum]
    have hlo : (s + n) ^ 2 ≤ (s + n) ^ 2 + k := by omega
    have hhi : (s + n) ^ 2 + k < (s + n + 1) ^ 2 := by nlinarith
    rw [mirrorA_eq_of_mem_block hlo hhi]
    have h2 : 2 * (s + n) * (s + n + 1) = 2 * (s + n) ^ 2 + 2 * (s + n) := by ring
    omega
  · intro n
    rw [streamAdvance_dblUp]
    dsimp only [streamNext]
    refine ⟨by omega, ?_⟩
    intro k hk
    show rightNegTau1 (s ^ 2) (1 + 2 * (m + n) ^ 2 - 2 * m ^ 2 + k) =
      1 + 2 * (m + n) ^ 2 - 2 * m ^ 2 + (4 * (m + n) + 2) - 1 - k
    unfold rightNegTau1
    have hle : 2 * m ^ 2 ≤ 2 * (m + n) ^ 2 := by nlinarith
    have hne : 1 + 2 * (m + n) ^ 2 - 2 * m ^ 2 + k ≠ 0 := by omega
    simp only [hne, ite_false]
    have hsum : s ^ 2 + (1 + 2 * (m + n) ^ 2 - 2 * m ^ 2 + k) = 2 * (m + n) ^ 2 + k := by omega
    rw [hsum]
    have hlo : 2 * (m + n) ^ 2 ≤ 2 * (m + n) ^ 2 + k := by omega
    have hhi : 2 * (m + n) ^ 2 + k < 2 * (m + n + 1) ^ 2 := by nlinarith
    rw [mirrorD_eq_of_mem_block hlo hhi]
    have h2 : (2 * (m + n) + 1) ^ 2 = 4 * (m + n) ^ 2 + 4 * (m + n) + 1 := by ring
    omega

/-- Right-side cut involutions for Case Pos (`s^2 = 2 * m^2 + 1`, `g = 2 * m^2`). -/
def rightPosTau0 (g i : ℕ) : ℕ := if i = 0 then 0 else mirrorA (g + i) - g
def rightPosTau1 (g i : ℕ) : ℕ := mirrorD (g + i) - g

theorem rightPosTau0_involutive {s m : ℕ} (h : s ^ 2 = 2 * m ^ 2 + 1) :
    Function.Involutive (rightPosTau0 (2 * m ^ 2)) := by
  intro i
  unfold rightPosTau0
  by_cases hi : i = 0
  · subst hi; simp
  · simp only [hi, ite_false]
    have hge : s ^ 2 ≤ mirrorA (2 * m ^ 2 + i) := by
      by_contra hlt; push Not at hlt
      have := (mirrorA_lt_sq_iff (2 * m ^ 2 + i) s).mp hlt; omega
    have hne : mirrorA (2 * m ^ 2 + i) - 2 * m ^ 2 ≠ 0 := by omega
    simp only [hne, ite_false]
    rw [show 2 * m ^ 2 + (mirrorA (2 * m ^ 2 + i) - 2 * m ^ 2) = mirrorA (2 * m ^ 2 + i) by omega,
        mirrorA_involutive]
    omega

theorem rightPosTau1_involutive {m : ℕ} : Function.Involutive (rightPosTau1 (2 * m ^ 2)) := by
  intro i
  unfold rightPosTau1
  have hge : 2 * m ^ 2 ≤ mirrorD (2 * m ^ 2 + i) := by
    by_contra hlt; push Not at hlt
    have := (mirrorD_lt_dbl_sq_iff (2 * m ^ 2 + i) m).mp hlt; omega
  rw [show 2 * m ^ 2 + (mirrorD (2 * m ^ 2 + i) - 2 * m ^ 2) = mirrorD (2 * m ^ 2 + i) by omega,
      mirrorD_involutive]
  omega

theorem rightPos_init_inv {s m : ℕ} (h : s ^ 2 = 2 * m ^ 2 + 1) :
    GateInv (rightPosTau0 (2 * m ^ 2)) (rightPosTau1 (2 * m ^ 2)) .sqUp .dblUp 0 false
      ⟨0, s, m, 1, 0, [initBlock 1 0], [], none⟩ := by
  refine ⟨⟨initBlock_valid ⟨by omega, ?_⟩, rfl⟩, rfl, ?_, ?_, fun _ hc => by cases hc⟩
  · intro k hk; have hk0 : k = 0 := by omega
    subst hk0; simp [stepSide, rightPosTau0]
  · intro n
    rw [streamAdvance_sqUp]
    dsimp only [streamNext]
    refine ⟨by omega, ?_⟩
    intro k hk
    show rightPosTau0 (2 * m ^ 2) (1 + (s + n) ^ 2 - s ^ 2 + k) =
      1 + (s + n) ^ 2 - s ^ 2 + (2 * (s + n) + 1) - 1 - k
    unfold rightPosTau0
    have hle : s ^ 2 ≤ (s + n) ^ 2 := by nlinarith
    have hne : 1 + (s + n) ^ 2 - s ^ 2 + k ≠ 0 := by omega
    simp only [hne, ite_false]
    have hsum : 2 * m ^ 2 + (1 + (s + n) ^ 2 - s ^ 2 + k) = (s + n) ^ 2 + k := by omega
    rw [hsum]
    have hlo : (s + n) ^ 2 ≤ (s + n) ^ 2 + k := by omega
    have hhi : (s + n) ^ 2 + k < (s + n + 1) ^ 2 := by nlinarith
    rw [mirrorA_eq_of_mem_block hlo hhi]
    have h2 : 2 * (s + n) * (s + n + 1) = 2 * (s + n) ^ 2 + 2 * (s + n) := by ring
    omega
  · intro n
    rw [streamAdvance_dblUp]
    dsimp only [streamNext]
    refine ⟨by omega, ?_⟩
    intro k hk
    show rightPosTau1 (2 * m ^ 2) (0 + 2 * (m + n) ^ 2 - 2 * m ^ 2 + k) =
      0 + 2 * (m + n) ^ 2 - 2 * m ^ 2 + (4 * (m + n) + 2) - 1 - k
    unfold rightPosTau1
    have hle : 2 * m ^ 2 ≤ 2 * (m + n) ^ 2 := by nlinarith
    have hsum : 2 * m ^ 2 + (0 + 2 * (m + n) ^ 2 - 2 * m ^ 2 + k) = 2 * (m + n) ^ 2 + k := by omega
    rw [hsum]
    have hlo : 2 * (m + n) ^ 2 ≤ 2 * (m + n) ^ 2 + k := by omega
    have hhi : 2 * (m + n) ^ 2 + k < 2 * (m + n + 1) ^ 2 := by nlinarith
    rw [mirrorD_eq_of_mem_block hlo hhi]
    have h2 : (2 * (m + n) + 1) ^ 2 = 4 * (m + n) ^ 2 + 4 * (m + n) + 1 := by ring
    omega

/-- Left-side cut involutions for Case Neg (`2 * m^2 = s^2 + 1`, `g = s^2`, `rem = 4*m - 4`). -/
def leftNegTau0 (g i : ℕ) : ℕ :=
  if i < g then g - 1 - mirrorA (g - 1 - i) else i

def leftNegTau1 (g rem i : ℕ) : ℕ :=
  if i < rem then rem - 1 - i
  else if i = rem then rem
  else if i < g then g - 1 - mirrorD (g - 1 - i)
  else if (i - g) % 2 = 0 then i + 1 else i - 1

/-- Inside `[0, rem)`, `rem - 1 - i` agrees with `g - 1 - mirrorD (g - 1 - i)`. -/
private theorem leftNegTau1_eq_mirrorD {s m i : ℕ} (hm : 1 ≤ m) (h : 2 * m ^ 2 = s ^ 2 + 1)
    (hi : i < s ^ 2) (hne : i ≠ 4 * m - 4) :
    leftNegTau1 (s ^ 2) (4 * m - 4) i = s ^ 2 - 1 - mirrorD (s ^ 2 - 1 - i) := by
  unfold leftNegTau1
  by_cases hlt : i < 4 * m - 4
  · simp only [hlt, ite_true]
    have h2m : 2 * (m - 1) ^ 2 + 4 * m = 2 * m ^ 2 + 2 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have hlo : 2 * (m - 1) ^ 2 ≤ s ^ 2 - 1 - i := by omega
    have hhi : s ^ 2 - 1 - i < 2 * ((m - 1) + 1) ^ 2 := by
      rw [show m - 1 + 1 = m by omega]; omega
    rw [mirrorD_eq_of_mem_block hlo hhi]
    have hsq : (2 * (m - 1) + 1) ^ 2 + 4 * m = 4 * m ^ 2 + 1 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    omega
  · simp only [hlt, hne, hi, ite_false, ite_true]

theorem leftNegTau0_involutive {s : ℕ} : Function.Involutive (leftNegTau0 (s ^ 2)) := by
  intro i
  unfold leftNegTau0
  by_cases hi : i < s ^ 2
  · simp only [hi, ite_true]
    have hA : mirrorA (s ^ 2 - 1 - i) < s ^ 2 := (mirrorA_lt_sq_iff _ s).mpr (by omega)
    have hlt2 : s ^ 2 - 1 - mirrorA (s ^ 2 - 1 - i) < s ^ 2 := by omega
    simp only [hlt2, ite_true]
    rw [show s ^ 2 - 1 - (s ^ 2 - 1 - mirrorA (s ^ 2 - 1 - i)) = mirrorA (s ^ 2 - 1 - i) by omega,
        mirrorA_involutive]
    omega
  · simp only [hi, ite_false]

theorem leftNegTau1_involutive {s m : ℕ} (hm : 1 ≤ m) (h : 2 * m ^ 2 = s ^ 2 + 1) :
    Function.Involutive (leftNegTau1 (s ^ 2) (4 * m - 4)) := by
  intro i
  unfold leftNegTau1
  have hrem_lt : 4 * m - 4 < s ^ 2 := by
    have : 4 * m ≤ 2 * m ^ 2 + 2 := by nlinarith
    omega
  have h2m : 2 * (m - 1) ^ 2 + 4 * m = 2 * m ^ 2 + 2 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  by_cases h1 : i < 4 * m - 4
  · simp only [h1, ite_true, show 4 * m - 4 - 1 - i < 4 * m - 4 by omega]
    omega
  · by_cases h2 : i = 4 * m - 4
    · subst h2; simp
    · by_cases h3 : i < s ^ 2
      · simp only [h1, h2, h3, ite_false, ite_true]
        have hlt_x0 : s ^ 2 - 1 - i < 2 * (m - 1) ^ 2 := by omega
        have hD : mirrorD (s ^ 2 - 1 - i) < 2 * (m - 1) ^ 2 :=
          (mirrorD_lt_dbl_sq_iff _ (m - 1)).mpr hlt_x0
        have hgt_rem : 4 * m - 4 < s ^ 2 - 1 - mirrorD (s ^ 2 - 1 - i) := by omega
        have hlt_g : s ^ 2 - 1 - mirrorD (s ^ 2 - 1 - i) < s ^ 2 := by omega
        have hn1 : ¬ s ^ 2 - 1 - mirrorD (s ^ 2 - 1 - i) < 4 * m - 4 := by omega
        have hn2 : s ^ 2 - 1 - mirrorD (s ^ 2 - 1 - i) ≠ 4 * m - 4 := by omega
        simp only [hn1, hn2, hlt_g, ite_false, ite_true]
        rw [show s ^ 2 - 1 - (s ^ 2 - 1 - mirrorD (s ^ 2 - 1 - i)) = mirrorD (s ^ 2 - 1 - i) by omega,
            mirrorD_involutive]
        omega
      · simp only [h1, h2, h3, ite_false]
        by_cases hev : (i - s ^ 2) % 2 = 0
        · simp only [hev, ite_true]
          have hn1 : ¬ i + 1 < 4 * m - 4 := by omega
          have hn2 : i + 1 ≠ 4 * m - 4 := by omega
          have hn3 : ¬ i + 1 < s ^ 2 := by omega
          have hodd : (i + 1 - s ^ 2) % 2 ≠ 0 := by omega
          simp only [hn1, hn2, hn3, hodd, ite_false]; omega
        · simp only [hev, ite_false]
          have hn1 : ¬ i - 1 < 4 * m - 4 := by omega
          have hn2 : i - 1 ≠ 4 * m - 4 := by omega
          have hn3 : ¬ i - 1 < s ^ 2 := by omega
          have hev2 : (i - 1 - s ^ 2) % 2 = 0 := by omega
          simp only [hn1, hn2, hn3, hev2, ite_false, ite_true]; omega

private theorem leftNeg_stream0_valid {s m : ℕ} (hs : 1 ≤ s) (_hm : 1 ≤ m)
    (_h : 2 * m ^ 2 = s ^ 2 + 1) :
    StreamValid (leftNegTau0 (s ^ 2)) (leftNegTau1 (s ^ 2) (4 * m - 4)) false .sqDown (s - 1) 0 := by
  intro n
  rw [streamAdvance_sqDown]
  have hs1 : s - 1 + 1 = s := by omega
  by_cases hn : n ≤ s - 1
  · simp only [hn, ite_true, streamNext]
    refine ⟨by omega, ?_⟩
    intro k hk
    show leftNegTau0 (s ^ 2) (0 + (s - 1 + 1) ^ 2 - (s - 1 + 1 - n) ^ 2 + k) =
      0 + (s - 1 + 1) ^ 2 - (s - 1 + 1 - n) ^ 2 + (2 * (s - 1 - n) + 1) - 1 - k
    unfold leftNegTau0
    set r := s - 1 - n
    have hr1 : s - n = r + 1 := by omega
    rw [hs1, hr1]
    have hle : (r + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hlt : 0 + s ^ 2 - (r + 1) ^ 2 + k < s ^ 2 := by
      have : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
      omega
    simp only [hlt, ite_true]
    have harg : s ^ 2 - 1 - (0 + s ^ 2 - (r + 1) ^ 2 + k) = (r + 1) ^ 2 - 1 - k := by omega
    rw [harg]
    have hlo : r ^ 2 ≤ (r + 1) ^ 2 - 1 - k := by
      have : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
      omega
    have hhi : (r + 1) ^ 2 - 1 - k < (r + 1) ^ 2 := by
      have : 1 ≤ (r + 1) ^ 2 := by nlinarith
      omega
    rw [mirrorA_eq_of_mem_block hlo hhi]
    have h1 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
    have h2 : 2 * r * (r + 1) = 2 * r ^ 2 + 2 * r := by ring
    omega
  · simp only [hn, ite_false, streamNext]
    refine ⟨by omega, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    show leftNegTau0 (s ^ 2) (0 + (s - 1 + 1) ^ 2 + (n - (s - 1 + 1)) + 0) = _
    unfold leftNegTau0
    rw [hs1]
    have hge : ¬ 0 + s ^ 2 + (n - s) + 0 < s ^ 2 := by omega
    simp only [hge, ite_false]; omega

theorem leftNeg_init_inv_m1 :
    GateInv (leftNegTau0 1) (leftNegTau1 1 0) .sqDown .dblDown 0 true
      ⟨0, 0, 0, 0, 1, [], [initBlock 1 0], none⟩ := by
  have hs0 := leftNeg_stream0_valid (s := 1) (m := 1) (by omega) (by omega) (by norm_num)
  refine ⟨rfl, ⟨initBlock_valid ⟨by omega, ?_⟩, rfl⟩, by simpa using hs0, ?_, fun _ hc => by cases hc⟩
  · intro k hk; have hk0 : k = 0 := by omega
    subst hk0; simp [stepSide, leftNegTau1]
  · intro n
    rw [streamAdvance_dblDown]
    cases n with
    | zero =>
      simp only [Nat.le_refl, ite_true, streamNext]
      refine ⟨by omega, ?_⟩
      intro k hk
      show leftNegTau1 1 0 (1 + 2 * (0 + 1) ^ 2 - 2 * (0 + 1 - 0) ^ 2 + k) = _
      unfold leftNegTau1
      interval_cases k <;> decide
    | succ n =>
      have hgt : ¬ n + 1 ≤ 0 := by omega
      simp only [hgt, ite_false, streamNext]
      refine ⟨by omega, ?_⟩
      intro k hk
      show leftNegTau1 1 0 (1 + 2 * (0 + 1) ^ 2 + 2 * (n + 1 - (0 + 1)) + k) = _
      unfold leftNegTau1
      have hpos : 1 + 2 * (0 + 1) ^ 2 + 2 * (n + 1 - (0 + 1)) = 1 + 2 * (n + 1) := by omega
      rw [hpos]
      have hn1 : ¬ 1 + 2 * (n + 1) + k < 0 := by omega
      have hn2 : 1 + 2 * (n + 1) + k ≠ 0 := by omega
      have hn3 : ¬ 1 + 2 * (n + 1) + k < 1 := by omega
      simp only [hn1, hn2, hn3, ite_false]
      have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · have hev : (1 + 2 * (n + 1) + 0 - 1) % 2 = 0 := by omega
        simp only [hev, ite_true]; omega
      · have hodd : (1 + 2 * (n + 1) + 1 - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ite_false]; omega

theorem leftNeg_init_inv {s m : ℕ} (hs : 1 ≤ s) (hm : 2 ≤ m) (h : 2 * m ^ 2 = s ^ 2 + 1) :
    GateInv (leftNegTau0 (s ^ 2)) (leftNegTau1 (s ^ 2) (4 * m - 4)) .sqDown .dblDown (4 * m - 4) true
      ⟨0, s - 1, m - 2, 0, 4 * m - 3, [], [initBlock (4 * m - 4) 0, initBlock 1 (4 * m - 4)], none⟩ := by
  have hs0 := leftNeg_stream0_valid hs (by omega) h
  refine ⟨rfl, ⟨initBlock_valid ⟨by omega, ?_⟩, ?_, by dsimp only [FrontValid, initBlock]; omega⟩,
          hs0, ?_, fun _ hc => by cases hc⟩
  · intro k hk
    show leftNegTau1 (s ^ 2) (4 * m - 4) (0 + k) = 0 + (4 * m - 4) - 1 - k
    unfold leftNegTau1
    simp only [Nat.zero_add, hk, ite_true]
  · change BlockValid _ _ 0 true (0 + (4 * m - 4)) (initBlock 1 (4 * m - 4))
    rw [Nat.zero_add]
    exact initBlock_valid ⟨by omega, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      show leftNegTau1 (s ^ 2) (4 * m - 4) (4 * m - 4 + 0) = 4 * m - 4 + 1 - 1 - 0
      unfold leftNegTau1
      simp only [Nat.add_zero, lt_irrefl, ite_false, ite_true]; omega⟩
  · intro n
    rw [streamAdvance_dblDown]
    have hbase : 4 * m - 3 + 2 * (m - 2 + 1) ^ 2 = s ^ 2 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : 2 * (m' + 2) ^ 2 = 2 * (m' + 1) ^ 2 + 4 * m' + 6 := by ring
      omega
    by_cases hn : n ≤ m - 2
    · simp only [hn, ite_true, streamNext]
      refine ⟨by omega, ?_⟩
      intro k hk
      show leftNegTau1 (s ^ 2) (4 * m - 4)
        (4 * m - 3 + 2 * (m - 2 + 1) ^ 2 - 2 * (m - 2 + 1 - n) ^ 2 + k) = _
      rw [hbase]
      set r := m - 2 - n
      have hr1 : m - 2 + 1 - n = r + 1 := by omega
      rw [hr1]
      have h2r : 2 * (r + 1) ^ 2 = 2 * r ^ 2 + 4 * r + 2 := by ring
      have hle_x0 : 2 * (r + 1) ^ 2 ≤ 2 * (m - 1) ^ 2 := by
        have : r + 1 ≤ m - 1 := by omega
        nlinarith
      have hx0_eq : 2 * (m - 1) ^ 2 = s ^ 2 - (4 * m - 3) := by
        rw [show m - 2 + 1 = m - 1 by omega] at hbase
        omega
      have hgt_rem : 4 * m - 4 < s ^ 2 - 2 * (r + 1) ^ 2 + k := by omega
      have hlt_g : s ^ 2 - 2 * (r + 1) ^ 2 + k < s ^ 2 := by omega
      rw [leftNegTau1_eq_mirrorD (by omega) h hlt_g (by omega)]
      have harg : s ^ 2 - 1 - (s ^ 2 - 2 * (r + 1) ^ 2 + k) = 2 * (r + 1) ^ 2 - 1 - k := by omega
      rw [harg]
      have hlo : 2 * r ^ 2 ≤ 2 * (r + 1) ^ 2 - 1 - k := by omega
      have hhi : 2 * (r + 1) ^ 2 - 1 - k < 2 * (r + 1) ^ 2 := by omega
      rw [mirrorD_eq_of_mem_block hlo hhi]
      have hsq : (2 * r + 1) ^ 2 = 4 * r ^ 2 + 4 * r + 1 := by ring
      omega
    · simp only [hn, ite_false, streamNext]
      refine ⟨by omega, ?_⟩
      intro k hk
      show leftNegTau1 (s ^ 2) (4 * m - 4)
        (4 * m - 3 + 2 * (m - 2 + 1) ^ 2 + 2 * (n - (m - 2 + 1)) + k) = _
      rw [hbase]
      unfold leftNegTau1
      have hrem_lt : 4 * m - 4 < s ^ 2 := by
        have : 4 * m ≤ 2 * m ^ 2 + 2 := by nlinarith
        omega
      have hn1 : ¬ s ^ 2 + 2 * (n - (m - 2 + 1)) + k < 4 * m - 4 := by omega
      have hn2 : s ^ 2 + 2 * (n - (m - 2 + 1)) + k ≠ 4 * m - 4 := by omega
      have hn3 : ¬ s ^ 2 + 2 * (n - (m - 2 + 1)) + k < s ^ 2 := by omega
      simp only [hn1, hn2, hn3, ite_false]
      have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · have hev : (s ^ 2 + 2 * (n - (m - 2 + 1)) + 0 - s ^ 2) % 2 = 0 := by omega
        simp only [hev, ite_true]; omega
      · have hodd : (s ^ 2 + 2 * (n - (m - 2 + 1)) + 1 - s ^ 2) % 2 ≠ 0 := by omega
        simp only [hodd, ite_false]; omega

/-- Left-side cut involutions for Case Pos (`s^2 = 2 * m^2 + 1`, `g = 2 * m^2`, `rem = 2*s - 3`). -/
def leftPosTau0 (g rem i : ℕ) : ℕ :=
  if i < rem then rem - 1 - i
  else if i = rem then rem
  else if i < g then g - 1 - mirrorA (g - 1 - i)
  else i

def leftPosTau1 (g i : ℕ) : ℕ :=
  if i < g then g - 1 - mirrorD (g - 1 - i)
  else if (i - g) % 2 = 0 then i + 1 else i - 1

private theorem leftPosTau0_eq_mirrorA {s m i : ℕ} (hs : 3 ≤ s) (h : s ^ 2 = 2 * m ^ 2 + 1)
    (hi : i < 2 * m ^ 2) (hne : i ≠ 2 * s - 3) :
    leftPosTau0 (2 * m ^ 2) (2 * s - 3) i = 2 * m ^ 2 - 1 - mirrorA (2 * m ^ 2 - 1 - i) := by
  unfold leftPosTau0
  by_cases hlt : i < 2 * s - 3
  · simp only [hlt, ite_true]
    have hsq : (s - 1) ^ 2 + 2 * s = s ^ 2 + 1 := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have hlo : (s - 1) ^ 2 ≤ 2 * m ^ 2 - 1 - i := by omega
    have hhi : 2 * m ^ 2 - 1 - i < (s - 1 + 1) ^ 2 := by
      rw [show s - 1 + 1 = s by omega]; omega
    rw [mirrorA_eq_of_mem_block hlo hhi]
    have h2 : 2 * (s - 1) * (s - 1 + 1) + 2 * s = 2 * s ^ 2 := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    omega
  · simp only [hlt, hne, hi, ite_false, ite_true]

theorem leftPosTau0_involutive {s m : ℕ} (hs : 3 ≤ s) (h : s ^ 2 = 2 * m ^ 2 + 1) :
    Function.Involutive (leftPosTau0 (2 * m ^ 2) (2 * s - 3)) := by
  intro i
  unfold leftPosTau0
  have hrem_lt : 2 * s - 3 < 2 * m ^ 2 := by
    have : 2 * s ≤ s ^ 2 + 1 := by nlinarith
    omega
  have hsq : (s - 1) ^ 2 + 2 * s = s ^ 2 + 1 := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  by_cases h1 : i < 2 * s - 3
  · simp only [h1, ite_true, show 2 * s - 3 - 1 - i < 2 * s - 3 by omega]; omega
  · by_cases h2 : i = 2 * s - 3
    · subst h2; simp
    · by_cases h3 : i < 2 * m ^ 2
      · simp only [h1, h2, h3, ite_false, ite_true]
        have hlt_x : 2 * m ^ 2 - 1 - i < (s - 1) ^ 2 := by omega
        have hA : mirrorA (2 * m ^ 2 - 1 - i) < (s - 1) ^ 2 :=
          (mirrorA_lt_sq_iff _ (s - 1)).mpr hlt_x
        have hgt_rem : 2 * s - 3 < 2 * m ^ 2 - 1 - mirrorA (2 * m ^ 2 - 1 - i) := by omega
        have hlt_g : 2 * m ^ 2 - 1 - mirrorA (2 * m ^ 2 - 1 - i) < 2 * m ^ 2 := by omega
        have hn1 : ¬ 2 * m ^ 2 - 1 - mirrorA (2 * m ^ 2 - 1 - i) < 2 * s - 3 := by omega
        have hn2 : 2 * m ^ 2 - 1 - mirrorA (2 * m ^ 2 - 1 - i) ≠ 2 * s - 3 := by omega
        simp only [hn1, hn2, hlt_g, ite_false, ite_true]
        rw [show 2 * m ^ 2 - 1 - (2 * m ^ 2 - 1 - mirrorA (2 * m ^ 2 - 1 - i)) =
            mirrorA (2 * m ^ 2 - 1 - i) by omega, mirrorA_involutive]
        omega
      · simp only [h1, h2, h3, ite_false]

theorem leftPosTau1_involutive {m : ℕ} : Function.Involutive (leftPosTau1 (2 * m ^ 2)) := by
  intro i
  unfold leftPosTau1
  by_cases hi : i < 2 * m ^ 2
  · simp only [hi, ite_true]
    have hD : mirrorD (2 * m ^ 2 - 1 - i) < 2 * m ^ 2 := (mirrorD_lt_dbl_sq_iff _ m).mpr (by omega)
    have hlt2 : 2 * m ^ 2 - 1 - mirrorD (2 * m ^ 2 - 1 - i) < 2 * m ^ 2 := by omega
    simp only [hlt2, ite_true]
    rw [show 2 * m ^ 2 - 1 - (2 * m ^ 2 - 1 - mirrorD (2 * m ^ 2 - 1 - i)) =
        mirrorD (2 * m ^ 2 - 1 - i) by omega, mirrorD_involutive]
    omega
  · simp only [hi, ite_false]
    by_cases hev : (i - 2 * m ^ 2) % 2 = 0
    · simp only [hev, ite_true]
      have hn : ¬ i + 1 < 2 * m ^ 2 := by omega
      have hodd : (i + 1 - 2 * m ^ 2) % 2 ≠ 0 := by omega
      simp only [hn, hodd, ite_false]; omega
    · simp only [hev, ite_false]
      have hn : ¬ i - 1 < 2 * m ^ 2 := by omega
      have hev2 : (i - 1 - 2 * m ^ 2) % 2 = 0 := by omega
      simp only [hn, hev2, ite_false, ite_true]; omega

theorem leftPos_init_inv {s m : ℕ} (hs : 3 ≤ s) (hm : 2 ≤ m) (h : s ^ 2 = 2 * m ^ 2 + 1) :
    GateInv (leftPosTau0 (2 * m ^ 2) (2 * s - 3)) (leftPosTau1 (2 * m ^ 2)) .sqDown .dblDown (2 * s - 3) false
      ⟨0, s - 2, m - 1, 2 * s - 2, 0, [initBlock (2 * s - 3) 0, initBlock 1 (2 * s - 3)], [], none⟩ := by
  refine ⟨⟨initBlock_valid ⟨by omega, ?_⟩, ?_, by dsimp only [FrontValid, initBlock]; omega⟩,
          rfl, ?_, ?_, fun _ hc => by cases hc⟩
  · intro k hk
    show leftPosTau0 (2 * m ^ 2) (2 * s - 3) (0 + k) = 0 + (2 * s - 3) - 1 - k
    unfold leftPosTau0
    simp only [Nat.zero_add, hk, ite_true]
  · change BlockValid _ _ 0 false (0 + (2 * s - 3)) (initBlock 1 (2 * s - 3))
    rw [Nat.zero_add]
    exact initBlock_valid ⟨by omega, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      show leftPosTau0 (2 * m ^ 2) (2 * s - 3) (2 * s - 3 + 0) = 2 * s - 3 + 1 - 1 - 0
      unfold leftPosTau0
      simp only [Nat.add_zero, lt_irrefl, ite_false, ite_true]; omega⟩
  · intro n
    rw [streamAdvance_sqDown]
    have hbase : 2 * s - 2 + (s - 2 + 1) ^ 2 = 2 * m ^ 2 := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (s' + 2) ^ 2 = (s' + 1) ^ 2 + 2 * s' + 3 := by ring
      omega
    by_cases hn : n ≤ s - 2
    · simp only [hn, ite_true, streamNext]
      refine ⟨by omega, ?_⟩
      intro k hk
      show leftPosTau0 (2 * m ^ 2) (2 * s - 3)
        (2 * s - 2 + (s - 2 + 1) ^ 2 - (s - 2 + 1 - n) ^ 2 + k) = _
      rw [hbase]
      set r := s - 2 - n
      have hr1 : s - 2 + 1 - n = r + 1 := by omega
      rw [hr1]
      have hr_sq : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
      have hle_x : (r + 1) ^ 2 ≤ (s - 1) ^ 2 := by
        have : r + 1 ≤ s - 1 := by omega
        nlinarith
      have hx_eq : (s - 1) ^ 2 = 2 * m ^ 2 - (2 * s - 2) := by
        rw [show s - 2 + 1 = s - 1 by omega] at hbase
        omega
      have hgt_rem : 2 * s - 3 < 2 * m ^ 2 - (r + 1) ^ 2 + k := by omega
      have hlt_g : 2 * m ^ 2 - (r + 1) ^ 2 + k < 2 * m ^ 2 := by omega
      rw [leftPosTau0_eq_mirrorA hs h hlt_g (by omega)]
      have harg : 2 * m ^ 2 - 1 - (2 * m ^ 2 - (r + 1) ^ 2 + k) = (r + 1) ^ 2 - 1 - k := by omega
      rw [harg]
      have hlo : r ^ 2 ≤ (r + 1) ^ 2 - 1 - k := by omega
      have hhi : (r + 1) ^ 2 - 1 - k < (r + 1) ^ 2 := by omega
      rw [mirrorA_eq_of_mem_block hlo hhi]
      have h2 : 2 * r * (r + 1) = 2 * r ^ 2 + 2 * r := by ring
      omega
    · simp only [hn, ite_false, streamNext]
      refine ⟨by omega, ?_⟩
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      show leftPosTau0 (2 * m ^ 2) (2 * s - 3)
        (2 * s - 2 + (s - 2 + 1) ^ 2 + (n - (s - 2 + 1)) + 0) = _
      rw [hbase]
      unfold leftPosTau0
      have hrem_lt : 2 * s - 3 < 2 * m ^ 2 := by
        have : 2 * s ≤ s ^ 2 + 1 := by nlinarith
        omega
      have hn1 : ¬ 2 * m ^ 2 + (n - (s - 2 + 1)) + 0 < 2 * s - 3 := by omega
      have hn2 : 2 * m ^ 2 + (n - (s - 2 + 1)) + 0 ≠ 2 * s - 3 := by omega
      have hn3 : ¬ 2 * m ^ 2 + (n - (s - 2 + 1)) + 0 < 2 * m ^ 2 := by omega
      simp only [hn1, hn2, hn3, ite_false]; omega
  · intro n
    rw [streamAdvance_dblDown]
    have hm1 : m - 1 + 1 = m := by omega
    by_cases hn : n ≤ m - 1
    · simp only [hn, ite_true, streamNext]
      refine ⟨by omega, ?_⟩
      intro k hk
      show leftPosTau1 (2 * m ^ 2) (0 + 2 * (m - 1 + 1) ^ 2 - 2 * (m - 1 + 1 - n) ^ 2 + k) = _
      rw [hm1]
      set r := m - 1 - n
      have hr1 : m - n = r + 1 := by omega
      rw [hr1]
      have h2r : 2 * (r + 1) ^ 2 = 2 * r ^ 2 + 4 * r + 2 := by ring
      have hle : 2 * (r + 1) ^ 2 ≤ 2 * m ^ 2 := by
        have : r + 1 ≤ m := by omega
        nlinarith
      have hlt : 0 + 2 * m ^ 2 - 2 * (r + 1) ^ 2 + k < 2 * m ^ 2 := by omega
      unfold leftPosTau1
      simp only [hlt, ite_true]
      have harg : 2 * m ^ 2 - 1 - (0 + 2 * m ^ 2 - 2 * (r + 1) ^ 2 + k) = 2 * (r + 1) ^ 2 - 1 - k := by omega
      rw [harg]
      have hlo : 2 * r ^ 2 ≤ 2 * (r + 1) ^ 2 - 1 - k := by omega
      have hhi : 2 * (r + 1) ^ 2 - 1 - k < 2 * (r + 1) ^ 2 := by omega
      rw [mirrorD_eq_of_mem_block hlo hhi]
      have hsq : (2 * r + 1) ^ 2 = 4 * r ^ 2 + 4 * r + 1 := by ring
      omega
    · simp only [hn, ite_false, streamNext]
      refine ⟨by omega, ?_⟩
      intro k hk
      show leftPosTau1 (2 * m ^ 2) (0 + 2 * (m - 1 + 1) ^ 2 + 2 * (n - (m - 1 + 1)) + k) = _
      rw [hm1]
      unfold leftPosTau1
      have hge : ¬ 0 + 2 * m ^ 2 + 2 * (n - m) + k < 2 * m ^ 2 := by omega
      simp only [hge, ite_false]
      have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · have hev : (0 + 2 * m ^ 2 + 2 * (n - m) + 0 - 2 * m ^ 2) % 2 = 0 := by omega
        simp only [hev, ite_true]; omega
      · have hodd : (0 + 2 * m ^ 2 + 2 * (n - m) + 1 - 2 * m ^ 2) % 2 ≠ 0 := by omega
        simp only [hodd, ite_false]; omega

/-! ### Unified Gluing Theorem & Right-Only Periodicity Theorem -/

/-- Exact gate-orbit certificate bundling all properties proved for each Pell gate `g`. -/
def PellGateOrbitSpec (g L lo hi p q : ℕ) : Prop :=
  f^[L] g = g ∧
  (∀ j, 0 < j → j < L → f^[j] g ≠ g) ∧
  IsPeriodic f g ∧
  (∀ z : ℤ, lo ≤ (fEquiv ^ z) g) ∧
  (∃ z : ℤ, (fEquiv ^ z) g = lo) ∧
  (∀ z : ℤ, (fEquiv ^ z) g ≤ hi) ∧
  (∃ z : ℤ, (fEquiv ^ z) g = hi) ∧
  IsPronic p ∧ IsPronic q ∧ p < g ∧ g ≤ q ∧
  (∃ z : ℤ, (fEquiv ^ z) g = p) ∧
  (∃ z : ℤ, (fEquiv ^ z) g = q)

/-- Core bounce-cycle theorem: any uncut alternating path of `E` edges between two pronics `p` and
`q` with pairwise distinct vertices forms an exact `f`-cycle of minimal period `E + 1` whose
`ℤ`-orbit equals the exact set `{altWalk mirrorA mirrorD true j p | j ≤ E}`. -/
private theorem glued_path_cycle {p q E : ℕ}
    (hp : mirrorA p = p)
    (hq : mirrorA q = q)
    (hpath : altWalk mirrorA mirrorD true E p = q)
    (hE_even : E % 2 = 1)
    (hinj : ∀ i j, i < j → j ≤ E →
      altWalk mirrorA mirrorD true i p ≠ altWalk mirrorA mirrorD true j p) :
    let W := fun j => altWalk mirrorA mirrorD true j p
    f^[E + 1] p = p ∧
    (∀ j, 0 < j → j < E + 1 → f^[j] p ≠ p) ∧
    (∀ z : ℤ, ∃ j ≤ E, (fEquiv ^ z) p = W j) ∧
    (∀ j ≤ E, ∃ z : ℤ, (fEquiv ^ z) p = W j) := by
  intro W
  have hcomp_eq : compPerm mirrorA_involutive mirrorD_involutive = fEquiv := by
    ext x; rfl
  have hq_fix : stepSide mirrorA mirrorD (flipIfOddB true E) q = q := by
    rw [flipIfOddB_odd true hE_even]; exact hq
  have hp_fix : stepSide mirrorA mirrorD (flipIfOddB true (2 * E + 1)) p = p := by
    rw [flipIfOddB_odd true (by omega)]; exact hp
  have hbounce : ∀ k ≤ 2 * E + 1,
      altWalk mirrorA mirrorD true k p =
        if k ≤ E then W k else W (2 * E + 1 - k) := by
    intro k hk
    split_ifs with h1
    · rfl
    · have hb := altWalk_bounce mirrorA_involutive mirrorD_involutive hpath hq_fix (k - (E + 1)) (by omega)
      rw [show E + 1 + (k - (E + 1)) = k by omega,
          show E - (k - (E + 1)) = 2 * E + 1 - k by omega] at hb
      exact hb
  have hper : f^[E + 1] p = p := by
    change (mirrorA ∘ mirrorD)^[E + 1] p = p
    rw [← altWalk_even_true, show 2 * (E + 1) = (2 * E + 1) + 1 by omega, altWalk_succ_right]
    have h2E1 : altWalk mirrorA mirrorD true (2 * E + 1) p = p := by
      rw [hbounce (2 * E + 1) (le_refl _)]
      have : ¬ 2 * E + 1 ≤ E := by omega
      simp only [this, ite_false, Nat.sub_self]; rfl
    rw [h2E1, hp_fix]
  have hf_map : ∀ t < E + 1,
      f^[t] p = if 2 * t ≤ E then W (2 * t) else W (2 * E + 1 - 2 * t) := by
    intro t ht
    change (mirrorA ∘ mirrorD)^[t] p = _
    rw [← altWalk_even_true, hbounce (2 * t) (by omega)]
  have hmin : ∀ j, 0 < j → j < E + 1 → f^[j] p ≠ p := by
    intro j hj1 hj2 heq
    rw [hf_map j hj2] at heq
    split_ifs at heq with hle
    · exact hinj 0 (2 * j) (by omega) hle heq.symm
    · exact hinj 0 (2 * E + 1 - 2 * j) (by omega) (by omega) heq.symm
  have hz_red : ∀ z : ℤ, ∃ t < E + 1, (fEquiv ^ z) p = f^[t] p := by
    intro z
    set PZ : ℤ := ((E + 1 : ℕ) : ℤ)
    have hPZ : 0 < PZ := by positivity
    let rem := z % PZ
    let quo := z / PZ
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (ne_of_gt hPZ)
    have hrem_lt : rem < PZ := Int.emod_lt_of_pos z hPZ
    have hdiv : PZ * quo + rem = z := Int.mul_ediv_add_emod z PZ
    have hgP : (fEquiv ^ PZ) p = p := by
      show (fEquiv ^ ((E + 1 : ℕ) : ℤ)) p = p
      rw [fEquiv_zpow_natCast]; exact hper
    have hgPq : (fEquiv ^ (PZ * quo)) p = p := by
      rw [zpow_mul]
      induction quo using Int.induction_on with
      | zero => simp
      | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hgP]
      | pred k ih =>
        have : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
        rw [this, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        apply (fEquiv ^ PZ).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id, hgP]
    refine ⟨rem.toNat, by omega, ?_⟩
    rw [← hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, hgPq]
    conv_lhs => rw [← Int.toNat_of_nonneg hrem_nn]
    rw [fEquiv_zpow_natCast]
  refine ⟨hper, hmin, ?_, ?_⟩
  · intro z
    obtain ⟨t, ht, htz⟩ := hz_red z
    rw [htz, hf_map t ht]
    split_ifs with hle
    · exact ⟨2 * t, hle, rfl⟩
    · exact ⟨2 * E + 1 - 2 * t, by omega, rfl⟩
  · intro j hj
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨(r : ℤ), ?_⟩
      rw [fEquiv_zpow_natCast, hf_map r (by omega)]
      have hle : 2 * r ≤ E := by omega
      simp only [hle, ite_true]
      exact congrArg W (by omega)
    · set t := (2 * E + 1 - j) / 2
      have h2t : 2 * t = 2 * E + 1 - j := by omega
      refine ⟨(t : ℤ), ?_⟩
      rw [fEquiv_zpow_natCast, hf_map t (by omega)]
      have hgt : ¬ 2 * t ≤ E := by omega
      simp only [hgt, ite_false]
      exact congrArg W (by omega)

/-- Gluing two lifted half-paths across a Pell cut edge yields `PellGateOrbitSpec`. -/
private theorem pell_gate_orbit_of_lifted {g xCut p q er el lo hi : ℕ} {gSide : Bool}
    (hg_cut : stepSide mirrorA mirrorD gSide xCut = g)
    (hp : mirrorA p = p) (hq : mirrorA q = q)
    (hR_path : altWalk mirrorA mirrorD (!gSide) er g = q)
    (hL_path : altWalk mirrorA mirrorD (!gSide) el xCut = p)
    (her_par : flipIfOddB (!gSide) er = false)
    (hel_par : flipIfOddB (!gSide) el = false)
    (hR_ge : ∀ j ≤ er, g ≤ altWalk mirrorA mirrorD (!gSide) j g)
    (hR_le : ∀ j ≤ er, altWalk mirrorA mirrorD (!gSide) j g ≤ hi)
    (hR_att : ∃ k ≤ er, altWalk mirrorA mirrorD (!gSide) k g = hi)
    (hR_inj : ∀ i j, i < j → j ≤ er →
      altWalk mirrorA mirrorD (!gSide) i g ≠ altWalk mirrorA mirrorD (!gSide) j g)
    (hL_lt : ∀ j ≤ el, altWalk mirrorA mirrorD (!gSide) j xCut < g)
    (hL_ge : ∀ j ≤ el, lo ≤ altWalk mirrorA mirrorD (!gSide) j xCut)
    (hL_att : ∃ k ≤ el, altWalk mirrorA mirrorD (!gSide) k xCut = lo)
    (hL_inj : ∀ i j, i < j → j ≤ el →
      altWalk mirrorA mirrorD (!gSide) i xCut ≠ altWalk mirrorA mirrorD (!gSide) j xCut) :
    PellGateOrbitSpec g (el + er + 2) lo hi p q := by
  set E := el + 1 + er
  have hE_odd : E % 2 = 1 := by
    cases gSide
    · simp only [Bool.not_false] at her_par hel_par
      have h1 : er % 2 = 1 := by
        by_contra hne; have : er % 2 = 0 := by omega
        rw [flipIfOddB_even true this] at her_par; cases her_par
      have h2 : el % 2 = 1 := by
        by_contra hne; have : el % 2 = 0 := by omega
        rw [flipIfOddB_even true this] at hel_par; cases hel_par
      omega
    · simp only [Bool.not_true] at her_par hel_par
      have h1 : er % 2 = 0 := by
        by_contra hne; have : er % 2 = 1 := by omega
        rw [flipIfOddB_odd false this] at her_par; cases her_par
      have h2 : el % 2 = 0 := by
        by_contra hne; have : el % 2 = 1 := by omega
        rw [flipIfOddB_odd false this] at hel_par; cases hel_par
      omega
  have hrev_L : ∀ j ≤ el,
      altWalk mirrorA mirrorD true j p = altWalk mirrorA mirrorD (!gSide) (el - j) xCut := by
    intro j hj
    have hs : flipIfOddB (!gSide) (el + 1) = true := by rw [flipIfOddB_succ, hel_par]; rfl
    rw [← hs, ← hL_path]
    exact altWalk_rev_sub mirrorA_involutive mirrorD_involutive (!gSide) el j hj xCut
  have hW_el : altWalk mirrorA mirrorD true el p = xCut := by
    rw [hrev_L el (le_refl _), Nat.sub_self]; rfl
  have hside_el : flipIfOddB true el = gSide := by
    cases gSide
    · simp only [Bool.not_false] at hel_par
      have : el % 2 = 1 := by
        by_contra hne; have : el % 2 = 0 := by omega
        rw [flipIfOddB_even true this] at hel_par; cases hel_par
      rw [flipIfOddB_odd true this]; rfl
    · simp only [Bool.not_true] at hel_par
      have : el % 2 = 0 := by
        by_contra hne; have : el % 2 = 1 := by omega
        rw [flipIfOddB_odd false this] at hel_par; cases hel_par
      rw [flipIfOddB_even true this]
  have hW_el1 : altWalk mirrorA mirrorD true (el + 1) p = g := by
    rw [altWalk_succ_right, hside_el, hW_el, hg_cut]
  have hside_el1 : flipIfOddB true (el + 1) = !gSide := by
    rw [flipIfOddB_succ, hside_el]
  have hW_R : ∀ j ≤ er,
      altWalk mirrorA mirrorD true (el + 1 + j) p = altWalk mirrorA mirrorD (!gSide) j g := by
    intro j _
    rw [altWalk_add, hside_el1, hW_el1]
  have hW_eq : ∀ j ≤ E,
      altWalk mirrorA mirrorD true j p =
        if j ≤ el then altWalk mirrorA mirrorD (!gSide) (el - j) xCut
        else altWalk mirrorA mirrorD (!gSide) (j - (el + 1)) g := by
    intro j hj
    split_ifs with hle
    · exact hrev_L j hle
    · conv_lhs => rw [show j = el + 1 + (j - (el + 1)) by omega]
      exact hW_R _ (by omega)
  have hpath_E : altWalk mirrorA mirrorD true E p = q := by
    rw [hW_R er (le_refl _), hR_path]
  have hinj_E : ∀ i j, i < j → j ≤ E →
      altWalk mirrorA mirrorD true i p ≠ altWalk mirrorA mirrorD true j p := by
    intro i j hij hj heq
    rw [hW_eq i (by omega), hW_eq j hj] at heq
    split_ifs at heq with hi_l hj_l
    · exact hL_inj (el - j) (el - i) (by omega) (by omega) heq.symm
    · have h1 := hL_lt (el - i) (by omega)
      have h2 := hR_ge (j - (el + 1)) (by omega)
      omega
    · omega
    · exact hR_inj (i - (el + 1)) (j - (el + 1)) (by omega) (by omega) heq
  obtain ⟨hper_p, hmin_p, hmem_W, hW_mem⟩ :=
    glued_path_cycle hp hq hpath_E hE_odd hinj_E
  obtain ⟨zg, hzg⟩ := hW_mem (el + 1) (by omega)
  dsimp only at hzg
  rw [hW_el1] at hzg
  have hL_eq : E + 1 = el + er + 2 := by omega
  rw [hL_eq] at hper_p hmin_p
  have hper_g : f^[el + er + 2] g = g := by
    rw [← fEquiv_zpow_natCast, ← hzg, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
        Equiv.Perm.mul_apply, fEquiv_zpow_natCast, hper_p]
  have hmin_g : ∀ j, 0 < j → j < el + er + 2 → f^[j] g ≠ g := by
    intro j hj1 hj2 heq
    apply hmin_p j hj1 hj2
    apply (fEquiv ^ zg).injective
    rw [← fEquiv_zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
        Equiv.Perm.mul_apply, hzg, fEquiv_zpow_natCast, heq]
  have hlo_le_g : lo ≤ g := le_of_lt (lt_of_le_of_lt (hL_ge 0 (Nat.zero_le _)) (hL_lt 0 (Nat.zero_le _)))
  have hg_le_hi : g ≤ hi := le_trans (hR_ge 0 (Nat.zero_le _)) (hR_le 0 (Nat.zero_le _))
  have horb_lo : ∀ z : ℤ, lo ≤ (fEquiv ^ z) g := by
    intro z
    obtain ⟨j, hj, hjeq⟩ := hmem_W (z + zg)
    dsimp only at hjeq
    rw [zpow_add, Equiv.Perm.mul_apply, hzg] at hjeq
    rw [hjeq, hW_eq j hj]
    split_ifs with hle
    · exact hL_ge _ (by omega)
    · exact le_trans hlo_le_g (hR_ge _ (by omega))
  have horb_hi : ∀ z : ℤ, (fEquiv ^ z) g ≤ hi := by
    intro z
    obtain ⟨j, hj, hjeq⟩ := hmem_W (z + zg)
    dsimp only at hjeq
    rw [zpow_add, Equiv.Perm.mul_apply, hzg] at hjeq
    rw [hjeq, hW_eq j hj]
    split_ifs with hle
    · exact le_trans (le_of_lt (hL_lt _ (by omega))) hg_le_hi
    · exact hR_le _ (by omega)
  have horb_att_lo : ∃ z : ℤ, (fEquiv ^ z) g = lo := by
    obtain ⟨kl, hkl, hkl_eq⟩ := hL_att
    obtain ⟨z, hz⟩ := hW_mem (el - kl) (by omega)
    dsimp only at hz
    rw [hrev_L (el - kl) (by omega), show el - (el - kl) = kl by omega, hkl_eq] at hz
    refine ⟨z - zg, ?_⟩
    rw [← hzg, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hz]
  have horb_att_hi : ∃ z : ℤ, (fEquiv ^ z) g = hi := by
    obtain ⟨kr, hkr, hkr_eq⟩ := hR_att
    obtain ⟨z, hz⟩ := hW_mem (el + 1 + kr) (by omega)
    dsimp only at hz
    rw [hW_R kr hkr, hkr_eq] at hz
    refine ⟨z - zg, ?_⟩
    rw [← hzg, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hz]
  have hp_lt_g : p < g := hL_path ▸ hL_lt el (le_refl _)
  have hg_le_q : g ≤ q := hR_path ▸ hR_ge er (le_refl _)
  have hgp : ∃ z : ℤ, (fEquiv ^ z) g = p := by
    refine ⟨-zg, ?_⟩
    rw [← hzg, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
  have hgq : ∃ z : ℤ, (fEquiv ^ z) g = q := by
    obtain ⟨z, hz⟩ := hW_mem E (le_refl _)
    dsimp only at hz
    rw [hpath_E] at hz
    refine ⟨z - zg, ?_⟩
    rw [← hzg, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hz]
  exact ⟨hper_g, hmin_g, ⟨el + er + 2, by omega, hper_g⟩,
         horb_lo, horb_att_lo, horb_hi, horb_att_hi,
         (mirrorA_fixed_iff_pronic p).mp hp, (mirrorA_fixed_iff_pronic q).mp hq,
         hp_lt_g, hg_le_q, hgp, hgq⟩

/-! ### Lifting Cut Walks to True `altWalk mirrorA mirrorD` -/

private theorem lift_rightNeg {s m qOff er maxR : ℕ} (h : 2 * m ^ 2 = s ^ 2 + 1)
    (hR : GateFoundProp (rightNegTau0 (s ^ 2)) (rightNegTau1 (s ^ 2)) 0 true (qOff, false, er, maxR)) :
    ∀ j ≤ er,
      s ^ 2 + altWalk (rightNegTau0 (s ^ 2)) (rightNegTau1 (s ^ 2)) false j 0 =
        altWalk mirrorA mirrorD false j (s ^ 2) := by
  obtain ⟨_, _, _, _, _, hinj⟩ := hR
  intro j hj
  induction j with
  | zero => simp [altWalk]
  | succ j ih =>
    rw [altWalk_succ_right, altWalk_succ_right, ← ih (by omega)]
    set u := altWalk (rightNegTau0 (s ^ 2)) (rightNegTau1 (s ^ 2)) false j 0
    cases hside : flipIfOddB false j
    · show s ^ 2 + rightNegTau0 (s ^ 2) u = mirrorA (s ^ 2 + u)
      unfold rightNegTau0
      have hge : s ^ 2 ≤ mirrorA (s ^ 2 + u) := by
        by_contra hlt; push Not at hlt
        have := (mirrorA_lt_sq_iff (s ^ 2 + u) s).mp hlt; omega
      omega
    · show s ^ 2 + rightNegTau1 (s ^ 2) u = mirrorD (s ^ 2 + u)
      have hj_pos : 0 < j := by
        cases j with
        | zero => cases hside
        | succ _ => exact Nat.succ_pos _
      have hu_ne0 : u ≠ 0 := fun h0 => hinj 0 j hj_pos (by omega) h0.symm
      unfold rightNegTau1
      simp only [hu_ne0, ite_false]
      have hge : 2 * m ^ 2 ≤ mirrorD (s ^ 2 + u) := by
        by_contra hlt; push Not at hlt
        have := (mirrorD_lt_dbl_sq_iff (s ^ 2 + u) m).mp hlt; omega
      omega

private theorem lift_rightPos {s m qOff er maxR : ℕ} (h : s ^ 2 = 2 * m ^ 2 + 1)
    (hR : GateFoundProp (rightPosTau0 (2 * m ^ 2)) (rightPosTau1 (2 * m ^ 2)) 0 false (qOff, false, er, maxR)) :
    ∀ j ≤ er,
      2 * m ^ 2 + altWalk (rightPosTau0 (2 * m ^ 2)) (rightPosTau1 (2 * m ^ 2)) true j 0 =
        altWalk mirrorA mirrorD true j (2 * m ^ 2) := by
  obtain ⟨_, _, _, _, _, hinj⟩ := hR
  intro j hj
  induction j with
  | zero => simp [altWalk]
  | succ j ih =>
    rw [altWalk_succ_right, altWalk_succ_right, ← ih (by omega)]
    set u := altWalk (rightPosTau0 (2 * m ^ 2)) (rightPosTau1 (2 * m ^ 2)) true j 0
    cases hside : flipIfOddB true j
    · show 2 * m ^ 2 + rightPosTau0 (2 * m ^ 2) u = mirrorA (2 * m ^ 2 + u)
      have hj_pos : 0 < j := by
        cases j with
        | zero => cases hside
        | succ _ => exact Nat.succ_pos _
      have hu_ne0 : u ≠ 0 := fun h0 => hinj 0 j hj_pos (by omega) h0.symm
      unfold rightPosTau0
      simp only [hu_ne0, ite_false]
      have hge : s ^ 2 ≤ mirrorA (2 * m ^ 2 + u) := by
        by_contra hlt; push Not at hlt
        have := (mirrorA_lt_sq_iff (2 * m ^ 2 + u) s).mp hlt; omega
      omega
    · show 2 * m ^ 2 + rightPosTau1 (2 * m ^ 2) u = mirrorD (2 * m ^ 2 + u)
      unfold rightPosTau1
      have hge : 2 * m ^ 2 ≤ mirrorD (2 * m ^ 2 + u) := by
        by_contra hlt; push Not at hlt
        have := (mirrorD_lt_dbl_sq_iff (2 * m ^ 2 + u) m).mp hlt; omega
      omega

private theorem lift_leftNeg {s m pOff el maxL : ℕ} (hm : 1 ≤ m) (h : 2 * m ^ 2 = s ^ 2 + 1)
    (hmax : maxL < s ^ 2)
    (hL : GateFoundProp (leftNegTau0 (s ^ 2)) (leftNegTau1 (s ^ 2) (4 * m - 4)) (4 * m - 4) true
      (pOff, false, el, maxL)) :
    ∀ j ≤ el,
      s ^ 2 - 1 - altWalk (leftNegTau0 (s ^ 2)) (leftNegTau1 (s ^ 2) (4 * m - 4)) false j (4 * m - 4) =
        altWalk mirrorA mirrorD false j (2 * (m - 1) ^ 2) := by
  obtain ⟨_, _, _, hle, _, hinj⟩ := hL
  have h2m : 2 * (m - 1) ^ 2 + 4 * m = 2 * m ^ 2 + 2 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hx0 : s ^ 2 - 1 - (4 * m - 4) = 2 * (m - 1) ^ 2 := by omega
  intro j hj
  induction j with
  | zero => simpa [altWalk] using hx0
  | succ j ih =>
    rw [altWalk_succ_right, altWalk_succ_right, ← ih (by omega)]
    set u := altWalk (leftNegTau0 (s ^ 2)) (leftNegTau1 (s ^ 2) (4 * m - 4)) false j (4 * m - 4)
    have hu_lt : u < s ^ 2 := lt_of_le_of_lt (hle j (by omega)) hmax
    cases hside : flipIfOddB false j
    · show s ^ 2 - 1 - leftNegTau0 (s ^ 2) u = mirrorA (s ^ 2 - 1 - u)
      unfold leftNegTau0
      simp only [hu_lt, ite_true]
      have hA : mirrorA (s ^ 2 - 1 - u) < s ^ 2 := (mirrorA_lt_sq_iff _ s).mpr (by omega)
      omega
    · show s ^ 2 - 1 - leftNegTau1 (s ^ 2) (4 * m - 4) u = mirrorD (s ^ 2 - 1 - u)
      have hj_pos : 0 < j := by
        cases j with
        | zero => cases hside
        | succ _ => exact Nat.succ_pos _
      have hu_ne : u ≠ 4 * m - 4 := fun h0 => hinj 0 j hj_pos (by omega) h0.symm
      rw [leftNegTau1_eq_mirrorD hm h hu_lt hu_ne]
      have hD : mirrorD (s ^ 2 - 1 - u) < s ^ 2 := by
        have hlt_2m : s ^ 2 - 1 - u < 2 * m ^ 2 := by omega
        have hD2 : mirrorD (s ^ 2 - 1 - u) < 2 * m ^ 2 := (mirrorD_lt_dbl_sq_iff _ m).mpr hlt_2m
        have hne_g : mirrorD (s ^ 2 - 1 - u) ≠ s ^ 2 := by
          intro heq
          have h1 : mirrorD (s ^ 2) = 2 * (m - 1) ^ 2 := by
            have := (pell_gate_case_neg (by nlinarith : 1 ≤ s) hm h).2.1
            rw [← this, mirrorD_involutive]
          have h2 := congrArg mirrorD heq
          rw [mirrorD_involutive, h1] at h2
          omega
        omega
      omega

private theorem lift_leftPos {s m pOff el maxL : ℕ} (hs : 3 ≤ s) (h : s ^ 2 = 2 * m ^ 2 + 1)
    (hmax : maxL < 2 * m ^ 2)
    (hL : GateFoundProp (leftPosTau0 (2 * m ^ 2) (2 * s - 3)) (leftPosTau1 (2 * m ^ 2)) (2 * s - 3) false
      (pOff, false, el, maxL)) :
    ∀ j ≤ el,
      2 * m ^ 2 - 1 - altWalk (leftPosTau0 (2 * m ^ 2) (2 * s - 3)) (leftPosTau1 (2 * m ^ 2)) true j (2 * s - 3) =
        altWalk mirrorA mirrorD true j ((s - 1) ^ 2) := by
  obtain ⟨_, _, _, hle, _, hinj⟩ := hL
  have hsq : (s - 1) ^ 2 + 2 * s = s ^ 2 + 1 := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have h2s : 2 * (s - 1) * (s - 1 + 1) + 2 * s = 2 * s ^ 2 := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hxA : 2 * m ^ 2 - 1 - (2 * s - 3) = (s - 1) ^ 2 := by omega
  intro j hj
  induction j with
  | zero => simpa [altWalk] using hxA
  | succ j ih =>
    rw [altWalk_succ_right, altWalk_succ_right, ← ih (by omega)]
    set u := altWalk (leftPosTau0 (2 * m ^ 2) (2 * s - 3)) (leftPosTau1 (2 * m ^ 2)) true j (2 * s - 3)
    have hu_lt : u < 2 * m ^ 2 := lt_of_le_of_lt (hle j (by omega)) hmax
    cases hside : flipIfOddB true j
    · show 2 * m ^ 2 - 1 - leftPosTau0 (2 * m ^ 2) (2 * s - 3) u = mirrorA (2 * m ^ 2 - 1 - u)
      have hj_pos : 0 < j := by
        cases j with
        | zero => cases hside
        | succ _ => exact Nat.succ_pos _
      have hu_ne : u ≠ 2 * s - 3 := fun h0 => hinj 0 j hj_pos (by omega) h0.symm
      rw [leftPosTau0_eq_mirrorA hs h hu_lt hu_ne]
      have hA : mirrorA (2 * m ^ 2 - 1 - u) < 2 * m ^ 2 := by
        have hlt_s : 2 * m ^ 2 - 1 - u < s ^ 2 := by omega
        have hAs : mirrorA (2 * m ^ 2 - 1 - u) < s ^ 2 := (mirrorA_lt_sq_iff _ s).mpr hlt_s
        have hne_g : mirrorA (2 * m ^ 2 - 1 - u) ≠ 2 * m ^ 2 := by
          intro heq
          have h1 : mirrorA (2 * m ^ 2) = (s - 1) ^ 2 := by
            have hlo : (s - 1) ^ 2 ≤ 2 * m ^ 2 := by omega
            have hhi : 2 * m ^ 2 < (s - 1 + 1) ^ 2 := by rw [show s - 1 + 1 = s by omega]; omega
            rw [mirrorA_eq_of_mem_block hlo hhi]; omega
          have h2 := congrArg mirrorA heq
          rw [mirrorA_involutive, h1] at h2
          omega
        omega
      omega
    · show 2 * m ^ 2 - 1 - leftPosTau1 (2 * m ^ 2) u = mirrorD (2 * m ^ 2 - 1 - u)
      unfold leftPosTau1
      simp only [hu_lt, ite_true]
      have hD : mirrorD (2 * m ^ 2 - 1 - u) < 2 * m ^ 2 := (mirrorD_lt_dbl_sq_iff _ m).mpr (by omega)
      omega

/-- Master Case Neg (`2 * m^2 = s^2 + 1`, `g = s^2`) Gate Assembly Theorem. -/
theorem pell_gate_orbit_neg {s m qOff er maxR pOff el maxL g L lo hi p q : ℕ}
    (hs : 1 ≤ s) (hm : 1 ≤ m) (h : 2 * m ^ 2 = s ^ 2 + 1)
    (hR : GateFoundProp (rightNegTau0 (s ^ 2)) (rightNegTau1 (s ^ 2)) 0 true (qOff, false, er, maxR))
    (hL : GateFoundProp (leftNegTau0 (s ^ 2)) (leftNegTau1 (s ^ 2) (4 * m - 4)) (4 * m - 4) true
      (pOff, false, el, maxL))
    (her_even : er % 2 = 0) (hel_even : el % 2 = 0) (hmaxL : maxL < s ^ 2)
    (hg : s ^ 2 = g) (hLen : el + er + 2 = L)
    (hlo : s ^ 2 - 1 - maxL = lo) (hhi : s ^ 2 + maxR = hi)
    (hp_eq : s ^ 2 - 1 - pOff = p) (hq_eq : s ^ 2 + qOff = q) :
    PellGateOrbitSpec g L lo hi p q := by
  subst hg; subst hLen; subst hlo; subst hhi; subst hp_eq; subst hq_eq
  have hliftR := lift_rightNeg h hR
  have hliftL := lift_leftNeg hm h hmaxL hL
  obtain ⟨_, hRq_fix, hR_ep, hR_le, ⟨kr, hkr, hkr_eq, _⟩, hR_inj⟩ := hR
  obtain ⟨_, hLp_fix, hL_ep, hL_le, ⟨kl, hkl, hkl_eq, _⟩, hL_inj⟩ := hL
  simp only [Bool.not_true] at hR_ep hR_le hkr_eq hR_inj hL_ep hL_le hkl_eq hL_inj
  have hq_fix : mirrorA (s ^ 2 + qOff) = s ^ 2 + qOff := by
    have h1 : rightNegTau0 (s ^ 2) qOff = qOff := hRq_fix
    unfold rightNegTau0 at h1
    have hge : s ^ 2 ≤ mirrorA (s ^ 2 + qOff) := by
      by_contra hlt; push Not at hlt
      have := (mirrorA_lt_sq_iff (s ^ 2 + qOff) s).mp hlt; omega
    omega
  have hp_fix : mirrorA (s ^ 2 - 1 - pOff) = s ^ 2 - 1 - pOff := by
    have hp_lt : pOff < s ^ 2 := lt_of_le_of_lt (hL_ep ▸ hL_le el (le_refl _)) hmaxL
    have h1 : leftNegTau0 (s ^ 2) pOff = pOff := hLp_fix
    unfold leftNegTau0 at h1
    simp only [hp_lt, ite_true] at h1
    have hA : mirrorA (s ^ 2 - 1 - pOff) < s ^ 2 := (mirrorA_lt_sq_iff _ s).mpr (by omega)
    omega
  have hcut : stepSide mirrorA mirrorD true (2 * (m - 1) ^ 2) = s ^ 2 :=
    (pell_gate_case_neg hs hm h).2.1
  apply pell_gate_orbit_of_lifted (gSide := true) hcut hp_fix hq_fix
  · simp only [Bool.not_true]; rw [← hliftR er (le_refl _), hR_ep]
  · simp only [Bool.not_true]; rw [← hliftL el (le_refl _), hL_ep]
  · exact flipIfOddB_even false her_even
  · exact flipIfOddB_even false hel_even
  · intro j hj; simp only [Bool.not_true]; rw [← hliftR j hj]; omega
  · intro j hj; simp only [Bool.not_true]; rw [← hliftR j hj]; have := hR_le j hj; omega
  · exact ⟨kr, hkr, by simp only [Bool.not_true]; rw [← hliftR kr hkr, hkr_eq]⟩
  · intro i j hij hj heq
    simp only [Bool.not_true] at heq
    rw [← hliftR i (by omega), ← hliftR j hj] at heq
    exact hR_inj i j hij hj (by omega)
  · intro j hj; simp only [Bool.not_true]; rw [← hliftL j hj]; have := hL_le j hj; omega
  · intro j hj; simp only [Bool.not_true]; rw [← hliftL j hj]; have := hL_le j hj; omega
  · exact ⟨kl, hkl, by simp only [Bool.not_true]; rw [← hliftL kl hkl, hkl_eq]⟩
  · intro i j hij hj heq
    simp only [Bool.not_true] at heq
    rw [← hliftL i (by omega), ← hliftL j hj] at heq
    have h1 : altWalk (leftNegTau0 (s ^ 2)) (leftNegTau1 (s ^ 2) (4 * m - 4)) false i (4 * m - 4) < s ^ 2 :=
      lt_of_le_of_lt (hL_le i (by omega)) hmaxL
    have h2 : altWalk (leftNegTau0 (s ^ 2)) (leftNegTau1 (s ^ 2) (4 * m - 4)) false j (4 * m - 4) < s ^ 2 :=
      lt_of_le_of_lt (hL_le j hj) hmaxL
    exact hL_inj i j hij hj (by omega)

/-- Master Case Pos (`s^2 = 2 * m^2 + 1`, `g = 2 * m^2`) Gate Assembly Theorem. -/
theorem pell_gate_orbit_pos {s m qOff er maxR pOff el maxL g L lo hi p q : ℕ}
    (hs : 3 ≤ s) (_hm : 2 ≤ m) (h : s ^ 2 = 2 * m ^ 2 + 1)
    (hR : GateFoundProp (rightPosTau0 (2 * m ^ 2)) (rightPosTau1 (2 * m ^ 2)) 0 false (qOff, false, er, maxR))
    (hL : GateFoundProp (leftPosTau0 (2 * m ^ 2) (2 * s - 3)) (leftPosTau1 (2 * m ^ 2)) (2 * s - 3) false
      (pOff, false, el, maxL))
    (her_odd : er % 2 = 1) (hel_odd : el % 2 = 1) (hmaxL : maxL < 2 * m ^ 2)
    (hg : 2 * m ^ 2 = g) (hLen : el + er + 2 = L)
    (hlo : 2 * m ^ 2 - 1 - maxL = lo) (hhi : 2 * m ^ 2 + maxR = hi)
    (hp_eq : 2 * m ^ 2 - 1 - pOff = p) (hq_eq : 2 * m ^ 2 + qOff = q) :
    PellGateOrbitSpec g L lo hi p q := by
  subst hg; subst hLen; subst hlo; subst hhi; subst hp_eq; subst hq_eq
  have hliftR := lift_rightPos h hR
  have hliftL := lift_leftPos hs h hmaxL hL
  obtain ⟨_, hRq_fix, hR_ep, hR_le, ⟨kr, hkr, hkr_eq, _⟩, hR_inj⟩ := hR
  obtain ⟨_, hLp_fix, hL_ep, hL_le, ⟨kl, hkl, hkl_eq, _⟩, hL_inj⟩ := hL
  simp only [Bool.not_false] at hR_ep hR_le hkr_eq hR_inj hL_ep hL_le hkl_eq hL_inj
  have hsq : (s - 1) ^ 2 + 2 * s = s ^ 2 + 1 := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have h2s : 2 * (s - 1) * (s - 1 + 1) + 2 * s = 2 * s ^ 2 := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hq_ne0 : qOff ≠ 0 := fun h0 => hR_inj 0 er (by omega) (le_refl _) (by rw [hR_ep, h0]; rfl)
  have hq_fix : mirrorA (2 * m ^ 2 + qOff) = 2 * m ^ 2 + qOff := by
    have h1 : rightPosTau0 (2 * m ^ 2) qOff = qOff := hRq_fix
    unfold rightPosTau0 at h1
    simp only [hq_ne0, ite_false] at h1
    have hge : s ^ 2 ≤ mirrorA (2 * m ^ 2 + qOff) := by
      by_contra hlt; push Not at hlt
      have := (mirrorA_lt_sq_iff (2 * m ^ 2 + qOff) s).mp hlt; omega
    omega
  have hp_ne : pOff ≠ 2 * s - 3 := fun h0 => hL_inj 0 el (by omega) (le_refl _) (by rw [hL_ep, h0]; rfl)
  have hp_lt : pOff < 2 * m ^ 2 := lt_of_le_of_lt (hL_ep ▸ hL_le el (le_refl _)) hmaxL
  have hcut : stepSide mirrorA mirrorD false ((s - 1) ^ 2) = 2 * m ^ 2 := by
    show mirrorA ((s - 1) ^ 2) = 2 * m ^ 2
    have hlo : (s - 1) ^ 2 ≤ (s - 1) ^ 2 := le_refl _
    have hhi : (s - 1) ^ 2 < (s - 1 + 1) ^ 2 := by rw [show s - 1 + 1 = s by omega]; omega
    rw [mirrorA_eq_of_mem_block hlo hhi]; omega
  have hp_fix : mirrorA (2 * m ^ 2 - 1 - pOff) = 2 * m ^ 2 - 1 - pOff := by
    have h1 : leftPosTau0 (2 * m ^ 2) (2 * s - 3) pOff = pOff := hLp_fix
    rw [leftPosTau0_eq_mirrorA hs h hp_lt hp_ne] at h1
    have hA : mirrorA (2 * m ^ 2 - 1 - pOff) < 2 * m ^ 2 := by
      have hAs : mirrorA (2 * m ^ 2 - 1 - pOff) < s ^ 2 := (mirrorA_lt_sq_iff _ s).mpr (by omega)
      have hne_g : mirrorA (2 * m ^ 2 - 1 - pOff) ≠ 2 * m ^ 2 := by
        intro heq
        have hAg : mirrorA (2 * m ^ 2) = (s - 1) ^ 2 := by
          have : mirrorA ((s - 1) ^ 2) = 2 * m ^ 2 := hcut
          rw [← this, mirrorA_involutive]
        have h2 := congrArg mirrorA heq
        rw [mirrorA_involutive, hAg] at h2
        omega
      omega
    omega
  apply pell_gate_orbit_of_lifted (gSide := false) hcut hp_fix hq_fix
  · simp only [Bool.not_false]; rw [← hliftR er (le_refl _), hR_ep]
  · simp only [Bool.not_false]; rw [← hliftL el (le_refl _), hL_ep]
  · rw [Bool.not_false, flipIfOddB_odd true her_odd]; rfl
  · rw [Bool.not_false, flipIfOddB_odd true hel_odd]; rfl
  · intro j hj; simp only [Bool.not_false]; rw [← hliftR j hj]; omega
  · intro j hj; simp only [Bool.not_false]; rw [← hliftR j hj]; have := hR_le j hj; omega
  · exact ⟨kr, hkr, by simp only [Bool.not_false]; rw [← hliftR kr hkr, hkr_eq]⟩
  · intro i j hij hj heq
    simp only [Bool.not_false] at heq
    rw [← hliftR i (by omega), ← hliftR j hj] at heq
    exact hR_inj i j hij hj (by omega)
  · intro j hj; simp only [Bool.not_false]; rw [← hliftL j hj]; have := hL_le j hj; omega
  · intro j hj; simp only [Bool.not_false]; rw [← hliftL j hj]; have := hL_le j hj; omega
  · exact ⟨kl, hkl, by simp only [Bool.not_false]; rw [← hliftL kl hkl, hkl_eq]⟩
  · intro i j hij hj heq
    simp only [Bool.not_false] at heq
    rw [← hliftL i (by omega), ← hliftL j hj] at heq
    have h1 : altWalk (leftPosTau0 (2 * m ^ 2) (2 * s - 3)) (leftPosTau1 (2 * m ^ 2)) true i (2 * s - 3) < 2 * m ^ 2 :=
      lt_of_le_of_lt (hL_le i (by omega)) hmaxL
    have h2 : altWalk (leftPosTau0 (2 * m ^ 2) (2 * s - 3)) (leftPosTau1 (2 * m ^ 2)) true j (2 * s - 3) < 2 * m ^ 2 :=
      lt_of_le_of_lt (hL_le j hj) hmaxL
    exact hL_inj i j hij hj (by omega)

/-- **Right-Only Periodicity Theorem**: for Case Neg (`2 * m^2 = s^2 + 1`, `g = s^2`), finding a
pronic `q ≥ g` on the right half ALONE implies `IsPeriodic f g` (because the finite left side
`[0, g)` automatically contributes a second pronic `p < g` in the same `fEquiv`-orbit, ruling out
an infinite orbit by `infinite_orbit_has_unique_pronic`!). -/
theorem isPeriodic_of_rightNeg_half {s m qOff er maxR : ℕ}
    (hs : 1 ≤ s) (hm : 1 ≤ m) (h : 2 * m ^ 2 = s ^ 2 + 1)
    (hR : GateFoundProp (rightNegTau0 (s ^ 2)) (rightNegTau1 (s ^ 2)) 0 true (qOff, false, er, maxR))
    (her_even : er % 2 = 0) :
    IsPeriodic f (s ^ 2) := by
  have hliftR := lift_rightNeg h hR
  obtain ⟨_, hRq_fix, hR_ep, _, _, _⟩ := hR
  simp only [Bool.not_true] at hR_ep
  set g := s ^ 2
  set q := g + qOff
  have hq_fix : mirrorA q = q := by
    have h1 : mirrorA q - g = qOff := hRq_fix
    have hge : g ≤ mirrorA q := by
      by_contra hlt; push Not at hlt
      have := (mirrorA_lt_sq_iff q s).mp hlt; omega
    omega
  have hq_pronic : IsPronic q := (mirrorA_fixed_iff_pronic q).mp hq_fix
  have hq_orb : ∃ z : ℤ, (fEquiv ^ z) g = q := by
    have heq : altWalk mirrorA mirrorD false er g = q := by
      rw [← hliftR er (le_refl _), hR_ep]
    set r := er / 2
    have h2r : er = 2 * r := by omega
    rw [h2r, altWalk_even_false] at heq
    refine ⟨-(r : ℤ), ?_⟩
    have hcomp : compPerm mirrorA_involutive mirrorD_involutive = fEquiv := by ext x; rfl
    rw [← hcomp, zpow_neg, zpow_natCast, ← inv_pow, compPerm_inv_pow_apply, heq]
  -- Left half `[0, g)` must contain a pronic `p < g` in the `fEquiv`-orbit of `g`!
  obtain ⟨hx0_lt, hDx0, _, _, hfg_lt, hx_uniq, hy_uniq⟩ := pell_gate_case_neg hs hm h
  set x0 := 2 * (m - 1) ^ 2
  have hp_left : ∃ p < g, IsPronic p ∧ ∃ z : ℤ, (fEquiv ^ z) g = p := by
    -- Follow forward iterates of `f g` inside `[0, g)` until hitting `x0`
    by_contra hno_p
    -- First show `∃ k, (fEquiv ^ k) (f g) = x0` with all `0 ≤ j ≤ k` strictly `< g`
    have hstay_hit : ∃ k : ℕ, (fEquiv ^ k) (f g) = x0 ∧ ∀ j ≤ k, (fEquiv ^ j) (f g) < g := by
      by_contra hnever
      push Not at hnever
      have hall_lt : ∀ k : ℕ, (fEquiv ^ k) (f g) < g := by
        intro k
        induction k with
        | zero => simpa using hfg_lt
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, fEquiv_apply]
          by_contra hge; push Not at hge
          have hxk : (fEquiv ^ k) (f g) = x0 := (hx_uniq _ ih).mp hge
          -- Find minimal `k₀` with `(fEquiv ^ k₀) (f g) = x0`
          have hex : ∃ k', (fEquiv ^ k') (f g) = x0 := ⟨k, hxk⟩
          classical
          let k0 := Nat.find hex
          have hk0_eq : (fEquiv ^ k0) (f g) = x0 := Nat.find_spec hex
          have hk0_lt : ∀ j ≤ k0, (fEquiv ^ j) (f g) < g := by
            intro j hj
            induction j with
            | zero => simpa using hfg_lt
            | succ j ihj =>
              rw [pow_succ', Equiv.Perm.mul_apply, fEquiv_apply]
              by_contra hge'; push Not at hge'
              have hxj := (hx_uniq _ (ihj (by omega))).mp hge'
              exact Nat.find_min hex (by omega : j < k0) hxj
          obtain ⟨j, hj, hge'⟩ := hnever k0 hk0_eq
          exact absurd (hk0_lt j hj) (not_lt.mpr hge')
      obtain ⟨L, hL_pos, hL_fix⟩ := periodic_of_bdd_orbit (e := fEquiv) hall_lt
      cases L with
      | zero => omega
      | succ L' =>
        have h1 : (fEquiv ^ (L' + 1)) (f g) = f g := by rwa [fEquiv_pow_apply]
        rw [pow_succ', Equiv.Perm.mul_apply] at h1
        have h2 : (fEquiv ^ L') (f g) = g := fEquiv.injective h1
        have hlt := hall_lt L'
        omega
    obtain ⟨k, hk_eq, hk_lt⟩ := hstay_hit
    have hfg_eq : f g = mirrorA x0 := by
      change mirrorA (mirrorD (s ^ 2)) = mirrorA x0
      rw [← hDx0, mirrorD_involutive]
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- `k = 2*r`: `p := (fEquiv ^ r) (f g)` is a pronic `< g`!
      set p := (fEquiv ^ r) (f g)
      have hp_lt : p < g := hk_lt r (by omega)
      have hp_fix : mirrorA p = p := by
        have h1 : (fEquiv ^ (r : ℤ)) (mirrorA x0) = p := by rw [← hfg_eq, zpow_natCast]
        have h2 : (fEquiv ^ (-(r : ℤ))) x0 = p := by
          have h2r : (fEquiv ^ ((2 * r : ℕ) : ℤ)) (f g) = x0 := by
            rw [zpow_natCast, show 2 * r = k by omega, hk_eq]
          rw [← h2r, ← Equiv.Perm.mul_apply, ← zpow_add,
              show -(r : ℤ) + ((2 * r : ℕ) : ℤ) = (r : ℤ) by push_cast; ring, zpow_natCast]
        have hconj := mirrorA_zpow (r : ℤ) (mirrorA x0)
        rw [mirrorA_involutive, h1, h2] at hconj
        exact hconj
      apply hno_p
      refine ⟨p, hp_lt, (mirrorA_fixed_iff_pronic p).mp hp_fix, (r + 1 : ℕ), ?_⟩
      rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, fEquiv_apply]
    · -- `k = 2*r + 1`: midpoint `u := (fEquiv ^ r) (f g)` would be fixed by `mirrorD`, impossible!
      set u := (fEquiv ^ r) (f g)
      have h1 : (fEquiv ^ (r : ℤ)) (mirrorA x0) = u := by rw [← hfg_eq, zpow_natCast]
      have h2 : (fEquiv ^ (-(r : ℤ))) x0 = f u := by
        have h2r1 : (fEquiv ^ ((2 * r + 1 : ℕ) : ℤ)) (f g) = x0 := by
          rw [zpow_natCast, show 2 * r + 1 = k by omega, hk_eq]
        rw [← h2r1, ← Equiv.Perm.mul_apply, ← zpow_add,
            show -(r : ℤ) + ((2 * r + 1 : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast, pow_succ', Equiv.Perm.mul_apply, fEquiv_apply]
      have hconj := mirrorA_zpow (r : ℤ) (mirrorA x0)
      rw [mirrorA_involutive, h1, h2] at hconj
      have hDu : mirrorD u = u := by
        have := congrArg mirrorA hconj
        rw [mirrorA_involutive] at this
        change u = mirrorA (mirrorA (mirrorD u)) at this
        rw [mirrorA_involutive] at this
        exact this.symm
      exact mirrorD_no_fixed u hDu
  by_contra hnp
  obtain ⟨p, hp_lt, hp_pronic, zp, hzp⟩ := hp_left
  obtain ⟨zq, hzq⟩ := hq_orb
  obtain ⟨u, _, huniq⟩ := infinite_orbit_has_unique_pronic hnp
  have hp_eq : p = u := huniq p ⟨hp_pronic, zp, hzp⟩
  have hq_eq : q = u := huniq q ⟨hq_pronic, zq, hzq⟩
  omega

/-! ### Instantiations for All 15 Pell Gate Orbits `g_1..g_15` + Bonus `g_25` -/

theorem gate_orbit_1 :
    pellG 0 = 1 ∧ PellGateOrbitSpec 1 4 0 6 0 6 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 1) (m := 1) (by norm_num))
    .sqUp .dblUp 0 true gate1RInit gate1RChain0 (rightNeg_init_inv (s := 1) (m := 1) (by norm_num)) gate1R_ok0
  have hL0 : GateInv (leftNegTau0 (1 ^ 2)) (leftNegTau1 (1 ^ 2) (4 * 1 - 4)) .sqDown .dblDown 0 true gate1LInit :=
    leftNeg_init_inv_m1
  have hL := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 1) (m := 1) (by omega) (by norm_num))
    .sqDown .dblDown 0 true gate1LInit gate1LChain0 hL0 gate1L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate1RChain0, gate1RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate1LChain0, gate1LFinal] at hL
  exact pell_gate_orbit_neg (s := 1) (m := 1) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_2 :
    pellG 1 = 8 ∧ PellGateOrbitSpec 8 28 2 47 2 12 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound (rightPosTau0_involutive (s := 3) (m := 2) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate2RInit gate2RChain0 (rightPos_init_inv (s := 3) (m := 2) (by norm_num)) gate2R_ok0
  have hL := checkGateChain_sound (leftPosTau0_involutive (s := 3) (m := 2) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 3 false gate2LInit gate2LChain0 (leftPos_init_inv (s := 3) (m := 2) (by omega) (by omega) (by norm_num)) gate2L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate2RChain0, gate2RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate2LChain0, gate2LFinal] at hL
  exact pell_gate_orbit_pos (s := 3) (m := 2) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_3 :
    pellG 2 = 49 ∧ PellGateOrbitSpec 49 28 19 161 30 132 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 7) (m := 5) (by norm_num))
    .sqUp .dblUp 0 true gate3RInit gate3RChain0 (rightNeg_init_inv (s := 7) (m := 5) (by norm_num)) gate3R_ok0
  have hL := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 7) (m := 5) (by omega) (by norm_num))
    .sqDown .dblDown 16 true gate3LInit gate3LChain0 (leftNeg_init_inv (s := 7) (m := 5) (by omega) (by omega) (by norm_num)) gate3L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate3RChain0, gate3RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate3LChain0, gate3LFinal] at hL
  exact pell_gate_orbit_neg (s := 7) (m := 5) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_4 :
    pellG 3 = 288 ∧ PellGateOrbitSpec 288 128 204 390 210 342 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound (rightPosTau0_involutive (s := 17) (m := 12) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate4RInit gate4RChain0 (rightPos_init_inv (s := 17) (m := 12) (by norm_num)) gate4R_ok0
  have hL := checkGateChain_sound (leftPosTau0_involutive (s := 17) (m := 12) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 31 false gate4LInit gate4LChain0 (leftPos_init_inv (s := 17) (m := 12) (by omega) (by omega) (by norm_num)) gate4L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate4RChain0, gate4RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate4LChain0, gate4LFinal] at hL
  exact pell_gate_orbit_pos (s := 17) (m := 12) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_5 :
    pellG 4 = 1681 ∧ PellGateOrbitSpec 1681 92 1473 1905 1640 1722 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 41) (m := 29) (by norm_num))
    .sqUp .dblUp 0 true gate5RInit gate5RChain0 (rightNeg_init_inv (s := 41) (m := 29) (by norm_num)) gate5R_ok0
  have hL := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 41) (m := 29) (by omega) (by norm_num))
    .sqDown .dblDown 112 true gate5LInit gate5LChain0 (leftNeg_init_inv (s := 41) (m := 29) (by omega) (by omega) (by norm_num)) gate5L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate5RChain0, gate5RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate5LChain0, gate5LFinal] at hL
  exact pell_gate_orbit_neg (s := 41) (m := 29) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_6 :
    pellG 5 = 9800 ∧ PellGateOrbitSpec 9800 472 8507 10812 8556 10100 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound (rightPosTau0_involutive (s := 99) (m := 70) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate6RInit gate6RChain0 (rightPos_init_inv (s := 99) (m := 70) (by norm_num)) gate6R_ok0
  have hL := checkGateChain_sound (leftPosTau0_involutive (s := 99) (m := 70) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 195 false gate6LInit gate6LChain0 (leftPos_init_inv (s := 99) (m := 70) (by omega) (by omega) (by norm_num)) gate6L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate6RChain0, gate6RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate6LChain0, gate6LFinal] at hL
  exact pell_gate_orbit_pos (s := 99) (m := 70) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_7 :
    pellG 6 = 57121 ∧ PellGateOrbitSpec 57121 548 55809 59528 56406 57360 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 239) (m := 169) (by norm_num))
    .sqUp .dblUp 0 true gate7RInit gate7RChain0 (rightNeg_init_inv (s := 239) (m := 169) (by norm_num)) gate7R_ok0
  have hL := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 239) (m := 169) (by omega) (by norm_num))
    .sqDown .dblDown 672 true gate7LInit gate7LChain0 (leftNeg_init_inv (s := 239) (m := 169) (by omega) (by omega) (by norm_num)) gate7L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate7RChain0, gate7RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate7LChain0, gate7LFinal] at hL
  exact pell_gate_orbit_neg (s := 239) (m := 169) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_8 :
    pellG 7 = 332928 ∧ PellGateOrbitSpec 332928 1272 327200 347763 331200 335820 := by
  refine ⟨by decide, ?_⟩
  have h0R := rightPos_init_inv (s := 577) (m := 408) (by norm_num)
  have h1R := checkGateChain_sound (rightPosTau0_involutive (s := 577) (m := 408) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate8RInit gate8RChain0 h0R gate8R_ok0
  have hR := checkGateChain_sound (rightPosTau0_involutive (s := 577) (m := 408) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate8RMid1 gate8RChain1 h1R gate8R_ok1
  have hL := checkGateChain_sound (leftPosTau0_involutive (s := 577) (m := 408) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 1151 false gate8LInit gate8LChain0 (leftPos_init_inv (s := 577) (m := 408) (by omega) (by omega) (by norm_num)) gate8L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate8RChain1, gate8RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate8LChain0, gate8LFinal] at hL
  exact pell_gate_orbit_pos (s := 577) (m := 408) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_9 :
    pellG 8 = 1940449 ∧ PellGateOrbitSpec 1940449 8588 1905161 1948134 1908542 1947420 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 1393) (m := 985) (by norm_num))
    .sqUp .dblUp 0 true gate9RInit gate9RChain0 (rightNeg_init_inv (s := 1393) (m := 985) (by norm_num)) gate9R_ok0
  have h0L := leftNeg_init_inv (s := 1393) (m := 985) (by omega) (by omega) (by norm_num)
  have h1L := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 1393) (m := 985) (by omega) (by norm_num))
    .sqDown .dblDown 3936 true gate9LInit gate9LChain0 h0L gate9L_ok0
  have hL := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 1393) (m := 985) (by omega) (by norm_num))
    .sqDown .dblDown 3936 true gate9LMid1 gate9LChain1 h1L gate9L_ok1
  dsimp only [List.getLast?, Option.map, Option.getD, gate9RChain0, gate9RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate9LChain1, gate9LFinal] at hL
  exact pell_gate_orbit_neg (s := 1393) (m := 985) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_10 :
    pellG 9 = 11309768 ∧ PellGateOrbitSpec 11309768 6788 11262869 11356760 11286240 11333322 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound (rightPosTau0_involutive (s := 3363) (m := 2378) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate10RInit gate10RChain0 (rightPos_init_inv (s := 3363) (m := 2378) (by norm_num)) gate10R_ok0
  have hL := checkGateChain_sound (leftPosTau0_involutive (s := 3363) (m := 2378) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 6723 false gate10LInit gate10LChain0 (leftPos_init_inv (s := 3363) (m := 2378) (by omega) (by omega) (by norm_num)) gate10L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate10RChain0, gate10RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate10LChain0, gate10LFinal] at hL
  exact pell_gate_orbit_pos (s := 3363) (m := 2378) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_11 :
    pellG 10 = 65918161 ∧ PellGateOrbitSpec 65918161 99556 65762890 66238781 65877572 66235182 := by
  refine ⟨by decide, ?_⟩
  have h0R := rightNeg_init_inv (s := 8119) (m := 5741) (by norm_num)
  have h1R := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 8119) (m := 5741) (by norm_num))
    .sqUp .dblUp 0 true gate11RInit gate11RChain0 h0R gate11R_ok0
  have h2R := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 8119) (m := 5741) (by norm_num))
    .sqUp .dblUp 0 true gate11RMid1 gate11RChain1 h1R gate11R_ok1
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 8119) (m := 5741) (by norm_num))
    .sqUp .dblUp 0 true gate11RMid2 gate11RChain2 h2R gate11R_ok2
  have hL := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 8119) (m := 5741) (by omega) (by norm_num))
    .sqDown .dblDown 22960 true gate11LInit gate11LChain0 (leftNeg_init_inv (s := 8119) (m := 5741) (by omega) (by omega) (by norm_num)) gate11L_ok0
  dsimp only [List.getLast?, Option.map, Option.getD, gate11RChain2, gate11RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate11LChain0, gate11LFinal] at hL
  exact pell_gate_orbit_neg (s := 8119) (m := 5741) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_12 :
    pellG 11 = 384199200 ∧ PellGateOrbitSpec 384199200 11048 383824187 384472463 383905242 384258006 := by
  refine ⟨by decide, ?_⟩
  have hR := checkGateChain_sound (rightPosTau0_involutive (s := 19601) (m := 13860) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate12RInit gate12RChain0 (rightPos_init_inv (s := 19601) (m := 13860) (by norm_num)) gate12R_ok0
  have h0L := leftPos_init_inv (s := 19601) (m := 13860) (by omega) (by omega) (by norm_num)
  have h1L := checkGateChain_sound (leftPosTau0_involutive (s := 19601) (m := 13860) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 39199 false gate12LInit gate12LChain0 h0L gate12L_ok0
  have hL := checkGateChain_sound (leftPosTau0_involutive (s := 19601) (m := 13860) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 39199 false gate12LMid1 gate12LChain1 h1L gate12L_ok1
  dsimp only [List.getLast?, Option.map, Option.getD, gate12RChain0, gate12RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate12LChain1, gate12LFinal] at hL
  exact pell_gate_orbit_pos (s := 19601) (m := 13860) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_13 :
    pellG 12 = 2239277041 ∧ PellGateOrbitSpec 2239277041 862132 2237008528 2241544865 2238188790 2239986912 := by
  refine ⟨by decide, ?_⟩
  have h0R := rightNeg_init_inv (s := 47321) (m := 33461) (by norm_num)
  have h1R := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 47321) (m := 33461) (by norm_num))
    .sqUp .dblUp 0 true gate13RInit gate13RChain0 h0R gate13R_ok0
  have h2R := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 47321) (m := 33461) (by norm_num))
    .sqUp .dblUp 0 true gate13RMid1 gate13RChain1 h1R gate13R_ok1
  have h3R := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 47321) (m := 33461) (by norm_num))
    .sqUp .dblUp 0 true gate13RMid2 gate13RChain2 h2R gate13R_ok2
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 47321) (m := 33461) (by norm_num))
    .sqUp .dblUp 0 true gate13RMid3 gate13RChain3 h3R gate13R_ok3
  have h0L := leftNeg_init_inv (s := 47321) (m := 33461) (by omega) (by omega) (by norm_num)
  have h1L := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 47321) (m := 33461) (by omega) (by norm_num))
    .sqDown .dblDown 133840 true gate13LInit gate13LChain0 h0L gate13L_ok0
  have h2L := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 47321) (m := 33461) (by omega) (by norm_num))
    .sqDown .dblDown 133840 true gate13LMid1 gate13LChain1 h1L gate13L_ok1
  have h3L := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 47321) (m := 33461) (by omega) (by norm_num))
    .sqDown .dblDown 133840 true gate13LMid2 gate13LChain2 h2L gate13L_ok2
  have hL := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 47321) (m := 33461) (by omega) (by norm_num))
    .sqDown .dblDown 133840 true gate13LMid3 gate13LChain3 h3L gate13L_ok3
  dsimp only [List.getLast?, Option.map, Option.getD, gate13RChain3, gate13RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate13LChain3, gate13LFinal] at hL
  exact pell_gate_orbit_neg (s := 47321) (m := 33461) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_14 :
    pellG 13 = 13051463048 ∧ PellGateOrbitSpec 13051463048 169552 13049278148 13054368031 13050891840 13053633756 := by
  refine ⟨by decide, ?_⟩
  have h0R := rightPos_init_inv (s := 114243) (m := 80782) (by norm_num)
  have h1R := checkGateChain_sound (rightPosTau0_involutive (s := 114243) (m := 80782) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate14RInit gate14RChain0 h0R gate14R_ok0
  have hR := checkGateChain_sound (rightPosTau0_involutive (s := 114243) (m := 80782) (by norm_num)) rightPosTau1_involutive
    .sqUp .dblUp 0 false gate14RMid1 gate14RChain1 h1R gate14R_ok1
  have h0L := leftPos_init_inv (s := 114243) (m := 80782) (by omega) (by omega) (by norm_num)
  have h1L := checkGateChain_sound (leftPosTau0_involutive (s := 114243) (m := 80782) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 228483 false gate14LInit gate14LChain0 h0L gate14L_ok0
  have hL := checkGateChain_sound (leftPosTau0_involutive (s := 114243) (m := 80782) (by omega) (by norm_num)) leftPosTau1_involutive
    .sqDown .dblDown 228483 false gate14LMid1 gate14LChain1 h1L gate14L_ok1
  dsimp only [List.getLast?, Option.map, Option.getD, gate14RChain1, gate14RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate14LChain1, gate14LFinal] at hL
  exact pell_gate_orbit_pos (s := 114243) (m := 80782) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem gate_orbit_15 :
    pellG 14 = 76069501249 ∧ PellGateOrbitSpec 76069501249 399692 76064224545 76078849198 76065915800 76073086782 := by
  refine ⟨by decide, ?_⟩
  have h0R := rightNeg_init_inv (s := 275807) (m := 195025) (by norm_num)
  have h1R := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 275807) (m := 195025) (by norm_num))
    .sqUp .dblUp 0 true gate15RInit gate15RChain0 h0R gate15R_ok0
  have h2R := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 275807) (m := 195025) (by norm_num))
    .sqUp .dblUp 0 true gate15RMid1 gate15RChain1 h1R gate15R_ok1
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive (s := 275807) (m := 195025) (by norm_num))
    .sqUp .dblUp 0 true gate15RMid2 gate15RChain2 h2R gate15R_ok2
  have h0L := leftNeg_init_inv (s := 275807) (m := 195025) (by omega) (by omega) (by norm_num)
  have h1L := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 275807) (m := 195025) (by omega) (by norm_num))
    .sqDown .dblDown 780096 true gate15LInit gate15LChain0 h0L gate15L_ok0
  have hL := checkGateChain_sound leftNegTau0_involutive (leftNegTau1_involutive (s := 275807) (m := 195025) (by omega) (by norm_num))
    .sqDown .dblDown 780096 true gate15LMid1 gate15LChain1 h1L gate15L_ok1
  dsimp only [List.getLast?, Option.map, Option.getD, gate15RChain2, gate15RFinal] at hR
  dsimp only [List.getLast?, Option.map, Option.getD, gate15LChain1, gate15LFinal] at hL
  exact pell_gate_orbit_neg (s := 275807) (m := 195025) (by omega) (by omega) (by norm_num)
    (hR.2.2.2.2 _ rfl) (hL.2.2.2.2 _ rfl)
    (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Unconditional Level-15 Periodicity Theorem**: every `n < g_15 = 76,069,501,249` is periodic
under `f` (from `gate_orbit_15` + `all_below_periodic_iff_gate_periodic`). -/
theorem all_periodic_lt_g15 : ∀ n < 76069501249, IsPeriodic f n := by
  have h := (all_below_periodic_iff_gate_periodic
    (pellS_pos 14) (pellM_pos 14) (pell_eq_pm_one 14)).mpr
  have hg : min (pellS 14 ^ 2) (2 * pellM 14 ^ 2) = 76069501249 := gate_orbit_15.1
  rw [hg] at h
  exact h gate_orbit_15.2.2.2.1

/-- **Bonus Level-25 Periodicity Theorem**: `pellG 24 = 3,441,313,796,169,221,281` is periodic
under `f`, proved purely from the 1,531-step right-half Euclidean meander certificate `gate25R`
and the Right-Only Periodicity Theorem (`isPeriodic_of_rightNeg_half`). -/
theorem isPeriodic_pellG_24 :
    pellG 24 = 3441313796169221281 ∧ IsPeriodic f 3441313796169221281 := by
  refine ⟨by decide, ?_⟩
  have heq : 2 * (1311738121 : ℕ) ^ 2 = (1855077841 : ℕ) ^ 2 + 1 := by norm_num
  have h0 := rightNeg_init_inv heq
  have h1 := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive heq)
    .sqUp .dblUp 0 true gate25RInit gate25RChain0 h0 gate25R_ok0
  have h2 := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive heq)
    .sqUp .dblUp 0 true gate25RMid1 gate25RChain1 h1 gate25R_ok1
  have h3 := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive heq)
    .sqUp .dblUp 0 true gate25RMid2 gate25RChain2 h2 gate25R_ok2
  have h4 := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive heq)
    .sqUp .dblUp 0 true gate25RMid3 gate25RChain3 h3 gate25R_ok3
  have h5 := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive heq)
    .sqUp .dblUp 0 true gate25RMid4 gate25RChain4 h4 gate25R_ok4
  have h6 := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive heq)
    .sqUp .dblUp 0 true gate25RMid5 gate25RChain5 h5 gate25R_ok5
  have hR := checkGateChain_sound rightNegTau0_involutive (rightNegTau1_involutive heq)
    .sqUp .dblUp 0 true gate25RMid6 gate25RChain6 h6 gate25R_ok6
  dsimp only [List.getLast?, Option.map, Option.getD, gate25RChain6, gate25RFinal] at hR
  have hper := isPeriodic_of_rightNeg_half (by omega) (by omega) heq (hR.2.2.2.2 _ rfl) (by decide)
  simpa only [show (1855077841 : ℕ) ^ 2 = 3441313796169221281 by norm_num] using hper

/-- **Unconditional Level-25 Periodicity Theorem**: every `n < g_25 = 3,441,313,796,169,221,281`
is periodic under `f` (covering all 25 Pell levels in `gate_orbits.out`). -/
theorem all_periodic_lt_g25 : ∀ n < 3441313796169221281, IsPeriodic f n := by
  have h := (all_below_periodic_iff_gate_periodic
    (pellS_pos 24) (pellM_pos 24) (pell_eq_pm_one 24)).mpr
  have hg : min (pellS 24 ^ 2) (2 * pellM 24 ^ 2) = 3441313796169221281 := isPeriodic_pellG_24.1
  rw [hg] at h
  exact h isPeriodic_pellG_24.2

end TwoMirrors
