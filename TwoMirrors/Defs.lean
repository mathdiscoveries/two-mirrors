/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic

/-!
# Faithful Definitions & Involution Structure for `TwoMirrors` (`XO01`)

Formalizes the two block-reversal mirrors on `ℕ`:
- `mirrorA`: reverses each square block `[s^2, (s+1)^2 - 1]`, sending `n` to `2*s*(s+1) - n`
  where `s = Nat.sqrt n`.
- `mirrorD`: reverses each doubled-square block `[2*m^2, 2*(m+1)^2 - 1]`, sending `n` to
  `(2*m + 1)^2 - n` where `m = Nat.sqrt (n / 2)`.
- `f := mirrorA ∘ mirrorD`, lifted to `fEquiv : Equiv.Perm ℕ`.

Proves:
- `mirrorA_involutive`, `mirrorD_involutive`
- `mirrorA_fixed_iff_pronic`, `mirrorD_no_fixed`
- `no_exact_walls`: `∀ s m, 0 < m → s ^ 2 ≠ 2 * m ^ 2`
- `f_sub_mod_four`: `∀ n, ((f n : ℤ) - (n : ℤ)) % 4 = 3` (hence `f_no_fixed`)
- `cycle_length_dvd_four`: `∀ n L, f^[L] n = n → 4 ∣ L`
- `periodic_of_bdd_orbit`: any bounded orbit of a permutation on `ℕ` is periodic.
- Verified structural-recursion `isqrtAux` agreeing with `Nat.sqrt` for all `n < 4 ^ fuel`,
  enabling fast pure-kernel evaluation of `mirrorA`, `mirrorD`, and `f` without `native_decide`.
-/

@[expose] public section

namespace TwoMirrors

/-- Square mirror `A`: reverses each block `[s^2, (s+1)^2 - 1]` between consecutive squares,
sending `n` to `s^2 + ((s + 1)^2 - 1) - n = 2 * s * (s + 1) - n` where `s = Nat.sqrt n`. -/
def mirrorA (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  2 * s * (s + 1) - n

/-- Doubled-square mirror `D`: reverses each block `[2*m^2, 2*(m+1)^2 - 1]` between consecutive
doubled squares, sending `n` to `2*m^2 + (2*(m + 1)^2 - 1) - n = (2 * m + 1)^2 - n` where
`m = Nat.sqrt (n / 2)`. -/
def mirrorD (n : ℕ) : ℕ :=
  let m := Nat.sqrt (n / 2)
  (2 * m + 1) ^ 2 - n

/-- One forward step of the Two Mirrors permutation: apply `D`, then `A`. -/
def f (n : ℕ) : ℕ :=
  mirrorA (mirrorD n)

/-- One backward step of the Two Mirrors permutation: apply `A`, then `D`. -/
def fInv (n : ℕ) : ℕ :=
  mirrorD (mirrorA n)

/-- Periodicity predicate for an iterate of a map `g : ℕ → ℕ`. -/
def IsPeriodic (g : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ g^[L] n = n

/-- Open Conjecture 1 (universal periodicity): every `n : ℕ` is periodic under `f`. -/
def Conjecture1GlobalPeriodicity : Prop :=
  ∀ n : ℕ, IsPeriodic f n

/-- Pronic numbers: `n = s * (s + 1)` for some `s : ℕ`. -/
def IsPronic (n : ℕ) : Prop :=
  ∃ s : ℕ, n = s * (s + 1)

/-! ### Square-block lemmas for `mirrorA` -/

/-- Exact square-block characterization of `Nat.sqrt n`. -/
theorem sqrt_eq_iff_mem_sq_block {n s : ℕ} :
    Nat.sqrt n = s ↔ s ^ 2 ≤ n ∧ n < (s + 1) ^ 2 := by
  constructor
  · rintro rfl
    exact ⟨by simpa [sq] using Nat.sqrt_le n, by simpa [sq] using Nat.lt_succ_sqrt n⟩
  · rintro ⟨hlo, hhi⟩
    have h1 : s ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hlo)
    have h2 : Nat.sqrt n < s + 1 := Nat.sqrt_lt.mpr (by simpa [sq] using hhi)
    omega

/-- Explicit formula for `mirrorA n` given its square block `[s^2, (s+1)^2 - 1]`. -/
theorem mirrorA_eq_of_mem_block {n s : ℕ} (hlo : s ^ 2 ≤ n) (hhi : n < (s + 1) ^ 2) :
    mirrorA n = 2 * s * (s + 1) - n := by
  unfold mirrorA
  rw [sqrt_eq_iff_mem_sq_block.mpr ⟨hlo, hhi⟩]

/-- `mirrorA n` stays in the same square block as `n`. -/
theorem mirrorA_mem_block {n s : ℕ} (hlo : s ^ 2 ≤ n) (hhi : n < (s + 1) ^ 2) :
    s ^ 2 ≤ mirrorA n ∧ mirrorA n < (s + 1) ^ 2 := by
  rw [mirrorA_eq_of_mem_block hlo hhi]
  have h1 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  have h2 : 2 * s * (s + 1) = 2 * s ^ 2 + 2 * s := by ring
  omega

/-- `mirrorA` preserves `Nat.sqrt`. -/
theorem sqrt_mirrorA (n : ℕ) : Nat.sqrt (mirrorA n) = Nat.sqrt n := by
  set s := Nat.sqrt n
  have hs : s ^ 2 ≤ n ∧ n < (s + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
  exact sqrt_eq_iff_mem_sq_block.mpr (mirrorA_mem_block hs.1 hs.2)

/-- `mirrorA` is an involution: `mirrorA (mirrorA n) = n`. -/
theorem mirrorA_involutive : Function.Involutive mirrorA := by
  intro n
  set s := Nat.sqrt n
  have hs : s ^ 2 ≤ n ∧ n < (s + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
  have hA := mirrorA_mem_block hs.1 hs.2
  rw [mirrorA_eq_of_mem_block hA.1 hA.2, mirrorA_eq_of_mem_block hs.1 hs.2]
  have h1 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  have h2 : 2 * s * (s + 1) = 2 * s ^ 2 + 2 * s := by ring
  omega

/-- `mirrorA` keeps every interval `[0, s^2)` invariant. -/
theorem mirrorA_lt_sq_iff (n s : ℕ) : mirrorA n < s ^ 2 ↔ n < s ^ 2 := by
  have hdir : ∀ x : ℕ, x < s ^ 2 → mirrorA x < s ^ 2 := by
    intro x hx
    set r := Nat.sqrt x
    have hr : r ^ 2 ≤ x ∧ x < (r + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
    have hrs : r < s := by nlinarith
    have hA := mirrorA_mem_block hr.1 hr.2
    have hr1 : r + 1 ≤ s := hrs
    nlinarith
  exact ⟨fun h => by simpa [mirrorA_involutive n] using hdir (mirrorA n) h, hdir n⟩

/-- The fixed points of `mirrorA` are precisely the pronic numbers `s * (s + 1)`. -/
theorem mirrorA_fixed_iff_pronic (n : ℕ) : mirrorA n = n ↔ IsPronic n := by
  constructor
  · intro h
    set s := Nat.sqrt n
    have hs : s ^ 2 ≤ n ∧ n < (s + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
    have hA : mirrorA n = 2 * s * (s + 1) - n := mirrorA_eq_of_mem_block hs.1 hs.2
    have h1 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
    have h2 : 2 * s * (s + 1) = 2 * s ^ 2 + 2 * s := by ring
    refine ⟨s, ?_⟩
    have h3 : 2 * s * (s + 1) - n = n := hA.symm.trans h
    have h4 : s * (s + 1) = s ^ 2 + s := by ring
    omega
  · rintro ⟨s, rfl⟩
    have hlo : s ^ 2 ≤ s * (s + 1) := by nlinarith
    have hhi : s * (s + 1) < (s + 1) ^ 2 := by nlinarith
    rw [mirrorA_eq_of_mem_block hlo hhi]
    have h : 2 * s * (s + 1) = s * (s + 1) + s * (s + 1) := by ring
    omega

/-! ### Doubled-square-block lemmas for `mirrorD` -/

/-- Exact doubled-square-block characterization of `Nat.sqrt (n / 2)`. -/
theorem sqrt_div_two_eq_iff_mem_dbl_block {n m : ℕ} :
    Nat.sqrt (n / 2) = m ↔ 2 * m ^ 2 ≤ n ∧ n < 2 * (m + 1) ^ 2 := by
  rw [sqrt_eq_iff_mem_sq_block]
  omega

/-- Explicit formula for `mirrorD n` given its doubled-square block `[2*m^2, 2*(m+1)^2 - 1]`. -/
theorem mirrorD_eq_of_mem_block {n m : ℕ} (hlo : 2 * m ^ 2 ≤ n) (hhi : n < 2 * (m + 1) ^ 2) :
    mirrorD n = (2 * m + 1) ^ 2 - n := by
  unfold mirrorD
  rw [sqrt_div_two_eq_iff_mem_dbl_block.mpr ⟨hlo, hhi⟩]

/-- `mirrorD n` stays in the same doubled-square block as `n`. -/
theorem mirrorD_mem_block {n m : ℕ} (hlo : 2 * m ^ 2 ≤ n) (hhi : n < 2 * (m + 1) ^ 2) :
    2 * m ^ 2 ≤ mirrorD n ∧ mirrorD n < 2 * (m + 1) ^ 2 := by
  rw [mirrorD_eq_of_mem_block hlo hhi]
  have h1 : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + 4 * m + 2 := by ring
  have h2 : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
  omega

/-- `mirrorD` preserves `Nat.sqrt (· / 2)`. -/
theorem sqrt_div_two_mirrorD (n : ℕ) : Nat.sqrt (mirrorD n / 2) = Nat.sqrt (n / 2) := by
  set m := Nat.sqrt (n / 2)
  have hm : 2 * m ^ 2 ≤ n ∧ n < 2 * (m + 1) ^ 2 := sqrt_div_two_eq_iff_mem_dbl_block.mp rfl
  exact sqrt_div_two_eq_iff_mem_dbl_block.mpr (mirrorD_mem_block hm.1 hm.2)

/-- `mirrorD` is an involution: `mirrorD (mirrorD n) = n`. -/
theorem mirrorD_involutive : Function.Involutive mirrorD := by
  intro n
  set m := Nat.sqrt (n / 2)
  have hm : 2 * m ^ 2 ≤ n ∧ n < 2 * (m + 1) ^ 2 := sqrt_div_two_eq_iff_mem_dbl_block.mp rfl
  have hD := mirrorD_mem_block hm.1 hm.2
  rw [mirrorD_eq_of_mem_block hD.1 hD.2, mirrorD_eq_of_mem_block hm.1 hm.2]
  have h1 : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + 4 * m + 2 := by ring
  have h2 : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
  omega

/-- `mirrorD` keeps every interval `[0, 2*m^2)` invariant. -/
theorem mirrorD_lt_dbl_sq_iff (n m : ℕ) : mirrorD n < 2 * m ^ 2 ↔ n < 2 * m ^ 2 := by
  have hdir : ∀ x : ℕ, x < 2 * m ^ 2 → mirrorD x < 2 * m ^ 2 := by
    intro x hx
    set r := Nat.sqrt (x / 2)
    have hr : 2 * r ^ 2 ≤ x ∧ x < 2 * (r + 1) ^ 2 := sqrt_div_two_eq_iff_mem_dbl_block.mp rfl
    have hrm : r < m := by nlinarith
    have hD := mirrorD_mem_block hr.1 hr.2
    have hr1 : r + 1 ≤ m := hrm
    nlinarith
  exact ⟨fun h => by simpa [mirrorD_involutive n] using hdir (mirrorD n) h, hdir n⟩

/-- `mirrorD` has no fixed points (every doubled-square block has even length). -/
theorem mirrorD_no_fixed (n : ℕ) : mirrorD n ≠ n := by
  intro h
  set m := Nat.sqrt (n / 2)
  have hm : 2 * m ^ 2 ≤ n ∧ n < 2 * (m + 1) ^ 2 := sqrt_div_two_eq_iff_mem_dbl_block.mp rfl
  have hD : mirrorD n = (2 * m + 1) ^ 2 - n := mirrorD_eq_of_mem_block hm.1 hm.2
  have h1 : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + 4 * m + 2 := by ring
  have h2 : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
  omega

/-- No exact walls between `mirrorA` and `mirrorD`: `s^2 ≠ 2*m^2` for all `m > 0`
(irrationality of `√2` by elementary infinite descent). -/
theorem no_exact_walls : ∀ s m : ℕ, 0 < m → s ^ 2 ≠ 2 * m ^ 2 := by
  intro s m hm hEq
  induction m using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    have hs_even : 2 ∣ s := by
      by_contra hodd
      have hmod : s % 2 = 1 := by omega
      have : s ^ 2 % 2 = 1 := by
        rw [sq, Nat.mul_mod, hmod]
      omega
    obtain ⟨s', rfl⟩ := hs_even
    have hm_sq : m ^ 2 = 2 * s' ^ 2 := by nlinarith
    have hm_even : 2 ∣ m := by
      by_contra hodd
      have hmod : m % 2 = 1 := by omega
      have : m ^ 2 % 2 = 1 := by
        rw [sq, Nat.mul_mod, hmod]
      omega
    obtain ⟨m', rfl⟩ := hm_even
    have hm'_pos : 0 < m' := by omega
    have hm'_lt : m' < 2 * m' := by omega
    have hs'_eq : s' ^ 2 = 2 * m' ^ 2 := by nlinarith
    exact ih m' hm'_lt s' hm'_pos hs'_eq

/-! ### Permutation structure and modulo-4 step invariant -/

theorem fEquiv_left_inv : Function.LeftInverse fInv f := by
  intro n
  change mirrorD (mirrorA (mirrorA (mirrorD n))) = n
  rw [mirrorA_involutive (mirrorD n), mirrorD_involutive n]

theorem fEquiv_right_inv : Function.RightInverse fInv f := by
  intro n
  change mirrorA (mirrorD (mirrorD (mirrorA n))) = n
  rw [mirrorD_involutive (mirrorA n), mirrorA_involutive n]

/-- `fEquiv : Equiv.Perm ℕ` packaging `f = mirrorA ∘ mirrorD` with inverse `fInv = mirrorD ∘ mirrorA`. -/
def fEquiv : Equiv.Perm ℕ where
  toFun := f
  invFun := fInv
  left_inv := fEquiv_left_inv
  right_inv := fEquiv_right_inv

@[simp]
theorem fEquiv_apply (n : ℕ) : fEquiv n = f n := rfl

@[simp]
theorem fEquiv_symm_apply (n : ℕ) : fEquiv.symm n = fInv n := rfl

@[simp]
theorem fEquiv_inv_apply (n : ℕ) : (fEquiv⁻¹) n = fInv n := rfl

/-- Natural-number power of `fEquiv` coincides with `f^[k]`. -/
theorem fEquiv_pow_apply (k n : ℕ) : (fEquiv ^ k) n = f^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, fEquiv_apply, ih, Function.iterate_succ_apply']

/-- Integer power of `fEquiv` on non-negative integers coincides with `f^[k]`. -/
theorem fEquiv_zpow_natCast (k n : ℕ) : (fEquiv ^ (k : ℤ)) n = f^[k] n := by
  rw [zpow_natCast, fEquiv_pow_apply]

/-- Dihedral conjugation: `mirrorA` reverses `f` (`mirrorA (f n) = fInv (mirrorA n)`). -/
theorem mirrorA_conj_f (n : ℕ) : mirrorA (f n) = fInv (mirrorA n) := by
  change mirrorA (mirrorA (mirrorD n)) = mirrorD (mirrorA (mirrorA n))
  rw [mirrorA_involutive (mirrorD n), mirrorA_involutive n]

/-- Dihedral conjugation on `fInv`: `mirrorA (fInv n) = f (mirrorA n)`. -/
theorem mirrorA_conj_fInv (n : ℕ) : mirrorA (fInv n) = f (mirrorA n) := rfl

/-- Dihedral conjugation for arbitrary integer iterates:
`mirrorA ((fEquiv ^ z) n) = (fEquiv ^ (-z)) (mirrorA n)`. -/
theorem mirrorA_zpow (z : ℤ) (n : ℕ) :
    mirrorA ((fEquiv ^ z) n) = (fEquiv ^ (-z)) (mirrorA n) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : (fEquiv ^ ((k : ℤ) + 1)) n = f ((fEquiv ^ (k : ℤ)) n) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, fEquiv_apply]
    have h2 : (fEquiv ^ (-((k : ℤ) + 1))) (mirrorA n) =
        fInv ((fEquiv ^ (-(k : ℤ))) (mirrorA n)) := by
      have : -((k : ℤ) + 1) = -1 + -(k : ℤ) := by ring
      rw [this, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, fEquiv_inv_apply]
    rw [h1, mirrorA_conj_f, ih, h2]
  | pred k ih =>
    have h1 : (fEquiv ^ (-(k : ℤ) - 1)) n = fInv ((fEquiv ^ (-(k : ℤ))) n) := by
      have : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
      rw [this, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, fEquiv_inv_apply]
    have h2 : (fEquiv ^ (-(-(k : ℤ) - 1))) (mirrorA n) =
        f ((fEquiv ^ (k : ℤ)) (mirrorA n)) := by
      have : -(-(k : ℤ) - 1) = 1 + (k : ℤ) := by ring
      rw [this, zpow_add, zpow_one, Equiv.Perm.mul_apply, fEquiv_apply]
    rw [h1, mirrorA_conj_fInv, ih, neg_neg, h2]

/-- Every step `f n - n` is congruent to `3 (mod 4)` (Lemma 3 of Phase 4). -/
theorem f_sub_mod_four (n : ℕ) : ((f n : ℤ) - (n : ℤ)) % 4 = 3 := by
  set m := Nat.sqrt (n / 2)
  have hm : 2 * m ^ 2 ≤ n ∧ n < 2 * (m + 1) ^ 2 := sqrt_div_two_eq_iff_mem_dbl_block.mp rfl
  have hD : mirrorD n = (2 * m + 1) ^ 2 - n := mirrorD_eq_of_mem_block hm.1 hm.2
  have hn_le : n ≤ (2 * m + 1) ^ 2 := by
    have : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + 4 * m + 2 := by ring
    have : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
    omega
  set y := mirrorD n
  set s := Nat.sqrt y
  have hs : s ^ 2 ≤ y ∧ y < (s + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
  have hA : mirrorA y = 2 * s * (s + 1) - y := mirrorA_eq_of_mem_block hs.1 hs.2
  have hy_le : y ≤ 2 * s * (s + 1) := by
    have : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
    have : 2 * s * (s + 1) = 2 * s ^ 2 + 2 * s := by ring
    omega
  have hfn : (f n : ℤ) = (2 * s * (s + 1) : ℤ) - (y : ℤ) := by
    change (mirrorA y : ℤ) = _
    rw [hA, Nat.cast_sub hy_le]
    push_cast
    rfl
  have hyz : (y : ℤ) = ((2 * m + 1) ^ 2 : ℤ) - (n : ℤ) := by
    rw [hD, Nat.cast_sub hn_le]
    push_cast
    rfl
  have hdiff : (f n : ℤ) - (n : ℤ) =
      2 * (s : ℤ) * ((s : ℤ) + 1) - 4 * ((m : ℤ) ^ 2 + (m : ℤ)) - 1 := by
    linarith [hfn, hyz, show ((2 * m + 1) ^ 2 : ℤ) = 4 * ((m : ℤ) ^ 2 + (m : ℤ)) + 1 by ring]
  have heven : ∃ k : ℤ, (s : ℤ) * ((s : ℤ) + 1) = 2 * k := by
    rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨(r : ℤ) * (2 * (r : ℤ) + 1), ?_⟩
      have : (s : ℤ) = 2 * (r : ℤ) := by omega
      rw [this]; ring
    · refine ⟨(2 * (r : ℤ) + 1) * ((r : ℤ) + 1), ?_⟩
      have : (s : ℤ) = 2 * (r : ℤ) + 1 := by omega
      rw [this]; ring
  obtain ⟨k, hk⟩ := heven
  have h4 : (f n : ℤ) - (n : ℤ) = 4 * (k - ((m : ℤ) ^ 2 + (m : ℤ))) - 1 := by
    linarith [hdiff, hk]
  omega

/-- `f` has no fixed points. -/
theorem f_no_fixed (n : ℕ) : f n ≠ n := by
  intro h
  have hmod := f_sub_mod_four n
  rw [h] at hmod
  omega

/-- After `L` steps, `f^[L] n - n ≡ 3 * L (mod 4)`. -/
theorem f_iterate_sub_mod_four (n L : ℕ) :
    ((f^[L] n : ℤ) - (n : ℤ)) % 4 = (3 * (L : ℤ)) % 4 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    have hstep := f_sub_mod_four (f^[L] n)
    have hsplit : (f (f^[L] n) : ℤ) - (n : ℤ) =
        ((f (f^[L] n) : ℤ) - (f^[L] n : ℤ)) + ((f^[L] n : ℤ) - (n : ℤ)) := by ring
    rw [hsplit]
    push_cast
    omega

/-- Every cycle of `f` has length divisible by 4 (Lemma 3 of Phase 4). -/
theorem cycle_length_dvd_four (n L : ℕ) (h : f^[L] n = n) : 4 ∣ L := by
  have hmod := f_iterate_sub_mod_four n L
  rw [h] at hmod
  omega

/-! ### General permutation periodicity helper -/

/-- Any permutation of `ℕ` whose forward orbit from `n` stays below a bound `B` is periodic at `n`. -/
theorem periodic_of_bdd_orbit {e : Equiv.Perm ℕ} {n B : ℕ}
    (hbdd : ∀ k : ℕ, (e ^ k) n < B) : IsPeriodic e n := by
  have hmaps : Set.MapsTo (fun k : ℕ => (e ^ k) n)
      (Finset.range (B + 1) : Set ℕ) (Finset.range B : Set ℕ) := by
    intro k _
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hbdd k))
  have hcard : (Finset.range B).card < (Finset.range (B + 1)).card := by simp
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hstep : ∀ a b : ℕ, a < b → (e ^ a) n = (e ^ b) n → IsPeriodic e n := by
    intro a b hab heq'
    refine ⟨b - a, by omega, ?_⟩
    have hpow : ∀ m x, (e ^ m) x = e^[m] x := by
      intro m x
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
    rw [← hpow]
    have hba : a + (b - a) = b := by omega
    have h1 : (e ^ a) ((e ^ (b - a)) n) = (e ^ a) n := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, hba, heq']
    exact (e ^ a).injective h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep i j hlt heq
  · exact hstep j i hgt heq.symm

/-! ### Verified structural-recursion integer square root for kernel evaluation -/

/-- Structural-recursion binary integer square root, exact for all `n < 4 ^ fuel`. -/
def isqrtAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else
      let r := isqrtAux fuel (n / 4)
      let c := 2 * r + 1
      if c * c ≤ n then c else 2 * r

/-- Soundness of `isqrtAux`: whenever `n < 4 ^ fuel`, `isqrtAux fuel n = Nat.sqrt n`. -/
theorem isqrtAux_eq_sqrt (fuel : ℕ) : ∀ n : ℕ, n < 4 ^ fuel → isqrtAux fuel n = Nat.sqrt n := by
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro n hn
    unfold isqrtAux
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ite_false]
      have hdiv : n / 4 < 4 ^ fuel := by
        have : 4 ^ (fuel + 1) = 4 * 4 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hr : isqrtAux fuel (n / 4) = Nat.sqrt (n / 4) := ih (n / 4) hdiv
      rw [hr]
      set r := Nat.sqrt (n / 4)
      have hrb : r ^ 2 ≤ n / 4 ∧ n / 4 < (r + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
      have hdm : 4 * (n / 4) ≤ n ∧ n < 4 * (n / 4) + 4 := by omega
      have hlo : (2 * r) ^ 2 ≤ n := by nlinarith
      have hhi : n < (2 * r + 2) ^ 2 := by nlinarith
      split_ifs with hc
      · symm
        exact sqrt_eq_iff_mem_sq_block.mpr ⟨by nlinarith, by nlinarith⟩
      · symm
        exact sqrt_eq_iff_mem_sq_block.mpr ⟨hlo, by nlinarith⟩

/-- Fast computable `mirrorA` using 12-bit binary `isqrtAux` (exact for all `n < 4^12`). -/
def mirrorAFast (n : ℕ) : ℕ :=
  let s := isqrtAux 12 n
  2 * s * (s + 1) - n

/-- Fast computable `mirrorD` using 12-bit binary `isqrtAux` (exact for all `n < 4^12`). -/
def mirrorDFast (n : ℕ) : ℕ :=
  let m := isqrtAux 12 (n / 2)
  (2 * m + 1) ^ 2 - n

/-- Fast computable `f` (exact for all `n < 4^12` with `mirrorD n < 4^12`). -/
def fFast (n : ℕ) : ℕ :=
  mirrorAFast (mirrorDFast n)

theorem mirrorAFast_eq {n : ℕ} (hn : n < 4 ^ 12) : mirrorAFast n = mirrorA n := by
  unfold mirrorAFast mirrorA
  rw [isqrtAux_eq_sqrt 12 n hn]

theorem mirrorDFast_eq {n : ℕ} (hn : n < 4 ^ 12) : mirrorDFast n = mirrorD n := by
  unfold mirrorDFast mirrorD
  rw [isqrtAux_eq_sqrt 12 (n / 2) (by omega)]

theorem fFast_eq {n : ℕ} (hn : n < 4 ^ 12) (hDn : mirrorDFast n < 4 ^ 12) :
    fFast n = f n := by
  unfold fFast f
  rw [mirrorDFast_eq hn] at hDn ⊢
  exact mirrorAFast_eq hDn

/-- Decidable bounded orbit verifier: walks `steps` iterations of `fFast` from `cur`,
verifying at every step that `cur < 4^12` and `mirrorDFast cur < 4^12`, and checking
equality with `target` at the end. -/
def checkOrbitFast : ℕ → ℕ → ℕ → Bool
  | 0, cur, target => cur == target
  | steps + 1, cur, target =>
    if cur < 4 ^ 12 && mirrorDFast cur < 4 ^ 12 then
      checkOrbitFast steps (fFast cur) target
    else
      false

/-- Soundness of `checkOrbitFast`: if `checkOrbitFast steps cur target = true`, then
`f^[steps] cur = target`. -/
theorem checkOrbitFast_sound : ∀ steps cur target : ℕ,
    checkOrbitFast steps cur target = true → f^[steps] cur = target := by
  intro steps
  induction steps with
  | zero =>
    intro cur target h
    simpa [checkOrbitFast] using h
  | succ steps ih =>
    intro cur target h
    unfold checkOrbitFast at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rw [Function.iterate_succ_apply, ← fFast_eq hcond.1 hcond.2]
      exact ih (fFast cur) target h
    · simp at h

/-- Concrete sample evaluations matching `twomirrors.py` and `examples.out`. -/
theorem mirrorA_examples :
    mirrorA 0 = 0 ∧ mirrorA 1 = 3 ∧ mirrorA 2 = 2 ∧
    mirrorA 3 = 1 ∧ mirrorA 4 = 8 ∧ mirrorA 6 = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [← mirrorAFast_eq (by decide)]
    decide

theorem mirrorD_examples :
    mirrorD 0 = 1 ∧ mirrorD 1 = 0 ∧ mirrorD 2 = 7 ∧
    mirrorD 5 = 4 ∧ mirrorD 32 = 49 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [← mirrorDFast_eq (by decide)]
    decide

end TwoMirrors
