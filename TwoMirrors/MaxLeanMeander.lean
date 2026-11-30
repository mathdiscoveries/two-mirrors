/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors.Neighbours
public import TwoMirrors.MaxLeanMeanderEngine

import Mathlib.Tactic

/-!
# Pure-Kernel Soundness of Euclidean Meander Reduction (`MaxLeanMeander`)

Proves full mathematical soundness of the `Init`-only Euclidean meander reduction engine in
`MaxLeanMeanderEngine` for ANY pair of involutions `τ₀, τ₁ : ℕ → ℕ`:
- Alternating walk algebra (`stepSide`, `altWalk`, reversal, fixed-point bounce, even steps = `(τ₀ ∘ τ₁)^[j]`).
- `BlockValid` / `FrontValid` / `StreamValid` invariants.
- `foldBlocks_valid`: exact Euclidean quotient-remainder block fold soundness (`b = q * c + r`).
- `equal_step_path` and `equal_step_loop`: exact minimal period, unique cycle maxima, and lower bounds.
- `gateStep_preserves` & `checkGateChain_sound`: exact gate-partner path soundness.
- `censusStep_preserves`, `checkCensusChain_sound`, and `component_lt_done_of_separated`:
  exact completeness and uniqueness of all `f`-cycles meeting `[0, N]`.
-/

@[expose] public section

namespace TwoMirrors

/-! ### Structural `beq` soundness for engine types -/

private theorem nat_lt_of_blt {x y : ℕ} (h : Nat.blt x y = true) : x < y := by
  simpa [Nat.blt_eq] using h

private theorem nat_le_of_ble {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := by
  simpa [Nat.ble_eq] using h

private theorem nat_gt_of_ble_false {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  have : ¬ x ≤ y := fun hle => by
    have : Nat.ble x y = true := Nat.ble_eq.mpr hle
    rw [this] at h; cases h
  omega

private theorem nat_not_lt_of_blt_false {x y : ℕ} (h : Nat.blt x y = false) : ¬ x < y := by
  intro hlt
  have : Nat.blt x y = true := Nat.blt_eq.mpr hlt
  rw [this] at h; cases h

private theorem bool_eq_of_beq {a b : Bool} (h : Bool.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem mNatMin_eq (a b : ℕ) : mNatMin a b = min a b := by
  unfold mNatMin
  cases h : Nat.ble a b
  · have := nat_gt_of_ble_false h; simp only [Bool.false_eq_true, ite_false]; omega
  · have := nat_le_of_ble h; simp only [ite_true]; omega

theorem mBlockBeq_eq {a b : MBlock} (h : mBlockBeq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  unfold mBlockBeq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6]

theorem mBlockListBeq_eq : ∀ {l₁ l₂ : List MBlock}, mBlockListBeq l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold mBlockListBeq at h
    simp only [Bool.and_eq_true] at h
    rw [mBlockBeq_eq h.1, mBlockListBeq_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem optGateBeq_eq {a b : Option (ℕ × Bool × ℕ × ℕ)} (h : optGateBeq a b = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => cases h
  | some p =>
    rcases p with ⟨a1, a2, a3, a4⟩
    cases b with
    | none => cases h
    | some q =>
      rcases q with ⟨b1, b2, b3, b4⟩
      unfold optGateBeq at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, bool_eq_of_beq h2, Nat.eq_of_beq_eq_true h3,
          Nat.eq_of_beq_eq_true h4]

theorem gateStateBeq_eq {a b : GateState} (h : gateStateBeq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  unfold gateStateBeq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, mBlockListBeq_eq h6,
      mBlockListBeq_eq h7, optGateBeq_eq h8]

theorem overPathBeq_eq {a b : OverPath} (h : overPathBeq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩
  rcases b with ⟨b1, b2, b3, b4⟩
  unfold overPathBeq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4]

theorem overPathListBeq_eq : ∀ {l₁ l₂ : List OverPath}, overPathListBeq l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold overPathListBeq at h
    simp only [Bool.and_eq_true] at h
    rw [overPathBeq_eq h.1, overPathListBeq_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem censusStateBeq_eq {a b : CensusState} (h : censusStateBeq a b = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  unfold censusStateBeq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, mBlockListBeq_eq h6,
      mBlockListBeq_eq h7, Nat.eq_of_beq_eq_true h8, Nat.eq_of_beq_eq_true h9,
      bool_eq_of_beq h10, bool_eq_of_beq h11, overPathListBeq_eq h12]

/-! ### Alternating walks on two involutions `τ₀, τ₁ : ℕ → ℕ` -/

/-- Apply `τ₀` when `side = false`, `τ₁` when `side = true`. -/
def stepSide (τ₀ τ₁ : ℕ → ℕ) (side : Bool) (v : ℕ) : ℕ :=
  if side then τ₁ v else τ₀ v

/-- Alternating walk of `k` steps starting with `side`: `τ_side`, then `τ_{!side}`, etc. -/
def altWalk (τ₀ τ₁ : ℕ → ℕ) (side : Bool) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v => altWalk τ₀ τ₁ (!side) k (stepSide τ₀ τ₁ side v)

theorem compPerm_left_inv {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) :
    Function.LeftInverse (τ₁ ∘ τ₀) (τ₀ ∘ τ₁) := by
  intro n
  change τ₁ (τ₀ (τ₀ (τ₁ n))) = n
  rw [h₀, h₁]

theorem compPerm_right_inv {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) :
    Function.RightInverse (τ₁ ∘ τ₀) (τ₀ ∘ τ₁) := by
  intro n
  change τ₀ (τ₁ (τ₁ (τ₀ n))) = n
  rw [h₁, h₀]

/-- Permutation packaging `τ₀ ∘ τ₁` for any two involutions `τ₀, τ₁ : ℕ → ℕ`. -/
def compPerm {τ₀ τ₁ : ℕ → ℕ} (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) :
    Equiv.Perm ℕ where
  toFun := τ₀ ∘ τ₁
  invFun := τ₁ ∘ τ₀
  left_inv := compPerm_left_inv h₀ h₁
  right_inv := compPerm_right_inv h₀ h₁

theorem flipIfOddB_zero (side : Bool) : flipIfOddB side 0 = side := rfl

theorem flipIfOddB_succ (side : Bool) (k : ℕ) :
    flipIfOddB side (k + 1) = !(flipIfOddB side k) := by
  unfold flipIfOddB
  by_cases h : k % 2 = 1
  · have h1 : (k + 1) % 2 = 0 := by omega
    have hb1 : Nat.beq ((k + 1) % 2) 1 = false := by rw [h1]; rfl
    have hb0 : Nat.beq (k % 2) 1 = true := by rw [h]; rfl
    simp [hb1, hb0]
  · have h1 : (k + 1) % 2 = 1 := by omega
    have hb1 : Nat.beq ((k + 1) % 2) 1 = true := by rw [h1]; rfl
    have hb0 : Nat.beq (k % 2) 1 = false := by
      have : k % 2 = 0 := by omega
      rw [this]; rfl
    simp [hb1, hb0]

theorem flipIfOddB_not (side : Bool) (k : ℕ) :
    flipIfOddB (!side) k = !(flipIfOddB side k) := by
  unfold flipIfOddB
  cases Nat.beq (k % 2) 1 <;> simp

theorem flipIfOddB_add (side : Bool) (a b : ℕ) :
    flipIfOddB (flipIfOddB side a) b = flipIfOddB side (a + b) := by
  induction a with
  | zero => simp [flipIfOddB_zero]
  | succ a ih =>
    rw [flipIfOddB_succ, flipIfOddB_not, ih, Nat.succ_add, flipIfOddB_succ]

theorem flipIfOddB_even (side : Bool) {k : ℕ} (hk : k % 2 = 0) :
    flipIfOddB side k = side := by
  unfold flipIfOddB
  have : Nat.beq (k % 2) 1 = false := by rw [hk]; rfl
  simp [this]

theorem flipIfOddB_odd (side : Bool) {k : ℕ} (hk : k % 2 = 1) :
    flipIfOddB side k = !side := by
  unfold flipIfOddB
  have : Nat.beq (k % 2) 1 = true := by rw [hk]; rfl
  simp [this]

theorem stepSide_involutive {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) (side : Bool) (v : ℕ) :
    stepSide τ₀ τ₁ side (stepSide τ₀ τ₁ side v) = v := by
  cases side <;> simp [stepSide, h₀ v, h₁ v]

theorem altWalk_add (τ₀ τ₁ : ℕ → ℕ) (side : Bool) (a b v : ℕ) :
    altWalk τ₀ τ₁ side (a + b) v = altWalk τ₀ τ₁ (flipIfOddB side a) b (altWalk τ₀ τ₁ side a v) := by
  induction a generalizing side v with
  | zero => simp [altWalk, flipIfOddB_zero]
  | succ a ih =>
    rw [Nat.succ_add, altWalk, altWalk, ih (!side) (stepSide τ₀ τ₁ side v),
        flipIfOddB_not, flipIfOddB_succ]

theorem altWalk_succ_right (τ₀ τ₁ : ℕ → ℕ) (side : Bool) (k v : ℕ) :
    altWalk τ₀ τ₁ side (k + 1) v = stepSide τ₀ τ₁ (flipIfOddB side k) (altWalk τ₀ τ₁ side k v) := by
  rw [altWalk_add]
  rfl

/-- Walking backwards `j` steps from `altWalk side k v` retraces to `altWalk side (k - j) v`. -/
theorem altWalk_rev_sub {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (side : Bool) (k : ℕ) :
    ∀ j ≤ k, ∀ v,
      altWalk τ₀ τ₁ (flipIfOddB side (k + 1)) j (altWalk τ₀ τ₁ side k v) =
      altWalk τ₀ τ₁ side (k - j) v := by
  intro j
  induction j generalizing k with
  | zero =>
    intro _ v; simp [altWalk]
  | succ j ih =>
    intro hjk v
    have hk : k = (k - 1) + 1 := by omega
    conv_lhs =>
      rw [altWalk]
    have hside : flipIfOddB side (k + 1) = flipIfOddB side (k - 1) := by
      conv_lhs => rw [hk]
      rw [flipIfOddB_succ, flipIfOddB_succ, Bool.not_not]
    have hwalk : altWalk τ₀ τ₁ side k v =
        stepSide τ₀ τ₁ (flipIfOddB side (k - 1)) (altWalk τ₀ τ₁ side (k - 1) v) := by
      conv_lhs => rw [hk, altWalk_succ_right]
    have hstep : stepSide τ₀ τ₁ (flipIfOddB side (k + 1)) (altWalk τ₀ τ₁ side k v) =
        altWalk τ₀ τ₁ side (k - 1) v := by
      rw [hwalk, hside, stepSide_involutive h₀ h₁]
    rw [hstep]
    have hnot : (!flipIfOddB side (k + 1)) = flipIfOddB side ((k - 1) + 1) := by
      rw [hside, flipIfOddB_succ]
    rw [hnot, ih (k - 1) (by omega) v]
    congr 1; omega

/-- Fixed-point bounce: if `ep = altWalk side t c` is fixed by the next involution, then
continuing `1 + j` more steps retraces backwards to `altWalk side (t - j) c`. -/
theorem altWalk_bounce {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    {side : Bool} {t c ep : ℕ}
    (ht : altWalk τ₀ τ₁ side t c = ep)
    (hfix : stepSide τ₀ τ₁ (flipIfOddB side t) ep = ep) :
    ∀ j ≤ t, altWalk τ₀ τ₁ side (t + 1 + j) c = altWalk τ₀ τ₁ side (t - j) c := by
  intro j hj
  rw [show t + 1 + j = t + (j + 1) by omega, altWalk_add, ht, altWalk, hfix, ← ht, ← flipIfOddB_succ]
  exact altWalk_rev_sub h₀ h₁ side t j hj c

/-- Even-length alternating walk starting with `true` (`τ₁`) equals `(τ₀ ∘ τ₁)^[j]`. -/
theorem altWalk_even_true (τ₀ τ₁ : ℕ → ℕ) (j v : ℕ) :
    altWalk τ₀ τ₁ true (2 * j) v = (τ₀ ∘ τ₁)^[j] v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, altWalk_succ_right, altWalk_succ_right]
    have h1 : flipIfOddB true (2 * j) = true := flipIfOddB_even true (by omega)
    have h2 : flipIfOddB true (2 * j + 1) = false := by
      rw [flipIfOddB_odd true (by omega)]; rfl
    rw [h1, h2, ih v]
    simp [stepSide, Function.iterate_succ_apply']

/-- Even-length alternating walk starting with `false` (`τ₀`) equals `(τ₁ ∘ τ₀)^[j]`. -/
theorem altWalk_even_false (τ₀ τ₁ : ℕ → ℕ) (j v : ℕ) :
    altWalk τ₀ τ₁ false (2 * j) v = (τ₁ ∘ τ₀)^[j] v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, altWalk_succ_right, altWalk_succ_right]
    have h1 : flipIfOddB false (2 * j) = false := flipIfOddB_even false (by omega)
    have h2 : flipIfOddB false (2 * j + 1) = true := by
      rw [flipIfOddB_odd false (by omega)]; rfl
    rw [h1, h2, ih v]
    simp [stepSide, Function.iterate_succ_apply']

theorem compPerm_pow_apply {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) (k v : ℕ) :
    (compPerm h₀ h₁ ^ k) v = (τ₀ ∘ τ₁)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
    rfl

theorem compPerm_inv_pow_apply {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) (k v : ℕ) :
    ((compPerm h₀ h₁)⁻¹ ^ k) v = (τ₁ ∘ τ₀)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
    rfl

/-- Dihedral conjugation: `τ₀` conjugates `compPerm` to its inverse. -/
theorem tau0_conj_compPerm_zpow {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) (z : ℤ) (v : ℕ) :
    τ₀ ((compPerm h₀ h₁ ^ z) v) = (compPerm h₀ h₁ ^ (-z)) (τ₀ v) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : (compPerm h₀ h₁ ^ ((k : ℤ) + 1)) v = τ₀ (τ₁ ((compPerm h₀ h₁ ^ (k : ℤ)) v)) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
    have h2 : (compPerm h₀ h₁ ^ (-((k : ℤ) + 1))) (τ₀ v) =
        τ₁ (τ₀ ((compPerm h₀ h₁ ^ (-(k : ℤ))) (τ₀ v))) := by
      have : -((k : ℤ) + 1) = -1 + -(k : ℤ) := by ring
      rw [this, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
    rw [h1, h₀, h2, ← ih, h₀]
  | pred k ih =>
    have h1 : (compPerm h₀ h₁ ^ (-(k : ℤ) - 1)) v = τ₁ (τ₀ ((compPerm h₀ h₁ ^ (-(k : ℤ))) v)) := by
      have : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
      rw [this, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl
    have h2 : (compPerm h₀ h₁ ^ (-(-(k : ℤ) - 1))) (τ₀ v) =
        τ₀ (τ₁ ((compPerm h₀ h₁ ^ (k : ℤ)) (τ₀ v))) := by
      have : -(-(k : ℤ) - 1) = 1 + (k : ℤ) := by ring
      rw [this, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
    have ih' : τ₀ ((compPerm h₀ h₁ ^ (-(k : ℤ))) v) = (compPerm h₀ h₁ ^ (k : ℤ)) (τ₀ v) := by
      simpa using ih
    rw [h1, h2, ← ih']

/-- `stepSide` of any point lies in the same `⟨τ₀, τ₁⟩`-component; any `altWalk` step either stays in
the same `compPerm` `ℤ`-orbit (even distance) or lands in the `τ₀`-conjugate `compPerm` `ℤ`-orbit. -/
theorem altWalk_zpow_or_tau0 {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (side : Bool) (k v : ℕ) :
    (∃ z : ℤ, (compPerm h₀ h₁ ^ z) v = altWalk τ₀ τ₁ side k v) ∨
    (∃ z : ℤ, (compPerm h₀ h₁ ^ z) (τ₀ v) = altWalk τ₀ τ₁ side k v) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · left
    rw [show j + j = 2 * j by omega]
    cases side
    · refine ⟨-(j : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast, ← inv_pow, compPerm_inv_pow_apply, altWalk_even_false]
    · refine ⟨(j : ℤ), ?_⟩
      rw [zpow_natCast, compPerm_pow_apply, altWalk_even_true]
  · right
    rw [altWalk_succ_right]
    cases side
    · have hf : flipIfOddB false (2 * j) = false := flipIfOddB_even false (by omega)
      rw [hf, altWalk_even_false]
      refine ⟨(j : ℤ), ?_⟩
      change (compPerm h₀ h₁ ^ (j : ℤ)) (τ₀ v) = τ₀ ((τ₁ ∘ τ₀)^[j] v)
      rw [← compPerm_inv_pow_apply h₀ h₁, inv_pow, ← zpow_natCast, ← zpow_neg,
          tau0_conj_compPerm_zpow h₀ h₁, neg_neg]
    · have hf : flipIfOddB true (2 * j) = true := flipIfOddB_even true (by omega)
      rw [hf, altWalk_even_true]
      refine ⟨-((j : ℤ) + 1), ?_⟩
      change (compPerm h₀ h₁ ^ (-((j : ℤ) + 1))) (τ₀ v) = τ₁ ((τ₀ ∘ τ₁)^[j] v)
      rw [← compPerm_pow_apply h₀ h₁, ← zpow_natCast]
      have h1 : -((j : ℤ) + 1) = -1 + -(j : ℤ) := by ring
      rw [h1, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ← tau0_conj_compPerm_zpow]
      change τ₁ (τ₀ (τ₀ ((compPerm h₀ h₁ ^ (j : ℤ)) v))) = _
      rw [h₀]

/-! ### `BlockValid`, `FrontValid`, and `StreamValid` -/

/-- Semantic validity of an active rainbow block `b` on side `side` covering `[pos, pos + b.size)`. -/
def BlockValid (τ₀ τ₁ : ℕ → ℕ) (done : ℕ) (side : Bool) (pos : ℕ) (b : MBlock) : Prop :=
  1 ≤ b.size ∧
  b.ell % 2 = 1 ∧
  (∀ i < b.size, 2 * i + 1 ≠ b.size →
    altWalk τ₀ τ₁ side b.ell (pos + i) = pos + b.size - 1 - i ∧
    (∀ j, 0 < j → j < b.ell → altWalk τ₀ τ₁ side j (pos + i) < done) ∧
    (∀ j ≤ b.ell, b.arcLo ≤ altWalk τ₀ τ₁ side j (pos + i))) ∧
  (b.size % 2 = 1 →
    let c := pos + b.size / 2
    altWalk τ₀ τ₁ side b.tail c = b.ep ∧
    stepSide τ₀ τ₁ (flipIfOddB side b.tail) b.ep = b.ep ∧
    (∀ j, 0 < j → j ≤ b.tail → altWalk τ₀ τ₁ side j c < done) ∧
    (∀ j ≤ b.tail, b.tailLo ≤ altWalk τ₀ τ₁ side j c))

theorem blockValid_mono {τ₀ τ₁ : ℕ → ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {side : Bool} {pos : ℕ} {b : MBlock} (hb : BlockValid τ₀ τ₁ d₁ side pos b) :
    BlockValid τ₀ τ₁ d₂ side pos b := by
  rcases hb with ⟨hsz, hell, harc, hctr⟩
  refine ⟨hsz, hell, ?_, ?_⟩
  · intro i hi hnc
    obtain ⟨h1, h2, h3⟩ := harc i hi hnc
    exact ⟨h1, fun j hj1 hj2 => lt_of_lt_of_le (h2 j hj1 hj2) hd, h3⟩
  · intro hodd
    obtain ⟨h1, h2, h3, h4⟩ := hctr hodd
    exact ⟨h1, h2, fun j hj1 hj2 => lt_of_lt_of_le (h3 j hj1 hj2) hd, h4⟩

/-- Contiguous list of valid active blocks covering `[pos, endPos)`. -/
def FrontValid (τ₀ τ₁ : ℕ → ℕ) (done : ℕ) (side : Bool) : ℕ → List MBlock → ℕ → Prop
  | pos, [], endPos => pos = endPos
  | pos, b :: bs, endPos =>
    BlockValid τ₀ τ₁ done side pos b ∧
    FrontValid τ₀ τ₁ done side (pos + b.size) bs endPos

theorem frontValid_mono {τ₀ τ₁ : ℕ → ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {side : Bool} : ∀ {pos : ℕ} {bs : List MBlock} {endPos : ℕ},
    FrontValid τ₀ τ₁ d₁ side pos bs endPos → FrontValid τ₀ τ₁ d₂ side pos bs endPos
  | _, [], _, h => h
  | _, _ :: _, _, ⟨hb, hbs⟩ => ⟨blockValid_mono hd hb, frontValid_mono hd hbs⟩

theorem frontValid_append {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {side : Bool} :
    ∀ {pos mid endPos : ℕ} {xs ys : List MBlock},
    FrontValid τ₀ τ₁ done side pos xs mid →
    FrontValid τ₀ τ₁ done side mid ys endPos →
    FrontValid τ₀ τ₁ done side pos (xs ++ ys) endPos
  | _, _, _, [], _, h1, h2 => by simpa [FrontValid] using h1.symm ▸ h2
  | _, _, _, _ :: _, _, ⟨hb, hxs⟩, hys => ⟨hb, frontValid_append hxs hys⟩

/-- Advance a block stream `n` times from `(idx, pos)`. -/
def streamAdvance (k : StreamKind) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, idx, pos => (idx, pos)
  | n + 1, idx, pos =>
    let (sz, idx') := streamNext k idx
    streamAdvance k n idx' (pos + sz)

/-- An exact single-step block reversal of `stepSide τ₀ τ₁ side` on `[pos, pos + sz)`. -/
def ExactBlock (τ₀ τ₁ : ℕ → ℕ) (side : Bool) (pos sz : ℕ) : Prop :=
  1 ≤ sz ∧ ∀ i < sz, stepSide τ₀ τ₁ side (pos + i) = pos + sz - 1 - i

/-- Every block yielded by `(k, idx, pos)` is an exact block reversal of `stepSide τ₀ τ₁ side`. -/
def StreamValid (τ₀ τ₁ : ℕ → ℕ) (side : Bool) (k : StreamKind) (idx pos : ℕ) : Prop :=
  ∀ n : ℕ, let (i, p) := streamAdvance k n idx pos
           ExactBlock τ₀ τ₁ side p (streamNext k i).1

theorem initBlock_valid {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {side : Bool} {pos sz : ℕ}
    (hex : ExactBlock τ₀ τ₁ side pos sz) :
    BlockValid τ₀ τ₁ done side pos (initBlock sz pos) := by
  obtain ⟨hsz, hrev⟩ := hex
  unfold initBlock BlockValid
  dsimp only
  refine ⟨hsz, rfl, ?_, ?_⟩
  · intro i hi hnc
    have h2 : 2 ≤ sz := by omega
    have hble : Nat.ble 2 sz = true := Nat.ble_eq.mpr h2
    refine ⟨by simpa [altWalk] using hrev i hi, ?_, ?_⟩
    · intro j hj1 hj2; omega
    · intro j hj
      simp only [hble, ite_true]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp [altWalk]
      · simp only [altWalk, hrev i hi]; omega
  · intro hodd
    have hbeq : Nat.beq (sz % 2) 1 = true := by rw [hodd]; rfl
    have hc : stepSide τ₀ τ₁ side (pos + sz / 2) = pos + sz / 2 := by
      have := hrev (sz / 2) (by omega)
      omega
    refine ⟨rfl, by simpa [flipIfOddB_zero] using hc, ?_, ?_⟩
    · intro j hj1 hj2; omega
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [altWalk, hbeq]

theorem popSide_valid {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {side : Bool} {k : StreamKind}
    {front : List MBlock} {idx pos : ℕ}
    (hf : FrontValid τ₀ τ₁ done side done front pos)
    (hs : StreamValid τ₀ τ₁ side k idx pos) :
    let (b, bs, idx', pos') := popSide k front idx pos
    BlockValid τ₀ τ₁ done side done b ∧
    FrontValid τ₀ τ₁ done side (done + b.size) bs pos' ∧
    StreamValid τ₀ τ₁ side k idx' pos' := by
  cases front with
  | cons b bs =>
    exact ⟨hf.1, hf.2, hs⟩
  | nil =>
    have hdp : done = pos := hf
    subst hdp
    unfold popSide
    dsimp only
    have h0 := hs 0
    simp only [streamAdvance] at h0
    refine ⟨initBlock_valid h0, rfl, ?_⟩
    intro n
    exact hs (n + 1)

/-! ### Core Euclidean Fold Soundness (`foldBlocks_valid`) -/

/-- Zigzag walk induction: starting at `veven 0 = done + q*c + r + k`, alternating `t` pairs of
`(big, small)` arcs reaches `veven t = done + (q - t)*c + r + k` in `t * (lx + ly)` steps,
staying strictly below `done + b` at all intermediate steps `0 < s < t * (lx + ly)`. -/
private theorem zigzag_walk {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {bigSide : Bool} {x y : MBlock}
    (hx : BlockValid τ₀ τ₁ done bigSide done x)
    (hy : BlockValid τ₀ τ₁ done (!bigSide) done y)
    (hxy : y.size < x.size)
    {k t : ℕ}
    (hk : k < x.size - y.size)
    (ht : t ≤ y.size / (x.size - y.size))
    (hncX : ∀ j < t, 2 * ((y.size / (x.size - y.size) - j) * (x.size - y.size) + y.size % (x.size - y.size) + k) + 1 ≠ x.size)
    (hncY : ∀ j < t, 2 * ((j + 1) * (x.size - y.size) - 1 - k) + 1 ≠ y.size)
    (hbdY : ∀ j < t, (j + 1) * (x.size - y.size) - 1 - k < y.size) :
    let c := x.size - y.size
    let q := y.size / c
    let r := y.size % c
    let v0 := done + q * c + r + k
    altWalk τ₀ τ₁ bigSide (t * (x.ell + y.ell)) v0 = done + (q - t) * c + r + k ∧
    (∀ s, 0 < s → s < t * (x.ell + y.ell) → altWalk τ₀ τ₁ bigSide s v0 < done + y.size) ∧
    (∀ s ≤ t * (x.ell + y.ell),
      (if t = 0 then v0 else min x.arcLo y.arcLo) ≤ altWalk τ₀ τ₁ bigSide s v0) := by
  set c := x.size - y.size
  set q := y.size / c
  set r := y.size % c
  have hc_pos : 0 < c := by omega
  have hdiv : y.size = q * c + r := by
    have hdm := Nat.div_add_mod y.size c
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hr_lt : r < c := Nat.mod_lt y.size hc_pos
  have ha_eq : x.size = (q + 1) * c + r := by
    have : (q + 1) * c = q * c + c := by ring
    omega
  set v0 := done + q * c + r + k
  obtain ⟨_, hlx_odd, hx_arc, _⟩ := hx
  obtain ⟨_, hly_odd, hy_arc, _⟩ := hy
  have hsum_even : (x.ell + y.ell) % 2 = 0 := by omega
  revert hncY hbdY ht hncX
  induction t with
  | zero =>
    intro _ _ _ _
    refine ⟨by simp [altWalk], fun s h1 h2 => by omega, fun s hs => ?_⟩
    have hs0 : s = 0 := by omega
    subst hs0; simp [altWalk]
  | succ t ih =>
    intro hncY hbdY ht hncX
    obtain ⟨hpos_t, hlt_t, hlo_t⟩ := ih
      (fun j hj => hncY j (by omega))
      (fun j hj => hbdY j (by omega))
      (by omega)
      (fun j hj => hncX j (by omega))
    have hmul_even : (t * (x.ell + y.ell)) % 2 = 0 := by
      rw [Nat.mul_mod, hsum_even]; simp
    have hside_t : flipIfOddB bigSide (t * (x.ell + y.ell)) = bigSide :=
      flipIfOddB_even bigSide hmul_even
    have hside_mid : flipIfOddB bigSide (t * (x.ell + y.ell) + x.ell) = !bigSide := by
      rw [← flipIfOddB_add, hside_t, flipIfOddB_odd bigSide hlx_odd]
    set ix := (q - t) * c + r + k
    have hix_lt : ix < x.size := by
      have : (q - t) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hix_nc : 2 * ix + 1 ≠ x.size := hncX t (by omega)
    obtain ⟨hx_end, hx_int, hx_lo⟩ := hx_arc ix hix_lt hix_nc
    set iy := (t + 1) * c - 1 - k
    have hiy_lt : iy < y.size := hbdY t (by omega)
    have hiy_nc : 2 * iy + 1 ≠ y.size := hncY t (by omega)
    obtain ⟨hy_end, hy_int, hy_lo⟩ := hy_arc iy hiy_lt hiy_nc
    have hmirrorX : done + x.size - 1 - ix = done + iy := by
      have h1 : (q - t) * c + (t + 1) * c = (q + 1) * c := by
        rw [← Nat.add_mul]; congr 1; omega
      have h2 : c ≤ (t + 1) * c := Nat.le_mul_of_pos_left c (by omega)
      omega
    have hmirrorY : done + y.size - 1 - iy = done + (q - (t + 1)) * c + r + k := by
      have h1 : (q - (t + 1)) * c + (t + 1) * c = q * c := by
        rw [← Nat.add_mul]; congr 1; omega
      have h2 : c ≤ (t + 1) * c := Nat.le_mul_of_pos_left c (by omega)
      omega
    have hveven_t : done + (q - t) * c + r + k = done + ix := by omega
    have hstep1 : altWalk τ₀ τ₁ bigSide (t * (x.ell + y.ell) + x.ell) v0 = done + iy := by
      rw [altWalk_add, hside_t, hpos_t, hveven_t, hx_end, hmirrorX]
    have hstep2 : altWalk τ₀ τ₁ bigSide ((t + 1) * (x.ell + y.ell)) v0 =
        done + (q - (t + 1)) * c + r + k := by
      rw [show (t + 1) * (x.ell + y.ell) = (t * (x.ell + y.ell) + x.ell) + y.ell by ring,
          altWalk_add, hside_mid, hstep1, hy_end, hmirrorY]
    refine ⟨hstep2, ?_, ?_⟩
    · intro s hs1 hs2
      by_cases hlt1 : s < t * (x.ell + y.ell)
      · exact hlt_t s hs1 hlt1
      · by_cases heq1 : s = t * (x.ell + y.ell)
        · subst heq1
          rw [hpos_t]
          have ht_pos : 1 ≤ t := by
            by_contra ht0; simp only [not_le] at ht0
            have : t = 0 := by omega
            subst this; simp at hs1
          have hle : (q - t) * c + c ≤ q * c := by
            rw [show (q - t) * c + c = (q - t + 1) * c by ring]
            exact Nat.mul_le_mul_right c (by omega)
          change done + (q - t) * c + r + k < done + y.size
          omega
        · by_cases hlt2 : s < t * (x.ell + y.ell) + x.ell
          · rw [show s = t * (x.ell + y.ell) + (s - t * (x.ell + y.ell)) by omega,
                altWalk_add, hside_t, hpos_t, hveven_t]
            exact lt_of_lt_of_le (hx_int _ (by omega) (by omega)) (by omega)
          · by_cases heq2 : s = t * (x.ell + y.ell) + x.ell
            · subst heq2; rw [hstep1]; omega
            · rw [show s = (t * (x.ell + y.ell) + x.ell) + (s - (t * (x.ell + y.ell) + x.ell)) by omega,
                  altWalk_add, hside_mid, hstep1]
              have hlen : (t + 1) * (x.ell + y.ell) = t * (x.ell + y.ell) + x.ell + y.ell := by ring
              exact lt_of_lt_of_le (hy_int _ (by omega) (by omega)) (by omega)
    · intro s hs
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      by_cases hle1 : s ≤ t * (x.ell + y.ell)
      · have hprev := hlo_t s hle1
        cases t with
        | zero =>
          have hs0 : s = 0 := by omega
          subst hs0
          have hx0 := hx_lo 0 (Nat.zero_le _)
          simp only [altWalk] at hx0 hveven_t ⊢
          have hv0_eq : v0 = done + ix := by omega
          exact le_trans (min_le_left _ _) (by change x.arcLo ≤ v0; rw [hv0_eq]; exact hx0)
        | succ t' =>
          simpa using hprev
      · by_cases hle2 : s ≤ t * (x.ell + y.ell) + x.ell
        · rw [show s = t * (x.ell + y.ell) + (s - t * (x.ell + y.ell)) by omega,
              altWalk_add, hside_t, hpos_t, hveven_t]
          exact le_trans (min_le_left _ _) (hx_lo _ (by omega))
        · rw [show s = (t * (x.ell + y.ell) + x.ell) + (s - (t * (x.ell + y.ell) + x.ell)) by omega,
              altWalk_add, hside_mid, hstep1]
          have hlen : (t + 1) * (x.ell + y.ell) = t * (x.ell + y.ell) + x.ell + y.ell := by ring
          exact le_trans (min_le_right _ _) (hy_lo _ (by omega))

private def foldDBlock (big small : MBlock) : MBlock :=
  let c := big.size - small.size
  let q := small.size / c
  let r := small.size % c
  let lx := big.ell
  let ly := small.ell
  let ell1 := (q + 1) * lx + q * ly
  let h := q / 2
  let qOdd := Nat.beq (q % 2) 1
  let d := c - r
  let dArcLo :=
    if Nat.ble 2 d then
      if Nat.beq q 0 then big.arcLo else mNatMin big.arcLo small.arcLo
    else M_INF
  let (dEp, dTail, dTailLo) :=
    if Nat.beq (d % 2) 0 then (0, 0, M_INF)
    else if qOdd then
      (small.ep, (h + 1) * lx + h * ly + small.tail,
       if Nat.beq h 0 then mNatMin big.arcLo small.tailLo
       else mNatMin big.arcLo (mNatMin small.arcLo small.tailLo))
    else
      (big.ep, h * (lx + ly) + big.tail,
       if Nat.beq h 0 then big.tailLo
       else mNatMin big.arcLo (mNatMin small.arcLo big.tailLo))
  ⟨d, ell1, dTail, dEp, dArcLo, dTailLo⟩

private def foldRBlock (big small : MBlock) : MBlock :=
  let c := big.size - small.size
  let q := small.size / c
  let r := small.size % c
  let lx := big.ell
  let ly := small.ell
  let ell1 := (q + 1) * lx + q * ly
  let h := q / 2
  let qOdd := Nat.beq (q % 2) 1
  let rArcLo := if Nat.ble 2 r then mNatMin big.arcLo small.arcLo else M_INF
  let (rEp, rTail, rTailLo) :=
    if Nat.beq (r % 2) 0 then (0, 0, M_INF)
    else if qOdd then
      (big.ep, (h + 1) * (lx + ly) + big.tail,
       mNatMin big.arcLo (mNatMin small.arcLo big.tailLo))
    else
      (small.ep, (h + 1) * lx + h * ly + small.tail,
       if Nat.beq h 0 then mNatMin big.arcLo small.tailLo
       else mNatMin big.arcLo (mNatMin small.arcLo small.tailLo))
  ⟨r, ell1 + lx + ly, rTail, rEp, rArcLo, rTailLo⟩

private theorem foldBlocks_eq (big small : MBlock) :
    foldBlocks big small =
      if Nat.beq (small.size % (big.size - small.size)) 0 then [foldDBlock big small]
      else [foldDBlock big small, foldRBlock big small] := rfl

private theorem foldBlocks_d_valid {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {bigSide : Bool} {x y : MBlock}
    (hx : BlockValid τ₀ τ₁ done bigSide done x)
    (hy : BlockValid τ₀ τ₁ done (!bigSide) done y)
    (hxy : y.size < x.size) :
    BlockValid τ₀ τ₁ (done + y.size) bigSide (done + y.size) (foldDBlock x y) := by
  unfold foldDBlock BlockValid
  dsimp only
  set c := x.size - y.size
  set q := y.size / c
  set r := y.size % c
  set d := c - r
  set lx := x.ell
  set ly := y.ell
  set ell1 := (q + 1) * lx + q * ly
  set h := q / 2
  have hc_pos : 0 < c := by omega
  have hdiv : y.size = q * c + r := by
    have hdm := Nat.div_add_mod y.size c
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hr_lt : r < c := Nat.mod_lt y.size hc_pos
  have hd_pos : 1 ≤ d := by omega
  have ha_eq : x.size = (q + 1) * c + r := by
    have : (q + 1) * c = q * c + c := by ring
    omega
  have ⟨_, hlx_odd, hx_arc, hx_ctr⟩ := hx
  have ⟨_, hly_odd, hy_arc, hy_ctr⟩ := hy
  have hell1_odd : ell1 % 2 = 1 := by
    have : ell1 = q * (lx + ly) + lx := by ring
    have hev : (lx + ly) % 2 = 0 := by omega
    rw [this, Nat.add_mod, Nat.mul_mod, hev]; simpa using hlx_odd
  have hsum_even : (lx + ly) % 2 = 0 := by omega
  · refine ⟨hd_pos, hell1_odd, ?_, ?_⟩
    · -- Arcs of `d`
      intro k hk hnc
      have h2d : 2 ≤ d := by omega
      have hble2d : Nat.ble 2 d = true := Nat.ble_eq.mpr h2d
      have hncX : ∀ j < q, 2 * ((q - j) * c + r + k) + 1 ≠ x.size := by
        intro j hj heq
        have hmul : 2 * ((q - j) * c) = 2 * (q - j) * c := by ring
        rcases lt_trichotomy (2 * (q - j)) (q + 1) with hlt | he | hgt
        · rcases lt_or_eq_of_le (show 2 * (q - j) ≤ q by omega) with hlt2 | he2
          · have : 2 * (q - j) * c + 2 * c ≤ (q + 1) * c := by
              rw [show 2 * (q - j) * c + 2 * c = (2 * (q - j) + 2) * c by ring]
              exact Nat.mul_le_mul_right c (by omega)
            omega
          · have : 2 * (q - j) * c = q * c := by rw [he2]
            have : (q + 1) * c = q * c + c := by ring
            omega
        · have : 2 * (q - j) * c = (q + 1) * c := by rw [he]
          omega
        · have : (q + 1) * c + c ≤ 2 * (q - j) * c := by
            rw [show (q + 1) * c + c = (q + 2) * c by ring]
            exact Nat.mul_le_mul_right c (by omega)
          omega
      have hncY : ∀ j < q, 2 * ((j + 1) * c - 1 - k) + 1 ≠ y.size := by
        intro j hj heq
        have hge : c ≤ (j + 1) * c := Nat.le_mul_of_pos_left c (by omega)
        have hmul : 2 * ((j + 1) * c) = 2 * (j + 1) * c := by ring
        rcases lt_trichotomy (2 * (j + 1)) q with hlt | he | hgt
        · have : 2 * (j + 1) * c + c ≤ q * c := by
            rw [show 2 * (j + 1) * c + c = (2 * (j + 1) + 1) * c by ring]
            exact Nat.mul_le_mul_right c (by omega)
          omega
        · have : 2 * (j + 1) * c = q * c := by rw [he]
          omega
        · have h1 : (q + 1) * c ≤ 2 * (j + 1) * c := Nat.mul_le_mul_right c (by omega)
          have h2 : (q + 1) * c = q * c + c := by ring
          rcases lt_or_eq_of_le (show q + 1 ≤ 2 * (j + 1) by omega) with hgt2 | he2
          · have : (q + 2) * c ≤ 2 * (j + 1) * c := Nat.mul_le_mul_right c (by omega)
            have : (q + 2) * c = q * c + 2 * c := by ring
            omega
          · have : 2 * (j + 1) * c = q * c + c := by rw [← he2]; ring
            omega
      have hbdY : ∀ j < q, (j + 1) * c - 1 - k < y.size := by
        intro j hj
        have hle : (j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
        omega
      obtain ⟨hpos_q, hlt_q, hlo_q⟩ := zigzag_walk hx hy hxy (by omega) (le_refl q) hncX hncY hbdY
      have hveq : done + y.size + k = done + q * c + r + k := by omega
      rw [hveq]
      have hq_even : (q * (lx + ly)) % 2 = 0 := by rw [Nat.mul_mod, hsum_even]; simp
      have hside_q : flipIfOddB bigSide (q * (lx + ly)) = bigSide := flipIfOddB_even bigSide hq_even
      have hix_lt : r + k < x.size := by
        have : 0 ≤ q * c := Nat.zero_le _; omega
      have hix_nc : 2 * (r + k) + 1 ≠ x.size := by
        intro heq
        have : q * c = 0 := by
          by_cases hq0 : q = 0
          · simp [hq0]
          · have : c ≤ q * c := Nat.le_mul_of_pos_left c (Nat.pos_of_ne_zero hq0)
            have : (q + 1) * c = q * c + c := by ring
            omega
        have hq0 : q = 0 := by
          rcases Nat.mul_eq_zero.mp this with hq0 | hc0
          · exact hq0
          · omega
        have ha0 : x.size = c + r := by rw [ha_eq, hq0]; ring
        omega
      obtain ⟨hx_end, hx_int, hx_lo⟩ := hx_arc (r + k) hix_lt hix_nc
      have hpos_q' : altWalk τ₀ τ₁ bigSide (q * (lx + ly)) (done + q * c + r + k) = done + (r + k) := by
        change altWalk τ₀ τ₁ bigSide (q * (lx + ly)) (done + q * c + r + k) = done + (q - q) * c + r + k at hpos_q
        rw [hpos_q, Nat.sub_self, Nat.zero_mul]; omega
      have hell_split : ell1 = q * (lx + ly) + lx := by ring
      have hfinal : altWalk τ₀ τ₁ bigSide ell1 (done + q * c + r + k) = done + y.size + d - 1 - k := by
        rw [hell_split, altWalk_add, hside_q, hpos_q', hx_end]
        have : (q + 1) * c = q * c + c := by ring
        omega
      refine ⟨hfinal, ?_, ?_⟩
      · intro s hs1 hs2
        by_cases hlt1 : s < q * (lx + ly)
        · exact hlt_q s hs1 hlt1
        · by_cases heq1 : s = q * (lx + ly)
          · subst heq1; rw [hpos_q']
            have hq_pos : 1 ≤ q := by
              cases hqv : q with
              | zero => rw [hqv, Nat.zero_mul] at hs1; omega
              | succ _ => exact Nat.succ_pos _
            have : c ≤ q * c := Nat.le_mul_of_pos_left c hq_pos
            omega
          · rw [show s = q * (lx + ly) + (s - q * (lx + ly)) by omega,
                altWalk_add, hside_q, hpos_q']
            exact lt_of_lt_of_le (hx_int _ (by omega) (by omega)) (by omega)
      · intro s hs
        simp only [hble2d, ite_true]
        by_cases hle1 : s ≤ q * (lx + ly)
        · have hprev := hlo_q s hle1
          cases hq0 : Nat.beq q 0
          · have hqne : q ≠ 0 := Nat.ne_of_beq_eq_false hq0
            simp only [Bool.false_eq_true, ite_false, mNatMin_eq]
            simpa [hqne] using hprev
          · have hqeq : q = 0 := Nat.eq_of_beq_eq_true hq0
            have hs0 : s = 0 := by rw [hqeq, Nat.zero_mul] at hle1; omega
            subst hs0
            simp only [ite_true, altWalk]
            have hx0 := hx_lo 0 (Nat.zero_le _)
            have hv0_eq : done + q * c + r + k = done + (r + k) := by rw [hqeq, Nat.zero_mul]; omega
            simpa [altWalk, hv0_eq] using hx0
        · rw [show s = q * (lx + ly) + (s - q * (lx + ly)) by omega,
              altWalk_add, hside_q, hpos_q']
          have hxl := hx_lo (s - q * (lx + ly)) (by omega)
          cases Nat.beq q 0
          · simp only [Bool.false_eq_true, ite_false, mNatMin_eq]
            exact le_trans (min_le_left _ _) hxl
          · exact hxl
    · -- Center of `d` (when `d % 2 = 1`)
      intro hd_odd
      have hd_ne0 : Nat.beq (d % 2) 0 = false := by rw [hd_odd]; rfl
      set k := d / 2
      have hk2 : 2 * k + 1 = d := by omega
      have hveq : done + y.size + d / 2 = done + q * c + r + k := by omega
      simp only [hd_ne0, Bool.false_eq_true, ite_false]
      rw [hveq]
      -- Common non-center checks for `j < h`
      have hncX_h : ∀ j < h, 2 * ((q - j) * c + r + k) + 1 ≠ x.size := by
        intro j hj heq
        have hmul : 2 * ((q - j) * c) = 2 * (q - j) * c := by ring
        have hgt : (q + 1) * c + c ≤ 2 * (q - j) * c := by
          rw [show (q + 1) * c + c = (q + 2) * c by ring]
          exact Nat.mul_le_mul_right c (by omega)
        omega
      have hncY_h : ∀ j < h, 2 * ((j + 1) * c - 1 - k) + 1 ≠ y.size := by
        intro j hj heq
        have hge : c ≤ (j + 1) * c := Nat.le_mul_of_pos_left c (by omega)
        have hmul : 2 * ((j + 1) * c) = 2 * (j + 1) * c := by ring
        have hlt : 2 * (j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
        omega
      have hbdY_h : ∀ j < h, (j + 1) * c - 1 - k < y.size := by
        intro j hj
        have : (j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
        omega
      obtain ⟨hpos_h, hlt_h, hlo_h⟩ := zigzag_walk hx hy hxy (by omega) (Nat.div_le_self q 2) hncX_h hncY_h hbdY_h
      change altWalk τ₀ τ₁ bigSide (h * (lx + ly)) (done + q * c + r + k) = done + (q - h) * c + r + k at hpos_h
      have hh_even : (h * (lx + ly)) % 2 = 0 := by rw [Nat.mul_mod, hsum_even]; simp
      have hside_h : flipIfOddB bigSide (h * (lx + ly)) = bigSide := flipIfOddB_even bigSide hh_even
      cases hqodd : Nat.beq (q % 2) 1
      · -- `q = 2 * h` even: hits center of `x` after `h * (lx + ly)` steps
        simp only [Bool.false_eq_true, ite_false]
        have hq2h : q = 2 * h := by
          have : q % 2 ≠ 1 := Nat.ne_of_beq_eq_false hqodd
          omega
        have ha_odd : x.size % 2 = 1 := by
          have : (q + 1) * c = 2 * (h * c) + c := by rw [hq2h]; ring
          omega
        have hcx : done + (q - h) * c + r + k = done + x.size / 2 := by
          have h1 : 2 * ((q - h) * c) = 2 * h * c := by
            have : q - h = h := by omega
            rw [this]; ring
          have h2 : (q + 1) * c = 2 * h * c + c := by rw [hq2h]; ring
          omega
        obtain ⟨hxt_ep, hxt_fix, hxt_int, hxt_lo⟩ := hx_ctr ha_odd
        rw [hcx] at hpos_h
        refine ⟨by rw [altWalk_add, hside_h, hpos_h, hxt_ep],
                by rw [← flipIfOddB_add, hside_h]; exact hxt_fix, ?_, ?_⟩
        · intro s hs1 hs2
          by_cases hlt1 : s < h * (lx + ly)
          · exact hlt_h s hs1 hlt1
          · by_cases heq1 : s = h * (lx + ly)
            · subst heq1; rw [hpos_h]
              have hh_pos : 1 ≤ h := by
                by_contra hh0; have hh_eq0 : h = 0 := by omega
                rw [hh_eq0, Nat.zero_mul] at hs1; omega
              have h1 : (q - h) * c + c ≤ q * c := by
                rw [show (q - h) * c + c = (q - h + 1) * c by ring]
                exact Nat.mul_le_mul_right c (by omega)
              omega
            · rw [show s = h * (lx + ly) + (s - h * (lx + ly)) by omega,
                  altWalk_add, hside_h, hpos_h]
              exact lt_of_lt_of_le (hxt_int _ (by omega) (by omega)) (by omega)
        · intro s hs
          by_cases hle1 : s ≤ h * (lx + ly)
          · have hprev := hlo_h s hle1
            cases hh0 : Nat.beq h 0
            · have hhne : h ≠ 0 := Nat.ne_of_beq_eq_false hh0
              simp only [Bool.false_eq_true, ite_false, mNatMin_eq]
              change (if h = 0 then _ else min x.arcLo y.arcLo) ≤
                altWalk τ₀ τ₁ bigSide s (done + q * c + r + k) at hprev
              simp only [hhne, ite_false] at hprev
              have hmin : min x.arcLo (min y.arcLo x.tailLo) ≤ min x.arcLo y.arcLo :=
                le_min (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
              exact le_trans hmin hprev
            · have hheq : h = 0 := Nat.eq_of_beq_eq_true hh0
              have hs0 : s = 0 := by rw [hheq, Nat.zero_mul] at hle1; omega
              subst hs0
              have hx0 := hxt_lo 0 (Nat.zero_le _)
              simp only [ite_true, altWalk] at hx0 ⊢
              have hv0_eq : done + q * c + r + k = done + x.size / 2 := by
                have hqh : q - h = q := by rw [hheq, Nat.sub_zero]
                rw [hqh] at hcx; exact hcx
              rw [hv0_eq]
              exact hx0
          · rw [show s = h * (lx + ly) + (s - h * (lx + ly)) by omega,
                altWalk_add, hside_h, hpos_h]
            have htl := hxt_lo (s - h * (lx + ly)) (by omega)
            cases Nat.beq h 0
            · simp only [Bool.false_eq_true, ite_false, mNatMin_eq]; omega
            · exact htl
      · -- `q = 2 * h + 1` odd: hits center of `y` after `h * (lx + ly) + lx` steps
        simp only [ite_true]
        have hq2h1 : q = 2 * h + 1 := by
          have : q % 2 = 1 := Nat.eq_of_beq_eq_true hqodd
          omega
        have hb_odd : y.size % 2 = 1 := by
          have : q * c = 2 * (h * c) + c := by rw [hq2h1]; ring
          omega
        have hix_lt : (q - h) * c + r + k < x.size := by
          have : (q - h) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
          omega
        have hix_nc : 2 * ((q - h) * c + r + k) + 1 ≠ x.size := by
          intro heq
          have h1 : 2 * ((q - h) * c) = (2 * h + 2) * c := by
            rw [show q - h = h + 1 by omega]; ring
          have h2 : (q + 1) * c = (2 * h + 2) * c := by rw [hq2h1]
          omega
        obtain ⟨hx_end, hx_int, hx_lo⟩ := hx_arc ((q - h) * c + r + k) hix_lt hix_nc
        have hcy : done + x.size - 1 - ((q - h) * c + r + k) = done + y.size / 2 := by
          have h1 : (q - h) * c = (h + 1) * c := by rw [show q - h = h + 1 by omega]
          have h2 : (q + 1) * c = (2 * h + 2) * c := by rw [hq2h1]
          have h3 : q * c = (2 * h + 1) * c := by rw [hq2h1]
          have h4 : (2 * h + 2) * c = (h + 1) * c + (h + 1) * c := by ring
          have h5 : (2 * h + 1) * c = 2 * (h * c) + c := by ring
          have h6 : (h + 1) * c = h * c + c := by ring
          omega
        obtain ⟨hyt_ep, hyt_fix, hyt_int, hyt_lo⟩ := hy_ctr hb_odd
        have hstep_y : altWalk τ₀ τ₁ bigSide (h * (lx + ly) + lx) (done + q * c + r + k) = done + y.size / 2 := by
          rw [altWalk_add, hside_h, hpos_h, show done + (q - h) * c + r + k = done + ((q - h) * c + r + k) by omega,
              hx_end, hcy]
        have hside_y : flipIfOddB bigSide (h * (lx + ly) + lx) = !bigSide := by
          rw [← flipIfOddB_add, hside_h, flipIfOddB_odd bigSide hlx_odd]
        have htot : (h + 1) * lx + h * ly + y.tail = (h * (lx + ly) + lx) + y.tail := by ring
        refine ⟨by rw [htot, altWalk_add, hside_y, hstep_y, hyt_ep],
                by rw [htot, ← flipIfOddB_add, hside_y]; exact hyt_fix, ?_, ?_⟩
        · intro s hs1 hs2
          by_cases hlt1 : s < h * (lx + ly)
          · exact hlt_h s hs1 hlt1
          · by_cases heq1 : s = h * (lx + ly)
            · subst heq1; rw [hpos_h]
              have hh_pos : 1 ≤ h := by
                by_contra hh0; have hh_eq0 : h = 0 := by omega
                rw [hh_eq0, Nat.zero_mul] at hs1; omega
              have : (q - h) * c + c ≤ q * c := by
                rw [show (q - h) * c + c = (q - h + 1) * c by ring]
                exact Nat.mul_le_mul_right c (by omega)
              omega
            · by_cases hlt2 : s < h * (lx + ly) + lx
              · rw [show s = h * (lx + ly) + (s - h * (lx + ly)) by omega,
                    altWalk_add, hside_h, hpos_h,
                    show done + (q - h) * c + r + k = done + ((q - h) * c + r + k) by omega]
                exact lt_of_lt_of_le (hx_int _ (by omega) (by omega)) (by omega)
              · by_cases heq2 : s = h * (lx + ly) + lx
                · subst heq2; rw [hstep_y]; omega
                · rw [show s = (h * (lx + ly) + lx) + (s - (h * (lx + ly) + lx)) by omega,
                      altWalk_add, hside_y, hstep_y]
                  exact lt_of_lt_of_le (hyt_int _ (by omega) (by omega)) (by omega)
        · intro s hs
          by_cases hle1 : s ≤ h * (lx + ly)
          · have hprev := hlo_h s hle1
            cases hh0 : Nat.beq h 0
            · have hhne : h ≠ 0 := Nat.ne_of_beq_eq_false hh0
              simp only [Bool.false_eq_true, ite_false, mNatMin_eq]
              change (if h = 0 then _ else min x.arcLo y.arcLo) ≤
                altWalk τ₀ τ₁ bigSide s (done + q * c + r + k) at hprev
              simp only [hhne, ite_false] at hprev
              omega
            · have hheq : h = 0 := Nat.eq_of_beq_eq_true hh0
              have hs0 : s = 0 := by rw [hheq, Nat.zero_mul] at hle1; omega
              subst hs0
              have hx0 := hx_lo 0 (Nat.zero_le _)
              simp only [ite_true, mNatMin_eq, altWalk] at hx0 ⊢
              rw [show done + q * c + r + k = done + ((q - h) * c + r + k) by rw [hheq, Nat.sub_zero]; omega]
              exact le_trans (min_le_left _ _) hx0
          · by_cases hle2 : s ≤ h * (lx + ly) + lx
            · rw [show s = h * (lx + ly) + (s - h * (lx + ly)) by omega,
                  altWalk_add, hside_h, hpos_h,
                  show done + (q - h) * c + r + k = done + ((q - h) * c + r + k) by omega]
              have hxl := hx_lo (s - h * (lx + ly)) (by omega)
              cases Nat.beq h 0
              · simp only [Bool.false_eq_true, ite_false, mNatMin_eq]; omega
              · simp only [ite_true, mNatMin_eq]; omega
            · rw [show s = (h * (lx + ly) + lx) + (s - (h * (lx + ly) + lx)) by omega,
                  altWalk_add, hside_y, hstep_y]
              have htl := hyt_lo (s - (h * (lx + ly) + lx)) (by omega)
              cases Nat.beq h 0
              · simp only [Bool.false_eq_true, ite_false, mNatMin_eq]; omega
              · simp only [ite_true, mNatMin_eq]; omega

private theorem foldR_arcs_pre {xs ys k' : ℕ}
    (hxy : ys < xs)
    (hk' : k' < ys % (xs - ys))
    (hnc' : 2 * k' + 1 ≠ ys % (xs - ys)) :
    let c := xs - ys
    let q := ys / c
    let r := ys % c
    let k := (c - r) + k'
    k < c ∧
    (∀ j < q, 2 * ((q - j) * c + r + k) + 1 ≠ xs) ∧
    (∀ j < q, 2 * ((j + 1) * c - 1 - k) + 1 ≠ ys) ∧
    (∀ j < q, (j + 1) * c - 1 - k < ys) ∧
    c + k' < xs ∧ 2 * (c + k') + 1 ≠ xs ∧
    ys - 1 - k' < ys ∧ 2 * (ys - 1 - k') + 1 ≠ ys ∧
    k' < xs ∧ 2 * k' + 1 ≠ xs := by
  dsimp only
  set c := xs - ys
  set q := ys / c
  set r := ys % c
  set d := c - r
  set k := d + k'
  have hc_pos : 0 < c := by omega
  have hdiv : ys = q * c + r := by
    have hdm := Nat.div_add_mod ys c
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hr_lt : r < c := Nat.mod_lt ys hc_pos
  have ha_eq : xs = (q + 1) * c + r := by
    have : (q + 1) * c = q * c + c := by ring
    omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · intro j hj heq
    have h1 : (q - j) * c + r + k = (q - j + 1) * c + k' := by
      have : (q - j + 1) * c = (q - j) * c + c := by ring
      omega
    have hmul : 2 * ((q - j + 1) * c) = 2 * (q - j + 1) * c := by ring
    rcases lt_trichotomy (2 * (q - j + 1)) (q + 1) with hlt | he | hgt
    · have : 2 * (q - j + 1) * c + c ≤ (q + 1) * c := by
        rw [show 2 * (q - j + 1) * c + c = (2 * (q - j + 1) + 1) * c by ring]
        exact Nat.mul_le_mul_right c (by omega)
      omega
    · have : 2 * (q - j + 1) * c = (q + 1) * c := by rw [he]
      omega
    · have : (q + 1) * c + c ≤ 2 * (q - j + 1) * c := by
        rw [show (q + 1) * c + c = (q + 2) * c by ring]
        exact Nat.mul_le_mul_right c (by omega)
      omega
  · intro j hj heq
    have h1 : (j + 1) * c - 1 - k = j * c + (r - 1 - k') := by
      have : (j + 1) * c = j * c + c := by ring
      omega
    have hmul : 2 * (j * c) = 2 * j * c := by ring
    rcases lt_trichotomy (2 * j) q with hlt | he | hgt
    · have hle : (2 * j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
      have : (2 * j + 1) * c = 2 * (j * c) + c := by ring
      rcases lt_or_eq_of_le (show 2 * j + 1 ≤ q by omega) with hlt2 | he2
      · have : (2 * j + 2) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
        have : (2 * j + 2) * c = 2 * (j * c) + 2 * c := by ring
        omega
      · have : q * c = 2 * (j * c) + c := by rw [← he2]; ring
        omega
    · have : 2 * (j * c) = q * c := by rw [← he]; ring
      omega
    · have : (q + 1) * c ≤ 2 * j * c := Nat.mul_le_mul_right c (by omega)
      have : (q + 1) * c = q * c + c := by ring
      omega
  · intro j hj
    have : (j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
    omega
  · have : c ≤ (q + 1) * c := Nat.le_mul_of_pos_left c (Nat.succ_pos q)
    omega
  · intro heq
    rcases lt_trichotomy 2 (q + 1) with hlt | he | hgt
    · have : 3 * c ≤ (q + 1) * c := Nat.mul_le_mul_right c (by omega)
      omega
    · have : 2 * c = (q + 1) * c := by rw [he]
      omega
    · have hq0 : q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hgt)
      have ha0 : xs = c + r := by rw [ha_eq, hq0]; ring
      omega
  · intro heq
    by_cases hq0 : q = 0
    · have hb0 : ys = r := by rw [hdiv, hq0]; ring
      omega
    · have : c ≤ q * c := Nat.le_mul_of_pos_left c (Nat.pos_of_ne_zero hq0)
      omega
  · have : c ≤ (q + 1) * c := Nat.le_mul_of_pos_left c (Nat.succ_pos q)
    omega
  · have : c ≤ (q + 1) * c := Nat.le_mul_of_pos_left c (Nat.succ_pos q)
    omega

private theorem foldBlocks_r_arcs {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {bigSide : Bool} {x y : MBlock}
    (hx : BlockValid τ₀ τ₁ done bigSide done x)
    (hy : BlockValid τ₀ τ₁ done (!bigSide) done y)
    (hxy : y.size < x.size) :
    ∀ k' < (foldRBlock x y).size, 2 * k' + 1 ≠ (foldRBlock x y).size →
      altWalk τ₀ τ₁ bigSide (foldRBlock x y).ell
          (done + y.size + ((x.size - y.size) - y.size % (x.size - y.size)) + k') =
        done + y.size + ((x.size - y.size) - y.size % (x.size - y.size)) + (foldRBlock x y).size - 1 - k' ∧
      (∀ s, 0 < s → s < (foldRBlock x y).ell →
        altWalk τ₀ τ₁ bigSide s
          (done + y.size + ((x.size - y.size) - y.size % (x.size - y.size)) + k') < done + y.size) ∧
      (∀ s ≤ (foldRBlock x y).ell,
        (foldRBlock x y).arcLo ≤
          altWalk τ₀ τ₁ bigSide s
            (done + y.size + ((x.size - y.size) - y.size % (x.size - y.size)) + k')) := by
  unfold foldRBlock
  dsimp only
  set c := x.size - y.size
  set q := y.size / c
  set r := y.size % c
  set d := c - r
  set lx := x.ell
  set ly := y.ell
  set ell1 := (q + 1) * lx + q * ly
  have hc_pos : 0 < c := by omega
  have hdiv : y.size = q * c + r := by
    have hdm := Nat.div_add_mod y.size c
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hr_lt : r < c := Nat.mod_lt y.size hc_pos
  have ha_eq : x.size = (q + 1) * c + r := by
    have : (q + 1) * c = q * c + c := by ring
    omega
  have ⟨_, hlx_odd, hx_arc, _⟩ := hx
  have ⟨_, hly_odd, hy_arc, _⟩ := hy
  have hsum_even : (lx + ly) % 2 = 0 := by omega
  intro k' hk' hnc'
  have h2r : 2 ≤ r := by omega
  have hble2r : Nat.ble 2 r = true := Nat.ble_eq.mpr h2r
  set k := d + k'
  obtain ⟨hk, hncX, hncY, hbdY, hix1_lt, hix1_nc, hiy1_lt, hiy1_nc, hix2_lt, hix2_nc⟩ :=
    foldR_arcs_pre hxy hk' hnc'
  obtain ⟨hpos_q, hlt_q, hlo_q⟩ := zigzag_walk hx hy hxy hk (le_refl q) hncX hncY hbdY
  have hveq : done + y.size + d + k' = done + q * c + r + k := by omega
  rw [hveq]
  have hq_even : (q * (lx + ly)) % 2 = 0 := by rw [Nat.mul_mod, hsum_even]; simp
  have hside_q : flipIfOddB bigSide (q * (lx + ly)) = bigSide := flipIfOddB_even bigSide hq_even
  have hside_q1 : flipIfOddB bigSide (q * (lx + ly) + lx) = !bigSide := by
    rw [← flipIfOddB_add, hside_q, flipIfOddB_odd bigSide hlx_odd]
  have hside_q2 : flipIfOddB bigSide (q * (lx + ly) + lx + ly) = bigSide := by
    rw [← flipIfOddB_add, hside_q1, flipIfOddB_odd (!bigSide) hly_odd, Bool.not_not]
  obtain ⟨hx1_end, hx1_int, hx1_lo⟩ := hx_arc (c + k') hix1_lt hix1_nc
  obtain ⟨hy1_end, hy1_int, hy1_lo⟩ := hy_arc (y.size - 1 - k') hiy1_lt hiy1_nc
  obtain ⟨hx2_end, hx2_int, hx2_lo⟩ := hx_arc k' hix2_lt hix2_nc
  have hpos_q' : altWalk τ₀ τ₁ bigSide (q * (lx + ly)) (done + q * c + r + k) = done + (c + k') := by
    change altWalk τ₀ τ₁ bigSide (q * (lx + ly)) (done + q * c + r + k) = done + (q - q) * c + r + k at hpos_q
    rw [hpos_q, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
    exact congrArg (done + ·) (show r + k = c + k' by omega)
  have hpos_q1 : altWalk τ₀ τ₁ bigSide (q * (lx + ly) + lx) (done + q * c + r + k) =
      done + (y.size - 1 - k') := by
    rw [altWalk_add, hside_q, hpos_q', hx1_end]
    have : (q + 1) * c = q * c + c := by ring
    omega
  have hpos_q2 : altWalk τ₀ τ₁ bigSide (q * (lx + ly) + lx + ly) (done + q * c + r + k) =
      done + k' := by
    rw [altWalk_add, hside_q1, hpos_q1, hy1_end]; omega
  have hell2_split : ell1 + lx + ly = (q * (lx + ly) + lx + ly) + lx := by ring
  have hfinal : altWalk τ₀ τ₁ bigSide (ell1 + lx + ly) (done + q * c + r + k) =
      done + y.size + d + r - 1 - k' := by
    rw [hell2_split, altWalk_add, hside_q2, hpos_q2, hx2_end]
    have : (q + 1) * c = q * c + c := by ring
    omega
  refine ⟨hfinal, ?_, ?_⟩
  · intro s hs1 hs2
    by_cases h1 : s < q * (lx + ly)
    · exact hlt_q s hs1 h1
    · by_cases h1e : s = q * (lx + ly)
      · subst h1e; rw [hpos_q']
        have hq_pos : 1 ≤ q := by
          cases hqv : q with
          | zero => rw [hqv, Nat.zero_mul] at hs1; omega
          | succ _ => exact Nat.succ_pos _
        have : c ≤ q * c := Nat.le_mul_of_pos_left c hq_pos
        omega
      · by_cases h2 : s < q * (lx + ly) + lx
        · rw [show s = q * (lx + ly) + (s - q * (lx + ly)) by omega,
              altWalk_add, hside_q, hpos_q']
          exact lt_of_lt_of_le (hx1_int _ (by omega) (by omega)) (by omega)
        · by_cases h2e : s = q * (lx + ly) + lx
          · subst h2e; rw [hpos_q1]; omega
          · by_cases h3 : s < q * (lx + ly) + lx + ly
            · rw [show s = (q * (lx + ly) + lx) + (s - (q * (lx + ly) + lx)) by omega,
                  altWalk_add, hside_q1, hpos_q1]
              exact lt_of_lt_of_le (hy1_int _ (by omega) (by omega)) (by omega)
            · by_cases h3e : s = q * (lx + ly) + lx + ly
              · subst h3e; rw [hpos_q2]; omega
              · rw [show s = (q * (lx + ly) + lx + ly) + (s - (q * (lx + ly) + lx + ly)) by omega,
                    altWalk_add, hside_q2, hpos_q2]
                exact lt_of_lt_of_le (hx2_int _ (by omega) (by omega)) (by omega)
  · intro s hs
    simp only [hble2r, ite_true, mNatMin_eq]
    by_cases h1 : s ≤ q * (lx + ly)
    · have hprev := hlo_q s h1
      by_cases hq0 : q = 0
      · have hs0 : s = 0 := by rw [hq0, Nat.zero_mul] at h1; omega
        subst hs0
        have hx0 := hx1_lo 0 (Nat.zero_le _)
        simp only [altWalk] at hx0 ⊢
        have hv0_eq : done + q * c + r + k = done + (c + k') := by rw [hq0, Nat.zero_mul]; omega
        rw [hv0_eq]
        exact le_trans (min_le_left _ _) hx0
      · simpa [hq0] using hprev
    · by_cases h2 : s ≤ q * (lx + ly) + lx
      · rw [show s = q * (lx + ly) + (s - q * (lx + ly)) by omega,
            altWalk_add, hside_q, hpos_q']
        exact le_trans (min_le_left _ _) (hx1_lo _ (by omega))
      · by_cases h3 : s ≤ q * (lx + ly) + lx + ly
        · rw [show s = (q * (lx + ly) + lx) + (s - (q * (lx + ly) + lx)) by omega,
              altWalk_add, hside_q1, hpos_q1]
          exact le_trans (min_le_right _ _) (hy1_lo _ (by omega))
        · rw [show s = (q * (lx + ly) + lx + ly) + (s - (q * (lx + ly) + lx + ly)) by omega,
              altWalk_add, hside_q2, hpos_q2]
          exact le_trans (min_le_left _ _) (hx2_lo _ (by omega))

private theorem foldBlocks_r_ctr {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {bigSide : Bool} {x y : MBlock}
    (hx : BlockValid τ₀ τ₁ done bigSide done x)
    (hy : BlockValid τ₀ τ₁ done (!bigSide) done y)
    (hxy : y.size < x.size)
    (hr_pos : 1 ≤ y.size % (x.size - y.size)) :
    let c := x.size - y.size
    let d := c - y.size % c
    let b := foldRBlock x y
    b.size % 2 = 1 →
      altWalk τ₀ τ₁ bigSide b.tail (done + y.size + d + b.size / 2) = b.ep ∧
      stepSide τ₀ τ₁ (flipIfOddB bigSide b.tail) b.ep = b.ep ∧
      (∀ s, 0 < s → s ≤ b.tail → altWalk τ₀ τ₁ bigSide s (done + y.size + d + b.size / 2) < done + y.size) ∧
      (∀ s ≤ b.tail, b.tailLo ≤ altWalk τ₀ τ₁ bigSide s (done + y.size + d + b.size / 2)) := by
  dsimp only [foldRBlock]
  set c := x.size - y.size
  set q := y.size / c
  set r := y.size % c
  set d := c - r
  set lx := x.ell
  set ly := y.ell
  set h := q / 2
  have hc_pos : 0 < c := by omega
  have hdiv : y.size = q * c + r := by
    have hdm := Nat.div_add_mod y.size c
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hr_lt : r < c := Nat.mod_lt y.size hc_pos
  have hd_pos : 1 ≤ d := by omega
  have ha_eq : x.size = (q + 1) * c + r := by
    have : (q + 1) * c = q * c + c := by ring
    omega
  have ⟨_, hlx_odd, hx_arc, hx_ctr⟩ := hx
  have ⟨_, hly_odd, _, hy_ctr⟩ := hy
  have hsum_even : (lx + ly) % 2 = 0 := by omega
  intro hr_odd
  have hr_ne0 : Nat.beq (r % 2) 0 = false := by rw [hr_odd]; rfl
  set k' := r / 2
  have hk'2 : 2 * k' + 1 = r := by omega
  set k := d + k'
  have hk : k < c := by omega
  have hveq : done + y.size + d + r / 2 = done + q * c + r + k := by omega
  simp only [hr_ne0, Bool.false_eq_true, ite_false]
  rw [hveq]
  cases hqodd : Nat.beq (q % 2) 1
  · -- `q = 2 * h` even: hits center of `y` after `h * (lx + ly) + lx` steps
    simp only [Bool.false_eq_true, ite_false]
    have hq2h : q = 2 * h := by
      have : q % 2 ≠ 1 := Nat.ne_of_beq_eq_false hqodd
      omega
    have hb_odd : y.size % 2 = 1 := by
      have : q * c = 2 * (h * c) := by rw [hq2h]; ring
      omega
    have hncX_h : ∀ j < h, 2 * ((q - j) * c + r + k) + 1 ≠ x.size := by
      intro j hj heq
      have : (q - j) * c + r + k = (q - j + 1) * c + k' := by
        have : (q - j + 1) * c = (q - j) * c + c := by ring
        omega
      have hmul : 2 * ((q - j + 1) * c) = 2 * (q - j + 1) * c := by ring
      have hgt : (q + 2) * c ≤ 2 * (q - j + 1) * c := Nat.mul_le_mul_right c (by omega)
      have : (q + 2) * c = (q + 1) * c + c := by ring
      omega
    have hncY_h : ∀ j < h, 2 * ((j + 1) * c - 1 - k) + 1 ≠ y.size := by
      intro j hj heq
      have h1 : (j + 1) * c - 1 - k = j * c + (r - 1 - k') := by
        have : (j + 1) * c = j * c + c := by ring
        omega
      have hlt : (2 * j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
      have : (2 * j + 1) * c = 2 * (j * c) + c := by ring
      omega
    have hbdY_h : ∀ j < h, (j + 1) * c - 1 - k < y.size := by
      intro j hj
      have : (j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
      omega
    obtain ⟨hpos_h, hlt_h, hlo_h⟩ := zigzag_walk hx hy hxy hk (Nat.div_le_self q 2) hncX_h hncY_h hbdY_h
    change altWalk τ₀ τ₁ bigSide (h * (lx + ly)) (done + q * c + r + k) = done + (q - h) * c + r + k at hpos_h
    have hh_even : (h * (lx + ly)) % 2 = 0 := by rw [Nat.mul_mod, hsum_even]; simp
    have hside_h : flipIfOddB bigSide (h * (lx + ly)) = bigSide := flipIfOddB_even bigSide hh_even
    have hix_lt : (q - h) * c + r + k < x.size := by
      have : (q - h) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hix_nc : 2 * ((q - h) * c + r + k) + 1 ≠ x.size := by
      intro heq
      have h1 : (q - h) * c + r + k = (h + 1) * c + k' := by
        have : (q - h) * c = h * c := by congr 1; omega
        have : (h + 1) * c = h * c + c := by ring
        omega
      have h2 : (q + 1) * c = (2 * h + 1) * c := by rw [hq2h]
      have h3 : 2 * ((h + 1) * c) = (2 * h + 1) * c + c := by ring
      omega
    obtain ⟨hx_end, hx_int, hx_lo⟩ := hx_arc ((q - h) * c + r + k) hix_lt hix_nc
    have hcy : done + x.size - 1 - ((q - h) * c + r + k) = done + y.size / 2 := by
      have h1 : (q - h) * c = h * c := by congr 1; omega
      have h2 : (q + 1) * c = 2 * (h * c) + c := by rw [hq2h]; ring
      have h3 : q * c = 2 * (h * c) := by rw [hq2h]; ring
      omega
    obtain ⟨hyt_ep, hyt_fix, hyt_int, hyt_lo⟩ := hy_ctr hb_odd
    have hstep_y : altWalk τ₀ τ₁ bigSide (h * (lx + ly) + lx) (done + q * c + r + k) = done + y.size / 2 := by
      rw [altWalk_add, hside_h, hpos_h,
          show done + (q - h) * c + r + k = done + ((q - h) * c + r + k) by omega, hx_end, hcy]
    have hside_y : flipIfOddB bigSide (h * (lx + ly) + lx) = !bigSide := by
      rw [← flipIfOddB_add, hside_h, flipIfOddB_odd bigSide hlx_odd]
    have htot : (h + 1) * lx + h * ly + y.tail = (h * (lx + ly) + lx) + y.tail := by ring
    refine ⟨by rw [htot, altWalk_add, hside_y, hstep_y, hyt_ep],
            by rw [htot, ← flipIfOddB_add, hside_y]; exact hyt_fix, ?_, ?_⟩
    · intro s hs1 hs2
      by_cases hlt1 : s < h * (lx + ly)
      · exact hlt_h s hs1 hlt1
      · by_cases heq1 : s = h * (lx + ly)
        · subst heq1; rw [hpos_h]
          have hh_pos : 1 ≤ h := by
            by_contra hh0; have hh_eq0 : h = 0 := by omega
            rw [hh_eq0, Nat.zero_mul] at hs1; omega
          have : (q - h) * c + c ≤ q * c := by
            rw [show (q - h) * c + c = (q - h + 1) * c by ring]
            exact Nat.mul_le_mul_right c (by omega)
          omega
        · by_cases hlt2 : s < h * (lx + ly) + lx
          · rw [show s = h * (lx + ly) + (s - h * (lx + ly)) by omega,
                altWalk_add, hside_h, hpos_h,
                show done + (q - h) * c + r + k = done + ((q - h) * c + r + k) by omega]
            exact lt_of_lt_of_le (hx_int _ (by omega) (by omega)) (by omega)
          · by_cases heq2 : s = h * (lx + ly) + lx
            · subst heq2; rw [hstep_y]; omega
            · rw [show s = (h * (lx + ly) + lx) + (s - (h * (lx + ly) + lx)) by omega,
                  altWalk_add, hside_y, hstep_y]
              exact lt_of_lt_of_le (hyt_int _ (by omega) (by omega)) (by omega)
    · intro s hs
      by_cases hle1 : s ≤ h * (lx + ly)
      · have hprev := hlo_h s hle1
        cases hh0 : Nat.beq h 0
        · have hhne : h ≠ 0 := Nat.ne_of_beq_eq_false hh0
          simp only [Bool.false_eq_true, ite_false, mNatMin_eq]
          change (if h = 0 then _ else min x.arcLo y.arcLo) ≤
            altWalk τ₀ τ₁ bigSide s (done + q * c + r + k) at hprev
          simp only [hhne, ite_false] at hprev
          omega
        · have hheq : h = 0 := Nat.eq_of_beq_eq_true hh0
          have hs0 : s = 0 := by rw [hheq, Nat.zero_mul] at hle1; omega
          subst hs0
          have hx0 := hx_lo 0 (Nat.zero_le _)
          simp only [ite_true, mNatMin_eq, altWalk] at hx0 ⊢
          rw [show done + q * c + r + k = done + ((q - h) * c + r + k) by rw [hheq, Nat.sub_zero]; omega]
          exact le_trans (min_le_left _ _) hx0
      · by_cases hle2 : s ≤ h * (lx + ly) + lx
        · rw [show s = h * (lx + ly) + (s - h * (lx + ly)) by omega,
              altWalk_add, hside_h, hpos_h,
              show done + (q - h) * c + r + k = done + ((q - h) * c + r + k) by omega]
          have hxl := hx_lo (s - h * (lx + ly)) (by omega)
          cases Nat.beq h 0
          · simp only [Bool.false_eq_true, ite_false, mNatMin_eq]; omega
          · simp only [ite_true, mNatMin_eq]; omega
        · rw [show s = (h * (lx + ly) + lx) + (s - (h * (lx + ly) + lx)) by omega,
              altWalk_add, hside_y, hstep_y]
          have htl := hyt_lo (s - (h * (lx + ly) + lx)) (by omega)
          cases Nat.beq h 0
          · simp only [Bool.false_eq_true, ite_false, mNatMin_eq]; omega
          · simp only [ite_true, mNatMin_eq]; omega
  · -- `q = 2 * h + 1` odd: hits center of `x` after `(h + 1) * (lx + ly)` steps
    simp only [ite_true]
    have hq2h1 : q = 2 * h + 1 := by
      have : q % 2 = 1 := Nat.eq_of_beq_eq_true hqodd
      omega
    have ha_odd : x.size % 2 = 1 := by
      have : (q + 1) * c = 2 * ((h + 1) * c) := by rw [hq2h1]; ring
      omega
    have hncX_h1 : ∀ j < h + 1, 2 * ((q - j) * c + r + k) + 1 ≠ x.size := by
      intro j hj heq
      have : (q - j) * c + r + k = (q - j + 1) * c + k' := by
        have : (q - j + 1) * c = (q - j) * c + c := by ring
        omega
      have hmul : 2 * ((q - j + 1) * c) = 2 * (q - j + 1) * c := by ring
      have hgt : (q + 2) * c ≤ 2 * (q - j + 1) * c := Nat.mul_le_mul_right c (by omega)
      have : (q + 2) * c = (q + 1) * c + c := by ring
      omega
    have hncY_h1 : ∀ j < h + 1, 2 * ((j + 1) * c - 1 - k) + 1 ≠ y.size := by
      intro j hj heq
      have h1 : (j + 1) * c - 1 - k = j * c + (r - 1 - k') := by
        have : (j + 1) * c = j * c + c := by ring
        omega
      have hlt : (2 * j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
      have : (2 * j + 1) * c = 2 * (j * c) + c := by ring
      omega
    have hbdY_h1 : ∀ j < h + 1, (j + 1) * c - 1 - k < y.size := by
      intro j hj
      have : (j + 1) * c ≤ q * c := Nat.mul_le_mul_right c (by omega)
      omega
    have hh1_le : h + 1 ≤ y.size / (x.size - y.size) := by change h + 1 ≤ q; omega
    obtain ⟨hpos_h1, hlt_h1, hlo_h1⟩ :=
      zigzag_walk hx hy hxy hk hh1_le hncX_h1 hncY_h1 hbdY_h1
    change altWalk τ₀ τ₁ bigSide ((h + 1) * (lx + ly)) (done + q * c + r + k) = done + (q - (h + 1)) * c + r + k at hpos_h1
    change ∀ s ≤ (h + 1) * (lx + ly), (if h + 1 = 0 then _ else min x.arcLo y.arcLo) ≤
      altWalk τ₀ τ₁ bigSide s (done + q * c + r + k) at hlo_h1
    have hh1_even : ((h + 1) * (lx + ly)) % 2 = 0 := by rw [Nat.mul_mod, hsum_even]; simp
    have hside_h1 : flipIfOddB bigSide ((h + 1) * (lx + ly)) = bigSide :=
      flipIfOddB_even bigSide hh1_even
    have hcx : done + (q - (h + 1)) * c + r + k = done + x.size / 2 := by
      have h1 : (q - (h + 1)) * c = h * c := by congr 1; omega
      have h2 : (q + 1) * c = 2 * (h * c) + 2 * c := by rw [hq2h1]; ring
      omega
    obtain ⟨hxt_ep, hxt_fix, hxt_int, hxt_lo⟩ := hx_ctr ha_odd
    rw [hcx] at hpos_h1
    refine ⟨by rw [altWalk_add, hside_h1, hpos_h1, hxt_ep],
            by rw [← flipIfOddB_add, hside_h1]; exact hxt_fix, ?_, ?_⟩
    · intro s hs1 hs2
      by_cases hlt1 : s < (h + 1) * (lx + ly)
      · exact hlt_h1 s hs1 hlt1
      · by_cases heq1 : s = (h + 1) * (lx + ly)
        · subst heq1; rw [hpos_h1]
          have h1 : (q - (h + 1)) * c + c ≤ q * c := by
            have hsub : q - (h + 1) + 1 = q - h := by omega
            rw [show (q - (h + 1)) * c + c = (q - (h + 1) + 1) * c by ring, hsub]
            exact Nat.mul_le_mul_right c (by omega)
          omega
        · rw [show s = (h + 1) * (lx + ly) + (s - (h + 1) * (lx + ly)) by omega,
              altWalk_add, hside_h1, hpos_h1]
          exact lt_of_lt_of_le (hxt_int _ (by omega) (by omega)) (by omega)
    · intro s hs
      simp only [mNatMin_eq]
      by_cases hle1 : s ≤ (h + 1) * (lx + ly)
      · have hprev := hlo_h1 s hle1
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at hprev
        omega
      · rw [show s = (h + 1) * (lx + ly) + (s - (h + 1) * (lx + ly)) by omega,
            altWalk_add, hside_h1, hpos_h1]
        have := hxt_lo (s - (h + 1) * (lx + ly)) (by omega)
        omega

private theorem foldBlocks_r_valid {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {bigSide : Bool} {x y : MBlock}
    (hx : BlockValid τ₀ τ₁ done bigSide done x)
    (hy : BlockValid τ₀ τ₁ done (!bigSide) done y)
    (hxy : y.size < x.size)
    (hr_pos : 1 ≤ y.size % (x.size - y.size)) :
    let c := x.size - y.size
    let d := c - y.size % c
    BlockValid τ₀ τ₁ (done + y.size) bigSide (done + y.size + d) (foldRBlock x y) := by
  have ⟨_, hlx_odd, _, _⟩ := hx
  have ⟨_, hly_odd, _, _⟩ := hy
  refine ⟨hr_pos, ?_, foldBlocks_r_arcs hx hy hxy, foldBlocks_r_ctr hx hy hxy hr_pos⟩
  dsimp only [foldRBlock]
  set c := x.size - y.size
  set q := y.size / c
  have h1 : (q + 1) * x.ell + q * y.ell + x.ell + y.ell = (q + 1) * (x.ell + y.ell) + x.ell := by ring
  have hev : (x.ell + y.ell) % 2 = 0 := by omega
  rw [h1, Nat.add_mod, Nat.mul_mod, hev]; simpa using hlx_odd

/-- **Euclidean Fold Soundness**: folding `big` (`x`) over `small` (`y`, `y.size < x.size`) at
`done` produces valid blocks covering `[done + y.size, done + x.size)` relative to `done + y.size`. -/
theorem foldBlocks_valid {τ₀ τ₁ : ℕ → ℕ} {done : ℕ} {bigSide : Bool} {x y : MBlock}
    (hx : BlockValid τ₀ τ₁ done bigSide done x)
    (hy : BlockValid τ₀ τ₁ done (!bigSide) done y)
    (hxy : y.size < x.size) :
    FrontValid τ₀ τ₁ (done + y.size) bigSide (done + y.size) (foldBlocks x y) (done + x.size) := by
  rw [foldBlocks_eq]
  set c := x.size - y.size
  set r := y.size % c
  have hc_pos : 0 < c := by omega
  have hr_lt : r < c := Nat.mod_lt y.size hc_pos
  have hd_valid := foldBlocks_d_valid hx hy hxy
  have hdsz : (foldDBlock x y).size = c - r := rfl
  have hrsz : (foldRBlock x y).size = r := rfl
  cases hr0 : Nat.beq r 0
  · simp only [Bool.false_eq_true, ite_false]
    have hr_pos : 1 ≤ r := by
      have : r ≠ 0 := Nat.ne_of_beq_eq_false hr0
      omega
    refine ⟨hd_valid, ?_, ?_⟩
    · rw [hdsz]
      exact foldBlocks_r_valid hx hy hxy hr_pos
    · show done + y.size + (foldDBlock x y).size + (foldRBlock x y).size = done + x.size
      rw [hdsz, hrsz]; omega
  · simp only [ite_true]
    have hr_eq : r = 0 := Nat.eq_of_beq_eq_true hr0
    refine ⟨hd_valid, ?_⟩
    show done + y.size + (foldDBlock x y).size = done + x.size
    rw [hdsz]; omega

/-! ### Equal-Step Path & Loop Theorems -/

/-- **Equal-Step Path Theorem**: when two equal odd blocks `x` (`false`) and `y` (`true`) meet at
`[done, done + n)`, the center `c = done + n / 2` lies on a path of `E = x.tail + y.tail` edges
connecting `x.ep` to `y.ep`, which forms ONE exact `(τ₀ ∘ τ₁)`-cycle of exact minimal period `E + 1`,
with unique maximum `c` and all vertices `≥ min x.tailLo y.tailLo`. -/
theorem equal_step_path {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    {done n : ℕ} {x y : MBlock}
    (hx : BlockValid τ₀ τ₁ done false done x)
    (hy : BlockValid τ₀ τ₁ done true done y)
    (hszx : x.size = n) (hszy : y.size = n) (hodd : n % 2 = 1) :
    let c := done + n / 2
    let E := x.tail + y.tail
    let xSide := flipIfOddB false x.tail
    let ySide := flipIfOddB true y.tail
    let g := compPerm h₀ h₁
    -- 1. Direct alternating path from `x.ep` to `y.ep` of length `E`
    stepSide τ₀ τ₁ xSide x.ep = x.ep ∧
    stepSide τ₀ τ₁ ySide y.ep = y.ep ∧
    altWalk τ₀ τ₁ (!xSide) E x.ep = y.ep ∧
    altWalk τ₀ τ₁ (!xSide) x.tail x.ep = c ∧
    (∀ j ≤ E, altWalk τ₀ τ₁ (!xSide) j x.ep ≤ c) ∧
    (∀ j ≤ E, j ≠ x.tail → altWalk τ₀ τ₁ (!xSide) j x.ep < done) ∧
    -- 2. Exact `(τ₀ ∘ τ₁)`-cycle of minimal period `E + 1` with unique max `c`
    (τ₀ ∘ τ₁)^[E + 1] c = c ∧
    (∀ j, 0 < j → j < E + 1 → (τ₀ ∘ τ₁)^[j] c < done) ∧
    (∀ z : ℤ, (g ^ z) c ≤ c) ∧
    (∀ z : ℤ, min x.tailLo y.tailLo ≤ (g ^ z) c) ∧
    (∃ z : ℤ, (g ^ z) c = x.ep) ∧
    (∃ z : ℤ, (g ^ z) c = y.ep) ∧
    -- 3. The `g`-orbit of `c` is closed under both `τ₀` and `τ₁`
    (∀ z : ℤ, ∃ z' : ℤ, (g ^ z') c = τ₀ ((g ^ z) c)) ∧
    (∀ z : ℤ, ∃ z' : ℤ, (g ^ z') c = τ₁ ((g ^ z) c)) := by
  set c := done + n / 2
  set E := x.tail + y.tail
  set xSide := flipIfOddB false x.tail
  set ySide := flipIfOddB true y.tail
  set g := compPerm h₀ h₁
  obtain ⟨hxt_ep, hxt_fix, hxt_int, hxt_lo⟩ := hx.2.2.2 (by rw [hszx]; exact hodd)
  obtain ⟨hyt_ep, hyt_fix, hyt_int, hyt_lo⟩ := hy.2.2.2 (by rw [hszy]; exact hodd)
  rw [hszx] at hxt_ep hxt_int hxt_lo
  rw [hszy] at hyt_ep hyt_int hyt_lo
  -- Path from `x.ep` to `c` in `x.tail` steps, then `c` to `y.ep` in `y.tail` steps
  have hrev_x : ∀ j ≤ x.tail, altWalk τ₀ τ₁ (!xSide) j x.ep = altWalk τ₀ τ₁ false (x.tail - j) c := by
    intro j hj
    rw [← hxt_ep, show (!xSide) = flipIfOddB false (x.tail + 1) by
      change (!flipIfOddB false x.tail) = _; rw [flipIfOddB_succ]]
    exact altWalk_rev_sub h₀ h₁ false x.tail j hj c
  have hpath_c : altWalk τ₀ τ₁ (!xSide) x.tail x.ep = c := by
    rw [hrev_x x.tail (le_refl _)]; simp [altWalk]
  have hside_at_c : flipIfOddB (!xSide) x.tail = true := by
    rw [flipIfOddB_not, show xSide = flipIfOddB false x.tail from rfl, flipIfOddB_add]
    rw [flipIfOddB_even false (by omega)]; rfl
  have hpath_right : ∀ j ≤ y.tail, altWalk τ₀ τ₁ (!xSide) (x.tail + j) x.ep = altWalk τ₀ τ₁ true j c := by
    intro j _
    rw [altWalk_add, hside_at_c, hpath_c]
  have hpath_y : altWalk τ₀ τ₁ (!xSide) E x.ep = y.ep := by
    rw [hpath_right y.tail (le_refl _), hyt_ep]
  have hpath_lt : ∀ j ≤ E, j ≠ x.tail → altWalk τ₀ τ₁ (!xSide) j x.ep < done := by
    intro j hj hne
    by_cases hle : j ≤ x.tail
    · rw [hrev_x j hle]; exact hxt_int (x.tail - j) (by omega) (by omega)
    · rw [show j = x.tail + (j - x.tail) by omega, hpath_right (j - x.tail) (by omega)]
      exact hyt_int (j - x.tail) (by omega) (by omega)
  have hpath_le_c : ∀ j ≤ E, altWalk τ₀ τ₁ (!xSide) j x.ep ≤ c := by
    intro j hj
    by_cases heq : j = x.tail
    · subst heq; rw [hpath_c]
    · exact le_of_lt (lt_of_lt_of_le (hpath_lt j hj heq) (by omega))
  -- Now trace `altWalk τ₀ τ₁ true k c` for `k ≤ 2 * (E + 1)`!
  -- 0 .. y.tail: `altWalk true k c`
  -- y.tail + 1 .. y.tail + 1 + y.tail: bounces off `y.ep`, retraces to `c` at `2*y.tail + 1`!
  -- 2*y.tail + 1 .. 2*y.tail + 1 + x.tail: goes `c → x.ep` via `altWalk false`!
  -- 2*y.tail + 1 + x.tail + 1 .. 2*(E + 1): bounces off `x.ep`, retraces back to `c`!
  have hloop_step : ∀ k ≤ 2 * (E + 1),
      altWalk τ₀ τ₁ true k c =
        if k ≤ y.tail then altWalk τ₀ τ₁ true k c
        else if k ≤ 2 * y.tail + 1 then altWalk τ₀ τ₁ true (2 * y.tail + 1 - k) c
        else if k ≤ 2 * y.tail + 1 + x.tail then altWalk τ₀ τ₁ false (k - (2 * y.tail + 1)) c
        else altWalk τ₀ τ₁ false (2 * (E + 1) - k) c := by
    intro k hk
    split_ifs with h1 h2 h3
    · rfl
    · have := altWalk_bounce h₀ h₁ hyt_ep hyt_fix (k - (y.tail + 1)) (by omega)
      rw [show y.tail + 1 + (k - (y.tail + 1)) = k by omega,
          show y.tail - (k - (y.tail + 1)) = 2 * y.tail + 1 - k by omega] at this
      exact this
    · have h2y1 : altWalk τ₀ τ₁ true (2 * y.tail + 1) c = c := by
        have := altWalk_bounce h₀ h₁ hyt_ep hyt_fix y.tail (le_refl _)
        rw [show y.tail + 1 + y.tail = 2 * y.tail + 1 by omega, Nat.sub_self] at this
        exact this
      have hside_2y1 : flipIfOddB true (2 * y.tail + 1) = false := by
        rw [flipIfOddB_odd true (by omega)]; rfl
      conv_lhs =>
        rw [show k = (2 * y.tail + 1) + (k - (2 * y.tail + 1)) by omega,
            altWalk_add, hside_2y1, h2y1]
    · have h2y1 : altWalk τ₀ τ₁ true (2 * y.tail + 1) c = c := by
        have := altWalk_bounce h₀ h₁ hyt_ep hyt_fix y.tail (le_refl _)
        rw [show y.tail + 1 + y.tail = 2 * y.tail + 1 by omega, Nat.sub_self] at this
        exact this
      have hside_2y1 : flipIfOddB true (2 * y.tail + 1) = false := by
        rw [flipIfOddB_odd true (by omega)]; rfl
      rw [show k = (2 * y.tail + 1) + (x.tail + 1 + (k - (2 * y.tail + 1 + x.tail + 1))) by omega,
          altWalk_add, hside_2y1, h2y1,
          altWalk_bounce h₀ h₁ hxt_ep hxt_fix (k - (2 * y.tail + 1 + x.tail + 1)) (by omega)]
      congr 1; omega
  have hper : (τ₀ ∘ τ₁)^[E + 1] c = c := by
    rw [← altWalk_even_true, hloop_step (2 * (E + 1)) (le_refl _)]
    split_ifs <;> try omega
    simp [altWalk]
  have hstrict : ∀ j, 0 < j → j < E + 1 → (τ₀ ∘ τ₁)^[j] c < done := by
    intro j hj1 hj2
    rw [← altWalk_even_true, hloop_step (2 * j) (by omega)]
    split_ifs with h1 h2 h3
    · exact hyt_int (2 * j) (by omega) h1
    · exact hyt_int (2 * y.tail + 1 - 2 * j) (by omega) (by omega)
    · exact hxt_int (2 * j - (2 * y.tail + 1)) (by omega) (by omega)
    · exact hxt_int (2 * (E + 1) - 2 * j) (by omega) (by omega)
  have hlo_all : ∀ j ≤ E + 1, min x.tailLo y.tailLo ≤ (τ₀ ∘ τ₁)^[j] c := by
    intro j hj
    rw [← altWalk_even_true, hloop_step (2 * j) (by omega)]
    split_ifs with h1 h2 h3
    · exact le_trans (min_le_right _ _) (hyt_lo (2 * j) h1)
    · exact le_trans (min_le_right _ _) (hyt_lo _ (by omega))
    · exact le_trans (min_le_left _ _) (hxt_lo _ (by omega))
    · exact le_trans (min_le_left _ _) (hxt_lo _ (by omega))
  -- Reduce any `z : ℤ` to `r ∈ [0, E + 1)` via periodicity `g^(E + 1) c = c`
  have hz_red : ∀ z : ℤ, ∃ j < E + 1, (g ^ z) c = (τ₀ ∘ τ₁)^[j] c := by
    intro z
    set P : ℤ := ((E + 1 : ℕ) : ℤ)
    have hP_pos : 0 < P := by positivity
    let r := z % P
    let q := z / P
    have hr_nn : 0 ≤ r := Int.emod_nonneg z (ne_of_gt hP_pos)
    have hr_lt : r < P := Int.emod_lt_of_pos z hP_pos
    have hdiv : P * q + r = z := Int.mul_ediv_add_emod z P
    have hgP : (g ^ P) c = c := by
      show (compPerm h₀ h₁ ^ ((E + 1 : ℕ) : ℤ)) c = c
      rw [zpow_natCast, compPerm_pow_apply]; exact hper
    have hgPq : (g ^ (P * q)) c = c := by
      rw [zpow_mul]
      induction q using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hgP]
      | pred k ih =>
        have : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
        rw [this, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        apply (g ^ P).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id, hgP]
    refine ⟨r.toNat, by omega, ?_⟩
    rw [← hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, hgPq]
    conv_lhs => rw [← Int.toNat_of_nonneg hr_nn]
    rw [zpow_natCast, compPerm_pow_apply]
  have hmax_z : ∀ z : ℤ, (g ^ z) c ≤ c := by
    intro z
    obtain ⟨j, hj, heq⟩ := hz_red z
    rw [heq]
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp
    · exact le_of_lt (lt_of_lt_of_le (hstrict j hpos hj) (by omega))
  have hmin_z : ∀ z : ℤ, min x.tailLo y.tailLo ≤ (g ^ z) c := by
    intro z
    obtain ⟨j, hj, heq⟩ := hz_red z
    rw [heq]; exact hlo_all j (le_of_lt hj)
  -- `τ₀ c` lies in the `g`-orbit of `c` (it's at `altWalk false 1 c`, which is `step 2*y.tail + 2`, EVEN!)
  have htau0_c : (τ₀ ∘ τ₁)^[y.tail + 1] c = τ₀ c := by
    rw [← altWalk_even_true, hloop_step (2 * (y.tail + 1)) (by omega)]
    have h2 : ¬ 2 * (y.tail + 1) ≤ y.tail := by omega
    have h3 : ¬ 2 * (y.tail + 1) ≤ 2 * y.tail + 1 := by omega
    simp only [h2, h3, ite_false]
    split_ifs with h4
    · have : 2 * (y.tail + 1) - (2 * y.tail + 1) = 1 := by omega
      rw [this]; rfl
    · have hxt0 : x.tail = 0 := by omega
      have h0 : 2 * (E + 1) - 2 * (y.tail + 1) = 0 := by omega
      rw [h0]
      simp only [altWalk]
      have hcx : c = x.ep := by simpa [c, hxt0, altWalk] using hxt_ep
      rw [hcx]
      simpa [xSide, hxt0, flipIfOddB_zero, stepSide] using hxt_fix.symm
  have htau0_orb : ∀ z : ℤ, ∃ z' : ℤ, (g ^ z') c = τ₀ ((g ^ z) c) := by
    intro z
    refine ⟨-z + ((y.tail + 1 : ℕ) : ℤ), ?_⟩
    rw [tau0_conj_compPerm_zpow h₀ h₁, zpow_add, Equiv.Perm.mul_apply, zpow_natCast,
        compPerm_pow_apply, htau0_c]
  have htau1_orb : ∀ z : ℤ, ∃ z' : ℤ, (g ^ z') c = τ₁ ((g ^ z) c) := by
    intro z
    obtain ⟨z', hz'⟩ := htau0_orb (z + 1)
    refine ⟨z', ?_⟩
    rw [hz']
    have : (g ^ (z + 1)) c = τ₀ (τ₁ ((g ^ z) c)) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
    rw [this, h₀]
  have hxep_orb : ∃ z : ℤ, (g ^ z) c = x.ep := by
    rcases altWalk_zpow_or_tau0 h₀ h₁ false x.tail c with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨z, hz.trans hxt_ep⟩
    · obtain ⟨z', hz'⟩ := htau0_orb 0
      simp only [zpow_zero, Equiv.Perm.coe_one, id] at hz'
      refine ⟨z + z', ?_⟩
      rw [zpow_add, Equiv.Perm.mul_apply, hz', hz, hxt_ep]
  have hyep_orb : ∃ z : ℤ, (g ^ z) c = y.ep := by
    rcases altWalk_zpow_or_tau0 h₀ h₁ true y.tail c with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨z, hz.trans hyt_ep⟩
    · obtain ⟨z', hz'⟩ := htau0_orb 0
      simp only [zpow_zero, Equiv.Perm.coe_one, id] at hz'
      refine ⟨z + z', ?_⟩
      rw [zpow_add, Equiv.Perm.mul_apply, hz', hz, hyt_ep]
  exact ⟨hxt_fix, hyt_fix, hpath_y, hpath_c, hpath_le_c, hpath_lt,
         hper, hstrict, hmax_z, hmin_z, hxep_orb, hyep_orb, htau0_orb, htau1_orb⟩

/-- **Equal-Step Loop Theorem**: when two equal blocks `x` (`false`) and `y` (`true`) of size `n ≥ 2`
meet at `[done, done + n)`, each index `i < n / 2` pairs `u = done + i` and `v = done + n - 1 - i`
into TWO disjoint `(τ₀ ∘ τ₁)`-cycles of exact minimal period `P = (x.ell + y.ell) / 2` with unique
maxima `u` and `v`, all vertices `≥ min x.arcLo y.arcLo`, and their union is closed under `τ₀, τ₁`. -/
theorem equal_step_loop {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    {done n : ℕ} {x y : MBlock}
    (hx : BlockValid τ₀ τ₁ done false done x)
    (hy : BlockValid τ₀ τ₁ done true done y)
    (hszx : x.size = n) (hszy : y.size = n)
    {i : ℕ} (hi : i < n / 2) :
    let u := done + i
    let v := done + n - 1 - i
    let P := (x.ell + y.ell) / 2
    let g := compPerm h₀ h₁
    0 < P ∧
    -- Cycle of `u` (unique max `u`)
    (τ₀ ∘ τ₁)^[P] u = u ∧
    (∀ j, 0 < j → j < P → (τ₀ ∘ τ₁)^[j] u < done) ∧
    (∀ z : ℤ, (g ^ z) u ≤ u) ∧
    (∀ z : ℤ, min x.arcLo y.arcLo ≤ (g ^ z) u) ∧
    -- Cycle of `v` (unique max `v`)
    (τ₀ ∘ τ₁)^[P] v = v ∧
    (∀ j, 0 < j → j < P → (τ₀ ∘ τ₁)^[j] v < done) ∧
    (∀ z : ℤ, (g ^ z) v ≤ v) ∧
    (∀ z : ℤ, min x.arcLo y.arcLo ≤ (g ^ z) v) ∧
    -- `τ₀` and `τ₁` swap the `g`-orbits of `u` and `v`
    (∀ z : ℤ, ∃ z' : ℤ, (g ^ z') v = τ₀ ((g ^ z) u)) ∧
    (∀ z : ℤ, ∃ z' : ℤ, (g ^ z') u = τ₀ ((g ^ z) v)) := by
  set u := done + i
  set v := done + n - 1 - i
  set P := (x.ell + y.ell) / 2
  set g := compPerm h₀ h₁
  have hlx_odd : x.ell % 2 = 1 := hx.2.1
  have hly_odd : y.ell % 2 = 1 := hy.2.1
  have h2P : 2 * P = x.ell + y.ell := by omega
  have hP_pos : 0 < P := by omega
  have hiu_lt : i < x.size := by omega
  have hiu_nc : 2 * i + 1 ≠ x.size := by omega
  have hiv_lt : n - 1 - i < y.size := by omega
  have hiv_nc : 2 * (n - 1 - i) + 1 ≠ y.size := by omega
  obtain ⟨hx_end, hx_int, hx_lo⟩ := hx.2.2.1 i hiu_lt hiu_nc
  obtain ⟨hy_end, hy_int, hy_lo⟩ := hy.2.2.1 (n - 1 - i) hiv_lt hiv_nc
  have hv_eq : done + (n - 1 - i) = v := by omega
  rw [hszx] at hx_end
  rw [hszy, hv_eq, show done + n - 1 - (n - 1 - i) = u by omega] at hy_end
  rw [hv_eq] at hy_int hy_lo
  -- Walk from `u` starting with `false`: `0 → u`, `x.ell → v`, `x.ell + y.ell → u`
  have hwalk_u : ∀ k ≤ 2 * P,
      altWalk τ₀ τ₁ false k u =
        if k ≤ x.ell then altWalk τ₀ τ₁ false k u
        else altWalk τ₀ τ₁ true (k - x.ell) v := by
    intro k hk
    split_ifs with h1
    · rfl
    · conv_lhs =>
        rw [show k = x.ell + (k - x.ell) by omega, altWalk_add,
            flipIfOddB_odd false hlx_odd, hx_end]
      rfl
  have hinv_per_u : (τ₁ ∘ τ₀)^[P] u = u := by
    rw [← altWalk_even_false, hwalk_u (2 * P) (le_refl _)]
    have hnot : ¬ 2 * P ≤ x.ell := by omega
    simp only [hnot, ite_false, show 2 * P - x.ell = y.ell by omega, hy_end]
  have hper_u : (τ₀ ∘ τ₁)^[P] u = u := by
    rw [← compPerm_pow_apply h₀ h₁]
    change (g ^ P) u = u
    apply (g⁻¹ ^ P).injective
    rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel,
        Equiv.Perm.coe_one, id, ← inv_pow, compPerm_inv_pow_apply, hinv_per_u]
  have hinv_strict_u : ∀ j, 0 < j → j < P → (τ₁ ∘ τ₀)^[j] u < done := by
    intro j hj1 hj2
    rw [← altWalk_even_false, hwalk_u (2 * j) (by omega)]
    split_ifs with h1
    · exact hx_int (2 * j) (by omega) (by omega)
    · exact hy_int (2 * j - x.ell) (by omega) (by omega)
  have hstrict_u : ∀ j, 0 < j → j < P → (τ₀ ∘ τ₁)^[j] u < done := by
    intro j hj1 hj2
    have h1 : (τ₀ ∘ τ₁)^[j] u = (τ₁ ∘ τ₀)^[P - j] u := by
      rw [← compPerm_pow_apply h₀ h₁, ← compPerm_inv_pow_apply h₀ h₁]
      change (g ^ j) u = (g⁻¹ ^ (P - j)) u
      apply (g ^ (P - j)).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show P - j + j = P by omega,
          compPerm_pow_apply, hper_u, ← Equiv.Perm.mul_apply, inv_pow,
          mul_inv_cancel, Equiv.Perm.coe_one, id]
    rw [h1]; exact hinv_strict_u (P - j) (by omega) (by omega)
  have hlo_u_inv : ∀ j < P, min x.arcLo y.arcLo ≤ (τ₁ ∘ τ₀)^[j] u := by
    intro j hj
    rw [← altWalk_even_false, hwalk_u (2 * j) (by omega)]
    split_ifs with h1
    · exact le_trans (min_le_left _ _) (hx_lo (2 * j) h1)
    · exact le_trans (min_le_right _ _) (hy_lo (2 * j - x.ell) (by omega))
  -- Walk from `v` starting with `true`: `0 → v`, `y.ell → u`, `y.ell + x.ell → v`
  have hwalk_v : ∀ k ≤ 2 * P,
      altWalk τ₀ τ₁ true k v =
        if k ≤ y.ell then altWalk τ₀ τ₁ true k v
        else altWalk τ₀ τ₁ false (k - y.ell) u := by
    intro k hk
    split_ifs with h1
    · rfl
    · conv_lhs =>
        rw [show k = y.ell + (k - y.ell) by omega, altWalk_add,
            flipIfOddB_odd true hly_odd, hy_end]
      rfl
  have hper_v : (τ₀ ∘ τ₁)^[P] v = v := by
    rw [← altWalk_even_true, hwalk_v (2 * P) (le_refl _)]
    have hnot : ¬ 2 * P ≤ y.ell := by omega
    simp only [hnot, ite_false, show 2 * P - y.ell = x.ell by omega]
    exact hx_end
  have hstrict_v : ∀ j, 0 < j → j < P → (τ₀ ∘ τ₁)^[j] v < done := by
    intro j hj1 hj2
    rw [← altWalk_even_true, hwalk_v (2 * j) (by omega)]
    split_ifs with h1
    · exact hy_int (2 * j) (by omega) (by omega)
    · exact hx_int (2 * j - y.ell) (by omega) (by omega)
  have hlo_v : ∀ j < P, min x.arcLo y.arcLo ≤ (τ₀ ∘ τ₁)^[j] v := by
    intro j hj
    rw [← altWalk_even_true, hwalk_v (2 * j) (by omega)]
    split_ifs with h1
    · exact le_trans (min_le_right _ _) (hy_lo (2 * j) h1)
    · exact le_trans (min_le_left _ _) (hx_lo (2 * j - y.ell) (by omega))
  -- Generic `z`-reduction for periodic points of period `P`
  have hz_red : ∀ w, (τ₀ ∘ τ₁)^[P] w = w → ∀ z : ℤ, ∃ j < P, (g ^ z) w = (τ₀ ∘ τ₁)^[j] w := by
    intro w hpw z
    set PZ : ℤ := (P : ℤ)
    have hPZ : 0 < PZ := by positivity
    let rem := z % PZ
    let quo := z / PZ
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (ne_of_gt hPZ)
    have hrem_lt : rem < PZ := Int.emod_lt_of_pos z hPZ
    have hdiv : PZ * quo + rem = z := Int.mul_ediv_add_emod z PZ
    have hgP : (g ^ PZ) w = w := by
      show (g ^ (P : ℤ)) w = w; rw [zpow_natCast, compPerm_pow_apply]; exact hpw
    have hgPq : (g ^ (PZ * quo)) w = w := by
      rw [zpow_mul]
      induction quo using Int.induction_on with
      | zero => simp
      | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hgP]
      | pred k ih =>
        have : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
        rw [this, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        apply (g ^ PZ).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id, hgP]
    refine ⟨rem.toNat, by omega, ?_⟩
    rw [← hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, hgPq]
    conv_lhs => rw [← Int.toNat_of_nonneg hrem_nn]
    rw [zpow_natCast, compPerm_pow_apply]
  have hmax_u : ∀ z : ℤ, (g ^ z) u ≤ u := by
    intro z; obtain ⟨j, hj, heq⟩ := hz_red u hper_u z; rw [heq]
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · simp
    · exact le_of_lt (lt_of_lt_of_le (hstrict_u j hp hj) (by omega))
  have hmin_u : ∀ z : ℤ, min x.arcLo y.arcLo ≤ (g ^ z) u := by
    intro z; obtain ⟨j, hj, heq⟩ := hz_red u hper_u z; rw [heq]
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · simpa using hlo_u_inv 0 hP_pos
    · have h1 : (τ₀ ∘ τ₁)^[j] u = (τ₁ ∘ τ₀)^[P - j] u := by
        rw [← compPerm_pow_apply h₀ h₁, ← compPerm_inv_pow_apply h₀ h₁]
        change (g ^ j) u = (g⁻¹ ^ (P - j)) u
        apply (g ^ (P - j)).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show P - j + j = P by omega,
            compPerm_pow_apply, hper_u, ← Equiv.Perm.mul_apply, inv_pow,
            mul_inv_cancel, Equiv.Perm.coe_one, id]
      rw [h1]; exact hlo_u_inv (P - j) (by omega)
  have hmax_v : ∀ z : ℤ, (g ^ z) v ≤ v := by
    intro z; obtain ⟨j, hj, heq⟩ := hz_red v hper_v z; rw [heq]
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · simp
    · exact le_of_lt (lt_of_lt_of_le (hstrict_v j hp hj) (by omega))
  have hmin_v : ∀ z : ℤ, min x.arcLo y.arcLo ≤ (g ^ z) v := by
    intro z; obtain ⟨j, hj, heq⟩ := hz_red v hper_v z; rw [heq]; exact hlo_v j hj
  -- `τ₀ u` lies in the `g`-orbit of `v`: `altWalk false x.ell u = v` with `x.ell = 2*r + 1`!
  have htau0_u : ∃ z₀ : ℤ, (g ^ z₀) v = τ₀ u := by
    set r := x.ell / 2
    have hr : x.ell = 2 * r + 1 := by omega
    have h1 : altWalk τ₀ τ₁ true (2 * r) (τ₀ u) = v := by
      have := hx_end
      rw [hr, altWalk] at this
      simpa [stepSide] using this
    rw [altWalk_even_true, ← compPerm_pow_apply h₀ h₁, ← zpow_natCast] at h1
    refine ⟨-(r : ℤ), ?_⟩
    rw [← h1, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
  obtain ⟨z₀, hz₀⟩ := htau0_u
  have hswap_uv : ∀ z : ℤ, ∃ z' : ℤ, (g ^ z') v = τ₀ ((g ^ z) u) := by
    intro z
    refine ⟨-z + z₀, ?_⟩
    rw [tau0_conj_compPerm_zpow h₀ h₁, zpow_add, Equiv.Perm.mul_apply, hz₀]
  have hswap_vu : ∀ z : ℤ, ∃ z' : ℤ, (g ^ z') u = τ₀ ((g ^ z) v) := by
    intro z
    refine ⟨-z + z₀, ?_⟩
    have htv : τ₀ v = (g ^ z₀) u := by
      have hdirect : (g ^ (-z₀)) (τ₀ v) = u := by
        rw [← tau0_conj_compPerm_zpow h₀ h₁, hz₀, h₀]
      have h4 := congrArg (g ^ z₀) hdirect
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id] at h4
      exact h4
    rw [tau0_conj_compPerm_zpow h₀ h₁, htv, ← Equiv.Perm.mul_apply, ← zpow_add]
  exact ⟨hP_pos, hper_u, hstrict_u, hmax_u, hmin_u, hper_v, hstrict_v, hmax_v, hmin_v,
         hswap_uv, hswap_vu⟩

/-! ### Mode 1 Soundness: Gate-Partner Finder (`GateInv`, `checkGateChain_sound`) -/

/-- An odd-length closed alternating walk `altWalk side (2*t + 1) v = v` fixes its midpoint. -/
theorem altWalk_odd_fix {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) :
    ∀ t (side : Bool) (v : ℕ),
      altWalk τ₀ τ₁ side (2 * t + 1) v = v →
      stepSide τ₀ τ₁ (flipIfOddB side t) (altWalk τ₀ τ₁ side t v) = altWalk τ₀ τ₁ side t v := by
  intro t
  induction t with
  | zero => intro side v h; simpa [altWalk, flipIfOddB_zero] using h
  | succ t ih =>
    intro side v h
    have hstep : altWalk τ₀ τ₁ (!side) (2 * t + 1) (stepSide τ₀ τ₁ side v) =
        stepSide τ₀ τ₁ side v := by
      have h1 : altWalk τ₀ τ₁ side (2 * (t + 1) + 1) v =
          stepSide τ₀ τ₁ side (altWalk τ₀ τ₁ (!side) (2 * t + 1) (stepSide τ₀ τ₁ side v)) := by
        rw [show 2 * (t + 1) + 1 = (2 * t + 2) + 1 by omega, altWalk_succ_right,
            flipIfOddB_even side (by omega)]
        rfl
      rw [h1] at h
      have := congrArg (stepSide τ₀ τ₁ side) h
      rwa [stepSide_involutive h₀ h₁] at this
    have := ih (!side) (stepSide τ₀ τ₁ side v) hstep
    simpa [altWalk, flipIfOddB_not, flipIfOddB_succ] using this

/-- If `gIdx` is fixed by `gSide` and no vertex in its `altWalk` orbit is fixed by `compPerm^r` for
`0 < r < edges + 1`, then all `edges + 1` vertices `altWalk (!gSide) j gIdx` (`0 ≤ j ≤ edges`)
are pairwise distinct. -/
private theorem altWalk_path_inj {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    {gIdx edges : ℕ} {gSide : Bool}
    (hg_fix : stepSide τ₀ τ₁ gSide gIdx = gIdx)
    (hmin : ∀ r, 0 < r → r < edges + 1 → ∀ j ≤ edges,
      (compPerm h₀ h₁ ^ (r : ℤ)) (altWalk τ₀ τ₁ (!gSide) j gIdx) ≠
        altWalk τ₀ τ₁ (!gSide) j gIdx) :
    ∀ i j, i < j → j ≤ edges →
      altWalk τ₀ τ₁ (!gSide) i gIdx ≠ altWalk τ₀ τ₁ (!gSide) j gIdx := by
  intro i j hij hj heq
  have hd : altWalk τ₀ τ₁ (flipIfOddB (!gSide) i) (j - i) (altWalk τ₀ τ₁ (!gSide) i gIdx) =
      altWalk τ₀ τ₁ (!gSide) i gIdx := by
    rw [← altWalk_add, show i + (j - i) = j by omega, heq]
  rcases Nat.even_or_odd (j - i) with ⟨r, hr⟩ | ⟨t, ht⟩
  · have hr2 : j - i = 2 * r := by omega
    rw [hr2] at hd
    have hno := hmin r (by omega) (by omega) i (by omega)
    cases hside : flipIfOddB (!gSide) i
    · rw [hside, altWalk_even_false] at hd
      apply hno
      have h1 : (compPerm h₀ h₁ ^ (-(r : ℤ))) (altWalk τ₀ τ₁ (!gSide) i gIdx) =
          altWalk τ₀ τ₁ (!gSide) i gIdx := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, compPerm_inv_pow_apply]; exact hd
      have h2 := congrArg (compPerm h₀ h₁ ^ (r : ℤ)) h1
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
          Equiv.Perm.coe_one, id] at h2
      exact h2.symm
    · rw [hside, altWalk_even_true] at hd
      rw [zpow_natCast, compPerm_pow_apply] at hno
      exact hno hd
  · rw [ht] at hd
    have hfix_mid := altWalk_odd_fix h₀ h₁ t (flipIfOddB (!gSide) i) (altWalk τ₀ τ₁ (!gSide) i gIdx) hd
    rw [← altWalk_add, flipIfOddB_add] at hfix_mid
    set k := i + t
    have hk_lt : k < edges := by omega
    have hbounce := altWalk_bounce h₀ h₁ (rfl : altWalk τ₀ τ₁ (!gSide) k gIdx = _) hfix_mid k (le_refl k)
    rw [Nat.sub_self, show altWalk τ₀ τ₁ (!gSide) 0 gIdx = gIdx from rfl] at hbounce
    have h2k2 : altWalk τ₀ τ₁ (!gSide) (2 * (k + 1)) gIdx = gIdx := by
      rw [show 2 * (k + 1) = (k + 1 + k) + 1 by omega, altWalk_succ_right, hbounce,
          flipIfOddB_odd (!gSide) (by omega), Bool.not_not, hg_fix]
    have hno := hmin (k + 1) (by omega) (by omega) 0 (Nat.zero_le _)
    simp only [altWalk] at hno
    cases gSide
    · simp only [Bool.not_false] at h2k2
      rw [altWalk_even_true] at h2k2
      rw [zpow_natCast, compPerm_pow_apply] at hno
      exact hno h2k2
    · simp only [Bool.not_true] at h2k2
      rw [altWalk_even_false] at h2k2
      apply hno
      have h1 : (compPerm h₀ h₁ ^ (-((k + 1 : ℕ) : ℤ))) gIdx = gIdx := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, compPerm_inv_pow_apply]; exact h2k2
      have h2 := congrArg (compPerm h₀ h₁ ^ ((k + 1 : ℕ) : ℤ)) h1
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
          Equiv.Perm.coe_one, id] at h2
      exact h2.symm

/-- Exact path certificate proved once `GateState.found = some (ep, epSide, edges, maxV)`. -/
def GateFoundProp (τ₀ τ₁ : ℕ → ℕ) (gIdx : ℕ) (gSide : Bool)
    (res : ℕ × Bool × ℕ × ℕ) : Prop :=
  let (ep, epSide, edges, maxV) := res
  stepSide τ₀ τ₁ gSide gIdx = gIdx ∧
  stepSide τ₀ τ₁ epSide ep = ep ∧
  altWalk τ₀ τ₁ (!gSide) edges gIdx = ep ∧
  (∀ j ≤ edges, altWalk τ₀ τ₁ (!gSide) j gIdx ≤ maxV) ∧
  (∃ k ≤ edges, altWalk τ₀ τ₁ (!gSide) k gIdx = maxV ∧
    ∀ j ≤ edges, j ≠ k → altWalk τ₀ τ₁ (!gSide) j gIdx < maxV) ∧
  (∀ i j, i < j → j ≤ edges →
    altWalk τ₀ τ₁ (!gSide) i gIdx ≠ altWalk τ₀ τ₁ (!gSide) j gIdx)

/-- Invariant preserved by `gateStep`. -/
def GateInv (τ₀ τ₁ : ℕ → ℕ) (k0 k1 : StreamKind) (gIdx : ℕ) (gSide : Bool)
    (st : GateState) : Prop :=
  FrontValid τ₀ τ₁ st.done false st.done st.f0 st.pos0 ∧
  FrontValid τ₀ τ₁ st.done true st.done st.f1 st.pos1 ∧
  StreamValid τ₀ τ₁ false k0 st.src0 st.pos0 ∧
  StreamValid τ₀ τ₁ true k1 st.src1 st.pos1 ∧
  (∀ res, st.found = some res → GateFoundProp τ₀ τ₁ gIdx gSide res)

theorem gateStep_preserves {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (k0 k1 : StreamKind) (gIdx : ℕ) (gSide : Bool) (st : GateState)
    (hinv : GateInv τ₀ τ₁ k0 k1 gIdx gSide st) :
    GateInv τ₀ τ₁ k0 k1 gIdx gSide (gateStep k0 k1 gIdx gSide st) := by
  unfold gateStep
  cases hf : st.found with
  | some res => exact hinv
  | none =>
    obtain ⟨hf0, hf1, hs0, hs1, _⟩ := hinv
    have hp0 := popSide_valid hf0 hs0
    have hp1 := popSide_valid hf1 hs1
    rcases hpop0 : popSide k0 st.f0 st.src0 st.pos0 with ⟨x, xs, s0, p0⟩
    rcases hpop1 : popSide k1 st.f1 st.src1 st.pos1 with ⟨y, ys, s1, p1⟩
    rw [hpop0] at hp0; rw [hpop1] at hp1
    obtain ⟨hx, hxs, hs0'⟩ := hp0
    obtain ⟨hy, hys, hs1'⟩ := hp1
    dsimp only
    cases heq : Nat.beq x.size y.size
    · simp only [Bool.false_eq_true, ite_false]
      cases hlt : Nat.blt y.size x.size
      · -- `x.size < y.size` (`big = y`, `small = x`, `bigSide = true`)
        simp only [Bool.false_eq_true, ite_false]
        have hxy : x.size < y.size := by
          have h1 := Nat.ne_of_beq_eq_false heq
          have h2 := nat_not_lt_of_blt_false hlt
          omega
        have hfold := foldBlocks_valid hy hx hxy
        exact ⟨frontValid_mono (Nat.le_add_right _ _) hxs,
               frontValid_append hfold (frontValid_mono (Nat.le_add_right _ _) hys),
               hs0', hs1', fun _ hc => by cases hc⟩
      · -- `y.size < x.size` (`big = x`, `small = y`, `bigSide = false`)
        simp only [ite_true]
        have hyx : y.size < x.size := nat_lt_of_blt hlt
        have hfold := foldBlocks_valid hx hy hyx
        exact ⟨frontValid_append hfold (frontValid_mono (Nat.le_add_right _ _) hxs),
               frontValid_mono (Nat.le_add_right _ _) hys,
               hs0', hs1', fun _ hc => by cases hc⟩
    · -- Equal step `x.size = y.size = n`
      simp only [ite_true]
      have hsz : x.size = y.size := Nat.eq_of_beq_eq_true heq
      set n := x.size
      refine ⟨frontValid_mono (Nat.le_add_right _ _) hxs,
              by rw [← hsz] at hys; exact frontValid_mono (Nat.le_add_right _ _) hys,
              hs0', hs1', ?_⟩
      intro res hres
      cases hodd : Nat.beq (n % 2) 1
      · simp [hodd] at hres
      · simp only [hodd, ite_true] at hres
        have hodd_eq : n % 2 = 1 := Nat.eq_of_beq_eq_true hodd
        obtain ⟨hxt_fix, hyt_fix, hpath_y, hpath_c, hpath_le, hpath_lt,
                _, hstrict_c, _, _, hxep_orb, _, htau0_orb, _⟩ :=
          equal_step_path h₀ h₁ hx hy rfl hsz.symm hodd_eq
        set xSide := flipIfOddB false x.tail
        set ySide := flipIfOddB true y.tail
        -- Pairwise distinctness of the path `x.ep → ... → y.ep`
        have hpath_inj : ∀ i j, i < j → j ≤ x.tail + y.tail →
            altWalk τ₀ τ₁ (!xSide) i x.ep ≠ altWalk τ₀ τ₁ (!xSide) j x.ep := by
          apply altWalk_path_inj h₀ h₁ hxt_fix
          intro r hr1 hr2 j _ hfix
          obtain ⟨zx, hzx⟩ := hxep_orb
          have horb : ∃ z : ℤ, (compPerm h₀ h₁ ^ z) (st.done + n / 2) =
              altWalk τ₀ τ₁ (!xSide) j x.ep := by
            rcases altWalk_zpow_or_tau0 h₀ h₁ (!xSide) j x.ep with ⟨z, hz⟩ | ⟨z, hz⟩
            · refine ⟨z + zx, ?_⟩
              rw [zpow_add, Equiv.Perm.mul_apply, hzx, hz]
            · obtain ⟨z', hz'⟩ := htau0_orb zx
              rw [hzx] at hz'
              refine ⟨z + z', ?_⟩
              rw [zpow_add, Equiv.Perm.mul_apply, hz', hz]
          obtain ⟨z, hz⟩ := horb
          rw [← hz] at hfix
          have hc_fix : (compPerm h₀ h₁ ^ (r : ℤ)) (st.done + n / 2) = st.done + n / 2 := by
            have h1 := congrArg (compPerm h₀ h₁ ^ (-z)) hfix
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add,
                ← Equiv.Perm.mul_apply, ← zpow_add,
                show -z + (r : ℤ) + z = (r : ℤ) by ring, neg_add_cancel, zpow_zero,
                Equiv.Perm.coe_one, id] at h1
            exact h1
          rw [zpow_natCast, compPerm_pow_apply] at hc_fix
          have hlt : (τ₀ ∘ τ₁)^[r] (st.done + n / 2) < st.done := hstrict_c r hr1 hr2
          omega
        cases hc1 : (Nat.beq x.ep gIdx && Bool.beq xSide gSide)
        · simp only [hc1, Bool.false_eq_true, ite_false] at hres
          cases hc2 : (Nat.beq y.ep gIdx && Bool.beq ySide gSide)
          · simp [hc2] at hres
          · simp only [hc2, ite_true, Option.some.injEq] at hres
            subst hres
            simp only [Bool.and_eq_true] at hc2
            have hyep : y.ep = gIdx := Nat.eq_of_beq_eq_true hc2.1
            have hysd : ySide = gSide := bool_eq_of_beq hc2.2
            -- Reverse the path from `y.ep` to `x.ep`!
            have hmid : flipIfOddB (!xSide) x.tail = true := by
              rw [show xSide = flipIfOddB false x.tail from rfl, flipIfOddB_not, flipIfOddB_add,
                  flipIfOddB_even false (by omega)]; rfl
            have hside_rev : flipIfOddB (!xSide) (x.tail + y.tail + 1) = !ySide := by
              rw [flipIfOddB_succ, ← flipIfOddB_add, hmid]
            have hrev_y : ∀ j ≤ x.tail + y.tail,
                altWalk τ₀ τ₁ (!gSide) j gIdx =
                altWalk τ₀ τ₁ (!xSide) (x.tail + y.tail - j) x.ep := by
              intro j hj
              rw [← hyep, ← hysd, ← hside_rev, ← hpath_y]
              exact altWalk_rev_sub h₀ h₁ (!xSide) (x.tail + y.tail) j hj x.ep
            refine ⟨by rw [← hyep, ← hysd]; exact hyt_fix, hxt_fix, ?_, ?_, ?_, ?_⟩
            · rw [hrev_y _ (le_refl _), Nat.sub_self]; rfl
            · intro j hj; rw [hrev_y j hj]; exact hpath_le _ (by omega)
            · refine ⟨y.tail, by omega, ?_, ?_⟩
              · rw [hrev_y y.tail (by omega), show x.tail + y.tail - y.tail = x.tail by omega, hpath_c]
              · intro j hj hne
                rw [hrev_y j hj]
                exact lt_of_lt_of_le (hpath_lt _ (by omega) (by omega)) (by omega)
            · intro i j hij hj heq
              rw [hrev_y i (by omega), hrev_y j hj] at heq
              exact hpath_inj (x.tail + y.tail - j) (x.tail + y.tail - i) (by omega) (by omega) heq.symm
        · simp only [hc1, ite_true, Option.some.injEq] at hres
          subst hres
          simp only [Bool.and_eq_true] at hc1
          have hxep : x.ep = gIdx := Nat.eq_of_beq_eq_true hc1.1
          have hxsd : xSide = gSide := bool_eq_of_beq hc1.2
          rw [← hxep, ← hxsd]
          refine ⟨hxt_fix, hyt_fix, hpath_y, hpath_le, ?_, hpath_inj⟩
          exact ⟨x.tail, by omega, hpath_c,
            fun j hj hne => lt_of_lt_of_le (hpath_lt j hj hne) (by omega)⟩

theorem runGateSteps_preserves {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (k0 k1 : StreamKind) (gIdx : ℕ) (gSide : Bool) :
    ∀ n st, GateInv τ₀ τ₁ k0 k1 gIdx gSide st →
      GateInv τ₀ τ₁ k0 k1 gIdx gSide (runGateSteps k0 k1 gIdx gSide n st) := by
  intro n
  induction n with
  | zero => intro st h; exact h
  | succ n ih =>
    intro st h
    exact ih _ (gateStep_preserves h₀ h₁ k0 k1 gIdx gSide st h)

/-- Soundness of `checkGateChain`: if the chain starts from a valid state and reaches `final`,
then `final` satisfies `GateInv` (hence any `some res` in `final.found` satisfies `GateFoundProp`). -/
theorem checkGateChain_sound {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (k0 k1 : StreamKind) (gIdx : ℕ) (gSide : Bool) :
    ∀ (st : GateState) (chain : List (ℕ × GateState)),
      GateInv τ₀ τ₁ k0 k1 gIdx gSide st →
      checkGateChain k0 k1 gIdx gSide st chain = true →
      GateInv τ₀ τ₁ k0 k1 gIdx gSide ((chain.getLast?.map Prod.snd).getD st) := by
  intro st chain
  induction chain generalizing st with
  | nil => intro hinv _; simpa using hinv
  | cons hd tl ih =>
    rcases hd with ⟨n, nxt⟩
    intro hinv hchk
    unfold checkGateChain at hchk
    simp only [Bool.and_eq_true] at hchk
    have heq : runGateSteps k0 k1 gIdx gSide n st = nxt := gateStateBeq_eq hchk.1
    have hnxt : GateInv τ₀ τ₁ k0 k1 gIdx gSide nxt := heq ▸ runGateSteps_preserves h₀ h₁ k0 k1 gIdx gSide n st hinv
    have htl := ih nxt hnxt hchk.2
    cases tl with
    | nil => simpa using hnxt
    | cons hd2 tl2 =>
      simp only [List.getLast?_cons_cons] at htl ⊢
      cases hgl : (hd2 :: tl2).getLast? with
      | none => simp [List.getLast?_eq_none_iff] at hgl
      | some p => simpa [hgl] using htl

/-! ### Mode 2 Soundness: Full Cycle Census (`InComp`, separation, `CensusInv`, completeness) -/

/-- `u` lies in the `⟨τ₀, τ₁⟩`-component of `v` iff `u` is in the `compPerm`-orbit of `v` or `τ₀ v`. -/
def InComp {τ₀ τ₁ : ℕ → ℕ} (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (v u : ℕ) : Prop :=
  (∃ z : ℤ, (compPerm h₀ h₁ ^ z) v = u) ∨ (∃ z : ℤ, (compPerm h₀ h₁ ^ z) (τ₀ v) = u)

theorem inComp_refl {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) (v : ℕ) :
    InComp h₀ h₁ v v :=
  Or.inl ⟨0, by simp⟩

theorem inComp_symm {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) {v u : ℕ}
    (h : InComp h₀ h₁ v u) : InComp h₀ h₁ u v := by
  rcases h with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · left; exact ⟨-z, by rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
  · right
    refine ⟨z, ?_⟩
    rw [tau0_conj_compPerm_zpow h₀ h₁, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
        zpow_zero, Equiv.Perm.coe_one, id, h₀]

theorem inComp_trans {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) {a b c : ℕ}
    (hab : InComp h₀ h₁ a b) (hbc : InComp h₀ h₁ b c) : InComp h₀ h₁ a c := by
  rcases hab with ⟨z₁, rfl⟩ | ⟨z₁, rfl⟩
  · rcases hbc with ⟨z₂, rfl⟩ | ⟨z₂, rfl⟩
    · left; exact ⟨z₂ + z₁, by rw [zpow_add, Equiv.Perm.mul_apply]⟩
    · right
      refine ⟨z₂ - z₁, ?_⟩
      rw [tau0_conj_compPerm_zpow h₀ h₁, ← Equiv.Perm.mul_apply, ← zpow_add, sub_eq_add_neg]
  · rcases hbc with ⟨z₂, rfl⟩ | ⟨z₂, rfl⟩
    · right; exact ⟨z₂ + z₁, by rw [zpow_add, Equiv.Perm.mul_apply]⟩
    · left
      refine ⟨z₂ - z₁, ?_⟩
      rw [tau0_conj_compPerm_zpow h₀ h₁, h₀, ← Equiv.Perm.mul_apply, ← zpow_add, sub_eq_add_neg]

theorem inComp_altWalk {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) (side : Bool) (k v : ℕ) :
    InComp h₀ h₁ v (altWalk τ₀ τ₁ side k v) :=
  altWalk_zpow_or_tau0 h₀ h₁ side k v

/-- Every point `u` in `InComp h₀ h₁ v` is reachable from `v` by some `altWalk`. -/
theorem exists_altWalk_of_inComp {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) {v u : ℕ}
    (h : InComp h₀ h₁ v u) : ∃ side : Bool, ∃ k : ℕ, altWalk τ₀ τ₁ side k v = u := by
  rcases h with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · rcases le_or_gt 0 z with hz | hz
    · refine ⟨true, 2 * z.toNat, ?_⟩
      rw [altWalk_even_true, ← compPerm_pow_apply h₀ h₁, ← zpow_natCast,
          Int.toNat_of_nonneg hz]
    · refine ⟨false, 2 * (-z).toNat, ?_⟩
      rw [altWalk_even_false, ← compPerm_inv_pow_apply h₀ h₁, inv_pow, ← zpow_natCast,
          ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
  · rcases le_or_gt 0 z with hz | hz
    · refine ⟨false, 2 * z.toNat + 1, ?_⟩
      rw [altWalk, show stepSide τ₀ τ₁ false v = τ₀ v from rfl]
      simp only [Bool.not_false]
      rw [altWalk_even_true, ← compPerm_pow_apply h₀ h₁, ← zpow_natCast, Int.toNat_of_nonneg hz]
    · refine ⟨true, 2 * (-z).toNat - 1, ?_⟩
      obtain ⟨m, hm⟩ : ∃ m, (-z).toNat = m + 1 := ⟨(-z).toNat - 1, by omega⟩
      have hz_eq : z = -((m : ℤ) + 1) := by omega
      rw [hm, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, altWalk_succ_right,
          flipIfOddB_even true (by omega), altWalk_even_true]
      change τ₁ ((τ₀ ∘ τ₁)^[m] v) = (compPerm h₀ h₁ ^ z) (τ₀ v)
      rw [hz_eq, ← compPerm_pow_apply h₀ h₁, ← zpow_natCast]
      have h1 : -((m : ℤ) + 1) = -1 + -(m : ℤ) := by ring
      rw [h1, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ← tau0_conj_compPerm_zpow h₀ h₁]
      change τ₁ ((compPerm h₀ h₁ ^ (m : ℤ)) v) = τ₁ (τ₀ (τ₀ ((compPerm h₀ h₁ ^ (m : ℤ)) v)))
      rw [h₀]

/-- `m` is periodic under `τ₀ ∘ τ₁` and is the unique maximum of its `(τ₀ ∘ τ₁)`-orbit. -/
def IsCycleMax {τ₀ τ₁ : ℕ → ℕ} (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (m : ℕ) : Prop :=
  IsPeriodic (τ₀ ∘ τ₁) m ∧ ∀ z : ℤ, (compPerm h₀ h₁ ^ z) m ≤ m

/-- Two cycle maxima in the same `compPerm`-orbit must be equal. -/
theorem eq_of_isCycleMax_of_zpow {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) {m₁ m₂ : ℕ}
    (hm1 : IsCycleMax h₀ h₁ m₁) (hm2 : IsCycleMax h₀ h₁ m₂)
    {z : ℤ} (hz : (compPerm h₀ h₁ ^ z) m₁ = m₂) : m₁ = m₂ := by
  have hle1 : m₂ ≤ m₁ := hz ▸ hm1.2 z
  have hle2 : m₁ ≤ m₂ := by
    have := hm2.2 (-z)
    conv_lhs at this => rw [← hz]
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.coe_one, id] at this
    exact this
  omega

/-- Every block in a `FrontValid` list starting at `pos ≥ done` covers `[pos, endPos)` with
`arcLo > N` and `tailLo > N` when `frontAbove N` holds. -/
private theorem frontAbove_mem {τ₀ τ₁ : ℕ → ℕ} {done N : ℕ} {side : Bool} :
    ∀ {pos endPos : ℕ} {bs : List MBlock},
      done ≤ pos →
      FrontValid τ₀ τ₁ done side pos bs endPos →
      frontAbove N bs = true →
      ∀ u, pos ≤ u → u < endPos →
        ∃ p b, done ≤ p ∧ p ≤ u ∧ u < p + b.size ∧
          BlockValid τ₀ τ₁ done side p b ∧
          (2 ≤ b.size → N < b.arcLo) ∧
          (b.size % 2 = 1 → N < b.tailLo) := by
  intro pos endPos bs
  induction bs generalizing pos with
  | nil =>
    intro _ hfv _ u h1 h2
    have : pos = endPos := hfv
    omega
  | cons b bs ih =>
    intro hdp ⟨hb, hbs⟩ hfa u h1 h2
    unfold frontAbove at hfa
    simp only [Bool.and_eq_true] at hfa
    obtain ⟨⟨harc_b, htail_b⟩, hrest⟩ := hfa
    by_cases hlt : u < pos + b.size
    · refine ⟨pos, b, hdp, h1, hlt, hb, ?_, ?_⟩
      · intro h2b
        have : Nat.ble 2 b.size = true := Nat.ble_eq.mpr h2b
        simp only [this, ite_true] at harc_b
        exact nat_lt_of_blt harc_b
      · intro hodd
        have : Nat.beq (b.size % 2) 1 = true := by rw [hodd]; rfl
        simp only [this, ite_true] at htail_b
        exact nat_lt_of_blt htail_b
    · exact ih (by omega) hbs hrest u (by omega) h2

/-- A `StreamValid` stream starting at `pos ≥ done > N` covers every `u ≥ pos` with an initial block
whose `arcLo > N` and `tailLo > N`. -/
private theorem stream_cover {τ₀ τ₁ : ℕ → ℕ} {done N : ℕ} {side : Bool} {k : StreamKind}
    {idx pos : ℕ} (hN : N < done) (hdp : done ≤ pos)
    (hs : StreamValid τ₀ τ₁ side k idx pos) :
    ∀ u, pos ≤ u →
      ∃ p b, done ≤ p ∧ p ≤ u ∧ u < p + b.size ∧
        BlockValid τ₀ τ₁ done side p b ∧
        (2 ≤ b.size → N < b.arcLo) ∧
        (b.size % 2 = 1 → N < b.tailLo) := by
  intro u hu
  -- Advance `n` blocks until `u < pos_n + sz_n` (terminates in ≤ `u - pos` steps since each `sz ≥ 1`)
  suffices ∀ d idx' pos', done ≤ pos' → StreamValid τ₀ τ₁ side k idx' pos' →
      pos' ≤ u → u - pos' ≤ d →
      ∃ p b, done ≤ p ∧ p ≤ u ∧ u < p + b.size ∧
        BlockValid τ₀ τ₁ done side p b ∧
        (2 ≤ b.size → N < b.arcLo) ∧
        (b.size % 2 = 1 → N < b.tailLo) by
    exact this (u - pos) idx pos hdp hs hu (le_refl _)
  intro d
  induction d with
  | zero =>
    intro idx' pos' hdp' hs' hle hdiff
    have h0 := hs' 0
    simp only [streamAdvance] at h0
    set sz := (streamNext k idx').1
    have hsz : 1 ≤ sz := h0.1
    refine ⟨pos', initBlock sz pos', hdp', hle, by show u < pos' + sz; omega, initBlock_valid h0, ?_, ?_⟩
    · intro h2
      have hble : Nat.ble 2 sz = true := Nat.ble_eq.mpr h2
      simp only [initBlock, hble, ite_true]; omega
    · intro hodd
      have hodd' : sz % 2 = 1 := hodd
      have hbeq : Nat.beq (sz % 2) 1 = true := by rw [hodd']; rfl
      simp only [initBlock, hbeq, ite_true]; omega
  | succ d ih =>
    intro idx' pos' hdp' hs' hle hdiff
    have h0 := hs' 0
    simp only [streamAdvance] at h0
    set sz := (streamNext k idx').1
    have hsz : 1 ≤ sz := h0.1
    by_cases hlt : u < pos' + sz
    · refine ⟨pos', initBlock sz pos', hdp', hle, hlt, initBlock_valid h0, ?_, ?_⟩
      · intro h2
        have hble : Nat.ble 2 sz = true := Nat.ble_eq.mpr h2
        simp only [initBlock, hble, ite_true]; omega
      · intro hodd
        have hodd' : sz % 2 = 1 := hodd
        have hbeq : Nat.beq (sz % 2) 1 = true := by rw [hodd']; rfl
        simp only [initBlock, hbeq, ite_true]; omega
    · exact ih (streamNext k idx').2 (pos' + sz) (by omega) (fun n => hs' (n + 1))
        (by omega) (by omega)

/-- **12-line Separation Theorem**: if `N < done`, `frontAbove N f0`, and `frontAbove N f1`,
then no alternating walk starting from any `u ≥ done` can ever visit a vertex `≤ N`. -/
theorem altWalk_gt_N_of_separated {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    {done N src0 src1 pos0 pos1 : ℕ} {k0 k1 : StreamKind} {f0 f1 : List MBlock}
    (hN : N < done)
    (hf0 : FrontValid τ₀ τ₁ done false done f0 pos0)
    (hf1 : FrontValid τ₀ τ₁ done true done f1 pos1)
    (hs0 : StreamValid τ₀ τ₁ false k0 src0 pos0)
    (hs1 : StreamValid τ₀ τ₁ true k1 src1 pos1)
    (ha0 : frontAbove N f0 = true)
    (ha1 : frontAbove N f1 = true) :
    ∀ k u, done ≤ u → ∀ side : Bool, N < altWalk τ₀ τ₁ side k u := by
  have hfront_le : ∀ {side : Bool} {p e : ℕ} {bs : List MBlock},
      FrontValid τ₀ τ₁ done side p bs e → p ≤ e := by
    intro side p e bs
    induction bs generalizing p with
    | nil => intro h; have : p = e := h; omega
    | cons b bs ih => intro ⟨_, hbs⟩; have := ih hbs; omega
  have hpos0 : done ≤ pos0 := hfront_le hf0
  have hpos1 : done ≤ pos1 := hfront_le hf1
  have hcov : ∀ side : Bool, ∀ u, done ≤ u →
      ∃ p b, done ≤ p ∧ p ≤ u ∧ u < p + b.size ∧
        BlockValid τ₀ τ₁ done side p b ∧
        (2 ≤ b.size → N < b.arcLo) ∧
        (b.size % 2 = 1 → N < b.tailLo) := by
    intro side u hu
    cases side
    · by_cases hlt : u < pos0
      · exact frontAbove_mem (le_refl done) hf0 ha0 u hu hlt
      · exact stream_cover hN hpos0 hs0 u (by omega)
    · by_cases hlt : u < pos1
      · exact frontAbove_mem (le_refl done) hf1 ha1 u hu hlt
      · exact stream_cover hN hpos1 hs1 u (by omega)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu side
    cases k with
    | zero => simp [altWalk]; omega
    | succ k' =>
      set k := k' + 1
      obtain ⟨p, b, hdp, hpu, hup, hb, harc_gt, htail_gt⟩ := hcov side u hu
      set i := u - p
      have hi_lt : i < b.size := by omega
      have hu_eq : u = p + i := by omega
      by_cases hnc : 2 * i + 1 = b.size
      · -- Center of `b`
        have hodd : b.size % 2 = 1 := by omega
        have hi_ctr : i = b.size / 2 := by omega
        obtain ⟨ht_ep, ht_fix, _, ht_lo⟩ := hb.2.2.2 hodd
        have htail_N : N < b.tailLo := htail_gt hodd
        rw [hu_eq, hi_ctr]
        by_cases hk1 : k ≤ b.tail
        · exact lt_of_lt_of_le htail_N (ht_lo k hk1)
        · by_cases hk2 : k ≤ 2 * b.tail + 1
          · have hbnc := altWalk_bounce h₀ h₁ ht_ep ht_fix (k - (b.tail + 1)) (by omega)
            rw [show b.tail + 1 + (k - (b.tail + 1)) = k by omega] at hbnc
            rw [hbnc]
            exact lt_of_lt_of_le htail_N (ht_lo _ (by omega))
          · have hret : altWalk τ₀ τ₁ side (2 * b.tail + 1) (p + b.size / 2) = p + b.size / 2 := by
              have hbnc := altWalk_bounce h₀ h₁ ht_ep ht_fix b.tail (le_refl _)
              rw [show b.tail + 1 + b.tail = 2 * b.tail + 1 by omega, Nat.sub_self] at hbnc
              exact hbnc
            rw [show k = (2 * b.tail + 1) + (k - (2 * b.tail + 1)) by omega,
                altWalk_add, hret]
            exact ih (k - (2 * b.tail + 1)) (by omega) (p + b.size / 2) (by omega) _
      · -- Non-center of `b`
        have h2b : 2 ≤ b.size := by omega
        obtain ⟨ha_end, _, ha_lo⟩ := hb.2.2.1 i hi_lt hnc
        have harc_N : N < b.arcLo := harc_gt h2b
        have hell_pos : 1 ≤ b.ell := by have := hb.2.1; omega
        rw [hu_eq]
        by_cases hk1 : k ≤ b.ell
        · exact lt_of_lt_of_le harc_N (ha_lo k hk1)
        · rw [show k = b.ell + (k - b.ell) by omega, altWalk_add, ha_end]
          exact ih (k - b.ell) (by omega) (p + b.size - 1 - i) (by omega) _

/-- Contrapositive of `altWalk_gt_N_of_separated`: every `v ≤ N` has its entire `⟨τ₀, τ₁⟩`-component
strictly below `done`. -/
theorem component_lt_done_of_separated {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    {done N src0 src1 pos0 pos1 : ℕ} {k0 k1 : StreamKind} {f0 f1 : List MBlock}
    (hN : N < done)
    (hf0 : FrontValid τ₀ τ₁ done false done f0 pos0)
    (hf1 : FrontValid τ₀ τ₁ done true done f1 pos1)
    (hs0 : StreamValid τ₀ τ₁ false k0 src0 pos0)
    (hs1 : StreamValid τ₀ τ₁ true k1 src1 pos1)
    (ha0 : frontAbove N f0 = true)
    (ha1 : frontAbove N f1 = true)
    {v : ℕ} (hv : v ≤ N) :
    ∀ u, InComp h₀ h₁ v u → u < done := by
  intro u hvu
  by_contra hge
  push Not at hge
  obtain ⟨side, k, hwalk⟩ := exists_altWalk_of_inComp h₀ h₁ (inComp_symm h₀ h₁ hvu)
  have hgt := altWalk_gt_N_of_separated h₀ h₁ hN hf0 hf1 hs0 hs1 ha0 ha1 k u hge side
  rw [hwalk] at hgt
  omega

/-- Every nonempty subset of `[0, B)` has a maximum element (classical `Finset.max'`). -/
private theorem exists_max_of_bdd {P : ℕ → Prop} {B v₀ : ℕ}
    (hv₀ : P v₀) (hbdd : ∀ u, P u → u < B) :
    ∃ M, P M ∧ ∀ u, P u → u ≤ M := by
  classical
  let S := (Finset.range B).filter P
  have hne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbdd v₀ hv₀), hv₀⟩⟩
  refine ⟨S.max' hne, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, ?_⟩
  intro u hu
  exact Finset.le_max' S u (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbdd u hu), hu⟩)

/-- Semantic invariant preserved by `censusStep k0 k1 N checkRatio`. -/
def CensusInv {τ₀ τ₁ : ℕ → ℕ} (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (k0 k1 : StreamKind) (N : ℕ) (checkRatio : Bool) (st : CensusState) : Prop :=
  FrontValid τ₀ τ₁ st.done false st.done st.f0 st.pos0 ∧
  FrontValid τ₀ τ₁ st.done true st.done st.f1 st.pos1 ∧
  StreamValid τ₀ τ₁ false k0 st.src0 st.pos0 ∧
  StreamValid τ₀ τ₁ true k1 st.src1 st.pos1 ∧
  ∃ S : Finset ℕ,
    (∀ m ∈ S, m < st.done) ∧
    S.card = st.eqVerts ∧
    (∀ m ∈ S, IsCycleMax h₀ h₁ m) ∧
    (∀ m ∈ S, ∃ L, 0 < L ∧ L ≤ st.maxLen ∧ (τ₀ ∘ τ₁)^[L] m = m) ∧
    (checkRatio = true → st.ratioOk = true → ∀ m ∈ S,
      m = 6 ∨ m = 47 ∨ (∀ z : ℤ, 0 < (compPerm h₀ h₁ ^ z) m ∧ 2 * m < 47 * (compPerm h₀ h₁ ^ z) m)) ∧
    (st.noOverLoop = true → ∀ m ∈ S, N < m →
      ∃ op ∈ st.overPaths, op.maxV = m ∧
        (∃ z : ℤ, (compPerm h₀ h₁ ^ z) m = op.ep0) ∧
        (∃ z : ℤ, (compPerm h₀ h₁ ^ z) m = op.ep1) ∧
        (τ₀ ∘ τ₁)^[op.edges + 1] m = m) ∧
    (∀ op ∈ st.overPaths, op.maxV ∈ S ∧ N < op.maxV ∧
      (∃ z : ℤ, (compPerm h₀ h₁ ^ z) op.maxV = op.ep0) ∧
      (∃ z : ℤ, (compPerm h₀ h₁ ^ z) op.maxV = op.ep1) ∧
      (τ₀ ∘ τ₁)^[op.edges + 1] op.maxV = op.maxV) ∧
    (∀ v, (∀ u, InComp h₀ h₁ v u → u < st.done) →
      ∃ m ∈ S, ∃ z : ℤ, (compPerm h₀ h₁ ^ z) m = v)

theorem censusStep_preserves {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (k0 k1 : StreamKind) (N : ℕ) (checkRatio : Bool) (st : CensusState)
    (hinv : CensusInv h₀ h₁ k0 k1 N checkRatio st) :
    CensusInv h₀ h₁ k0 k1 N checkRatio (censusStep k0 k1 N checkRatio st) := by
  obtain ⟨hf0, hf1, hs0, hs1, S, hS_lt, hS_card, hS_max, hS_len, hS_rat, hS_over, hS_op, hS_comp⟩ := hinv
  have hp0 := popSide_valid hf0 hs0
  have hp1 := popSide_valid hf1 hs1
  unfold censusStep
  rcases hpop0 : popSide k0 st.f0 st.src0 st.pos0 with ⟨x, xs, s0, p0⟩
  rcases hpop1 : popSide k1 st.f1 st.src1 st.pos1 with ⟨y, ys, s1, p1⟩
  rw [hpop0] at hp0; rw [hpop1] at hp1
  obtain ⟨hx, hxs, hs0'⟩ := hp0
  obtain ⟨hy, hys, hs1'⟩ := hp1
  dsimp only
  -- Helper for unequal step: no component maximum can lie in `[done, done + small.size)`
  have hunequal_comp : ∀ {bigSide : Bool} {big small : MBlock},
      BlockValid τ₀ τ₁ st.done bigSide st.done big →
      BlockValid τ₀ τ₁ st.done (!bigSide) st.done small →
      small.size < big.size →
      ∀ v, (∀ u, InComp h₀ h₁ v u → u < st.done + small.size) →
        ∃ m ∈ S, ∃ z : ℤ, (compPerm h₀ h₁ ^ z) m = v := by
    intro bigSide big small hbig hsmall hlt v hbdd
    obtain ⟨M, hvM, hM_max⟩ := exists_max_of_bdd (inComp_refl h₀ h₁ v) hbdd
    have hM_lt : M < st.done := by
      by_contra hge
      push Not at hge
      have hMb : M < st.done + small.size := hbdd M hvM
      set idx := M - st.done
      have hidx_s : idx < small.size := by omega
      have hM_eq : M = st.done + idx := by omega
      by_cases hctr : 2 * idx + 1 = small.size
      · -- `M` is center of `small` ⇒ NOT center of `big`, so `big`-arc gives `M + (big - small) > M`!
        have hnc : 2 * idx + 1 ≠ big.size := by omega
        obtain ⟨hbig_end, _, _⟩ := hbig.2.2.1 idx (by omega) hnc
        have hreach : InComp h₀ h₁ v (st.done + big.size - 1 - idx) := by
          rw [← hbig_end, ← hM_eq]
          exact inComp_trans h₀ h₁ hvM (inComp_altWalk h₀ h₁ bigSide big.ell M)
        have hle := hM_max _ hreach
        omega
      · -- `M` is non-center of `small`, mirror partner `w' = done + small - 1 - idx`
        obtain ⟨hsm_end, _, _⟩ := hsmall.2.2.1 idx hidx_s hctr
        set idx' := small.size - 1 - idx
        have hw'_reach : InComp h₀ h₁ v (st.done + idx') := by
          have : st.done + small.size - 1 - idx = st.done + idx' := by omega
          rw [← this, ← hsm_end, ← hM_eq]
          exact inComp_trans h₀ h₁ hvM (inComp_altWalk h₀ h₁ (!bigSide) small.ell M)
        have hw'_le : st.done + idx' ≤ M := hM_max _ hw'_reach
        have hnc' : 2 * idx' + 1 ≠ big.size := by omega
        obtain ⟨hbig_end, _, _⟩ := hbig.2.2.1 idx' (by omega) hnc'
        have hreach2 : InComp h₀ h₁ v (st.done + big.size - 1 - idx') := by
          rw [← hbig_end]
          exact inComp_trans h₀ h₁ hw'_reach (inComp_altWalk h₀ h₁ bigSide big.ell (st.done + idx'))
        have hle2 := hM_max _ hreach2
        omega
    apply hS_comp v
    intro u hvu
    exact lt_of_le_of_lt (hM_max u hvu) hM_lt
  cases heq : Nat.beq x.size y.size
  · simp only [Bool.false_eq_true, ite_false]
    cases hlt : Nat.blt y.size x.size
    · -- `x.size < y.size` (`big = y`, `small = x`)
      simp only [Bool.false_eq_true, ite_false]
      have hxy : x.size < y.size := by
        have h1 := Nat.ne_of_beq_eq_false heq
        have h2 := nat_not_lt_of_blt_false hlt
        omega
      have hfold := foldBlocks_valid hy hx hxy
      exact ⟨frontValid_mono (Nat.le_add_right _ _) hxs,
             frontValid_append hfold (frontValid_mono (Nat.le_add_right _ _) hys),
             hs0', hs1', S, fun m hm => lt_of_lt_of_le (hS_lt m hm) (Nat.le_add_right _ _),
             hS_card, hS_max, hS_len, hS_rat, hS_over, hS_op,
             hunequal_comp hy hx hxy⟩
    · -- `y.size < x.size` (`big = x`, `small = y`)
      simp only [ite_true]
      have hyx : y.size < x.size := nat_lt_of_blt hlt
      have hfold := foldBlocks_valid hx hy hyx
      exact ⟨frontValid_append hfold (frontValid_mono (Nat.le_add_right _ _) hxs),
             frontValid_mono (Nat.le_add_right _ _) hys,
             hs0', hs1', S, fun m hm => lt_of_lt_of_le (hS_lt m hm) (Nat.le_add_right _ _),
             hS_card, hS_max, hS_len, hS_rat, hS_over, hS_op,
             hunequal_comp hx hy hyx⟩
  · -- Equal step: `x.size = y.size = n`
    simp only [ite_true]
    have hsz : x.size = y.size := Nat.eq_of_beq_eq_true heq
    set n := x.size
    have hn_pos : 1 ≤ n := hx.1
    let newPts : Finset ℕ := (Finset.range n).image (fun i => st.done + i)
    have hdisj : Disjoint S newPts := by
      rw [Finset.disjoint_left]
      intro m hm hmem
      have h1 := hS_lt m hm
      rw [Finset.mem_image] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      omega
    have hnew_card : newPts.card = n := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    let S' : Finset ℕ := S ∪ newPts
    have hS'_card : S'.card = st.eqVerts + n := by
      rw [Finset.card_union_of_disjoint hdisj, hS_card, hnew_card]
    have hS'_lt : ∀ m ∈ S', m < st.done + n := by
      intro m hm
      rw [Finset.mem_union] at hm
      rcases hm with hm | hm
      · exact lt_of_lt_of_le (hS_lt m hm) (by omega)
      · rw [Finset.mem_image] at hm; obtain ⟨i, hi, rfl⟩ := hm
        rw [Finset.mem_range] at hi; omega
    -- Local abbreviations matching `censusStep`
    set hasLoops := Nat.ble 2 n
    set hasPath := Nat.beq (n % 2) 1
    set loopLen := (x.ell + y.ell) / 2
    set loopMax := st.done + n - 1
    set loopLo := mNatMin x.arcLo y.arcLo
    set pathLen := x.tail + y.tail + 1
    set pathMax := st.done + n / 2
    set pathLo := mNatMin x.tailLo y.tailLo
    set maxL1 := if hasLoops && Nat.blt st.maxLen loopLen then loopLen else st.maxLen
    set maxL2 := if hasPath && Nat.blt maxL1 pathLen then pathLen else maxL1
    set rOk1 :=
      if checkRatio && hasLoops then
        st.ratioOk && Nat.blt 0 loopLo && Nat.blt (2 * loopMax) (47 * loopLo)
      else st.ratioOk
    set rOk2 :=
      if checkRatio && hasPath then
        rOk1 && (Nat.beq pathMax 6 || Nat.beq pathMax 47 ||
          (Nat.blt 0 pathLo && Nat.blt (2 * pathMax) (47 * pathLo)))
      else rOk1
    set noOverL := if hasLoops then st.noOverLoop && Nat.ble loopMax N else st.noOverLoop
    set overP :=
      if hasPath && Nat.blt N pathMax then
        ⟨x.ep, y.ep, x.tail + y.tail, pathMax⟩ :: st.overPaths
      else st.overPaths
    have hmax_le1 : st.maxLen ≤ maxL1 := by
      show st.maxLen ≤ if hasLoops && Nat.blt st.maxLen loopLen then loopLen else st.maxLen
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc; exact le_of_lt (nat_lt_of_blt hc.2)
      · exact le_refl _
    have hmax_le2 : maxL1 ≤ maxL2 := by
      show maxL1 ≤ if hasPath && Nat.blt maxL1 pathLen then pathLen else maxL1
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc; exact le_of_lt (nat_lt_of_blt hc.2)
      · exact le_refl _
    have hloop_le : 2 ≤ n → loopLen ≤ maxL2 := by
      intro h2
      have hb : hasLoops = true := Nat.ble_eq.mpr h2
      have h1 : loopLen ≤ maxL1 := by
        show loopLen ≤ if hasLoops && Nat.blt st.maxLen loopLen then loopLen else st.maxLen
        rw [hb, Bool.true_and]
        cases hlt : Nat.blt st.maxLen loopLen
        · have := nat_not_lt_of_blt_false hlt; simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true]; exact le_refl _
      exact le_trans h1 hmax_le2
    have hpath_le : n % 2 = 1 → pathLen ≤ maxL2 := by
      intro hodd
      have hb : hasPath = true := by show Nat.beq (n % 2) 1 = true; rw [hodd]; rfl
      show pathLen ≤ if hasPath && Nat.blt maxL1 pathLen then pathLen else maxL1
      rw [hb, Bool.true_and]
      cases hlt : Nat.blt maxL1 pathLen
      · have := nat_not_lt_of_blt_false hlt; simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [ite_true]; exact le_refl _
    refine ⟨frontValid_mono (Nat.le_add_right _ _) hxs,
            by rw [← hsz] at hys; exact frontValid_mono (Nat.le_add_right _ _) hys,
            hs0', hs1', S', hS'_lt, hS'_card, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `IsCycleMax` for all `m ∈ S'`
      intro m hm
      rw [Finset.mem_union] at hm
      rcases hm with hm | hm
      · exact hS_max m hm
      · rw [Finset.mem_image] at hm; obtain ⟨i, hi, rfl⟩ := hm
        rw [Finset.mem_range] at hi
        by_cases hctr : 2 * i + 1 = n
        · have hodd : n % 2 = 1 := by omega
          have hi_eq : i = n / 2 := by omega
          rw [hi_eq]
          obtain ⟨_, _, _, _, _, _, hper, _, hmax_z, _⟩ :=
            equal_step_path h₀ h₁ hx hy rfl hsz.symm hodd
          exact ⟨⟨x.tail + y.tail + 1, by omega, hper⟩, hmax_z⟩
        · by_cases hlt : i < n / 2
          · obtain ⟨hP_pos, hper_u, _, hmax_u, _⟩ :=
              equal_step_loop h₀ h₁ hx hy rfl hsz.symm hlt
            exact ⟨⟨loopLen, hP_pos, hper_u⟩, hmax_u⟩
          · set i' := n - 1 - i
            have hi' : i' < n / 2 := by omega
            obtain ⟨hP_pos, _, _, _, _, hper_v, _, hmax_v, _⟩ :=
              equal_step_loop h₀ h₁ hx hy rfl hsz.symm hi'
            have hv_eq : st.done + n - 1 - i' = st.done + i := by omega
            rw [hv_eq] at hper_v hmax_v
            exact ⟨⟨loopLen, hP_pos, hper_v⟩, hmax_v⟩
    · -- Length bound `≤ maxL2` for all `m ∈ S'`
      intro m hm
      rw [Finset.mem_union] at hm
      rcases hm with hm | hm
      · obtain ⟨L, hL1, hL2, hL3⟩ := hS_len m hm
        exact ⟨L, hL1, le_trans hL2 (le_trans hmax_le1 hmax_le2), hL3⟩
      · rw [Finset.mem_image] at hm; obtain ⟨i, hi, rfl⟩ := hm
        rw [Finset.mem_range] at hi
        by_cases hctr : 2 * i + 1 = n
        · have hodd : n % 2 = 1 := by omega
          have hi_eq : i = n / 2 := by omega
          rw [hi_eq]
          obtain ⟨_, _, _, _, _, _, hper, _⟩ := equal_step_path h₀ h₁ hx hy rfl hsz.symm hodd
          exact ⟨pathLen, by omega, hpath_le hodd, hper⟩
        · have h2 : 2 ≤ n := by omega
          by_cases hlt : i < n / 2
          · obtain ⟨hP_pos, hper_u, _⟩ := equal_step_loop h₀ h₁ hx hy rfl hsz.symm hlt
            exact ⟨loopLen, hP_pos, hloop_le h2, hper_u⟩
          · set i' := n - 1 - i
            have hi' : i' < n / 2 := by omega
            obtain ⟨hP_pos, _, _, _, _, hper_v, _⟩ := equal_step_loop h₀ h₁ hx hy rfl hsz.symm hi'
            have hv_eq : st.done + n - 1 - i' = st.done + i := by omega
            rw [hv_eq] at hper_v
            exact ⟨loopLen, hP_pos, hloop_le h2, hper_v⟩
    · -- Ratio bound when `checkRatio = true` and `rOk2 = true`
      intro hcr hr2
      dsimp only at hr2
      have hr1 : rOk1 = true := by
        have hr2_def : (if checkRatio && hasPath then
            rOk1 && (Nat.beq pathMax 6 || Nat.beq pathMax 47 ||
              (Nat.blt 0 pathLo && Nat.blt (2 * pathMax) (47 * pathLo)))
          else rOk1) = true := hr2
        split_ifs at hr2_def with hc
        · simp only [Bool.and_eq_true] at hr2_def; exact hr2_def.1
        · exact hr2_def
      have hst_r : st.ratioOk = true := by
        have hr1_def : (if checkRatio && hasLoops then
            st.ratioOk && Nat.blt 0 loopLo && Nat.blt (2 * loopMax) (47 * loopLo)
          else st.ratioOk) = true := hr1
        split_ifs at hr1_def with hc
        · simp only [Bool.and_eq_true] at hr1_def; exact hr1_def.1.1
        · exact hr1_def
      intro m hm
      rw [Finset.mem_union] at hm
      rcases hm with hm | hm
      · exact hS_rat hcr hst_r m hm
      · rw [Finset.mem_image] at hm; obtain ⟨i, hi, rfl⟩ := hm
        rw [Finset.mem_range] at hi
        by_cases hctr : 2 * i + 1 = n
        · have hodd : n % 2 = 1 := by omega
          have hi_eq : i = n / 2 := by omega
          have hpb : hasPath = true := by show Nat.beq (n % 2) 1 = true; rw [hodd]; rfl
          have hr2' : (Nat.beq pathMax 6 || Nat.beq pathMax 47 ||
              (Nat.blt 0 pathLo && Nat.blt (2 * pathMax) (47 * pathLo))) = true := by
            have hr2_def : (if checkRatio && hasPath then
                rOk1 && (Nat.beq pathMax 6 || Nat.beq pathMax 47 ||
                  (Nat.blt 0 pathLo && Nat.blt (2 * pathMax) (47 * pathLo)))
              else rOk1) = true := hr2
            simp only [hcr, hpb, Bool.and_self, ite_true, Bool.and_eq_true] at hr2_def
            exact hr2_def.2
          rw [hi_eq]
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hr2'
          rcases hr2' with (h6 | h47) | ⟨hlo_pos, hrat⟩
          · left; exact Nat.eq_of_beq_eq_true h6
          · right; left; exact Nat.eq_of_beq_eq_true h47
          · right; right
            obtain ⟨_, _, _, _, _, _, _, _, _, hmin_z, _⟩ :=
              equal_step_path h₀ h₁ hx hy rfl hsz.symm hodd
            have hlo_eq : pathLo = min x.tailLo y.tailLo := mNatMin_eq _ _
            have h1 := nat_lt_of_blt hlo_pos
            have h2 := nat_lt_of_blt hrat
            rw [hlo_eq] at h1 h2
            dsimp only [pathMax] at h2
            intro z
            have hz : min x.tailLo y.tailLo ≤ (compPerm h₀ h₁ ^ z) (st.done + n / 2) := hmin_z z
            exact ⟨by omega, by omega⟩
        · have h2n : 2 ≤ n := by omega
          have hlb : hasLoops = true := Nat.ble_eq.mpr h2n
          have hr1' : Nat.blt 0 loopLo = true ∧ Nat.blt (2 * loopMax) (47 * loopLo) = true := by
            have hr1_def : (if checkRatio && hasLoops then
                st.ratioOk && Nat.blt 0 loopLo && Nat.blt (2 * loopMax) (47 * loopLo)
              else st.ratioOk) = true := hr1
            simp only [hcr, hlb, Bool.and_self, ite_true, Bool.and_eq_true] at hr1_def
            exact ⟨hr1_def.1.2, hr1_def.2⟩
          have hlo_eq : loopLo = min x.arcLo y.arcLo := mNatMin_eq _ _
          have h1 := nat_lt_of_blt hr1'.1
          have h2 := nat_lt_of_blt hr1'.2
          rw [hlo_eq] at h1 h2
          dsimp only [loopMax] at h2
          right; right
          by_cases hlt : i < n / 2
          · obtain ⟨_, _, _, _, hmin_u, _⟩ := equal_step_loop h₀ h₁ hx hy rfl hsz.symm hlt
            intro z; have hz := hmin_u z; omega
          · set i' := n - 1 - i
            have hi' : i' < n / 2 := by omega
            obtain ⟨_, _, _, _, _, _, _, _, hmin_v, _⟩ := equal_step_loop h₀ h₁ hx hy rfl hsz.symm hi'
            have hv_eq : st.done + n - 1 - i' = st.done + i := by omega
            rw [hv_eq] at hmin_v
            intro z; have hz := hmin_v z; omega
    · -- Over-bound paths when `noOverL = true`
      intro hnoL m hm hmN
      dsimp only at hnoL ⊢
      have hst_noL : st.noOverLoop = true := by
        have hnoL_def : (if hasLoops then st.noOverLoop && Nat.ble loopMax N else st.noOverLoop) = true := hnoL
        split_ifs at hnoL_def with hc
        · simp only [Bool.and_eq_true] at hnoL_def; exact hnoL_def.1
        · exact hnoL_def
      have hcons_mem : ∀ op ∈ st.overPaths, op ∈ overP := by
        intro op hop
        show op ∈ if hasPath && Nat.blt N pathMax then _ :: st.overPaths else st.overPaths
        split_ifs
        · exact List.mem_cons_of_mem _ hop
        · exact hop
      rw [Finset.mem_union] at hm
      rcases hm with hm | hm
      · obtain ⟨op, hop, h1, h2, h3, h4⟩ := hS_over hst_noL m hm hmN
        exact ⟨op, hcons_mem op hop, h1, h2, h3, h4⟩
      · rw [Finset.mem_image] at hm; obtain ⟨i, hi, rfl⟩ := hm
        rw [Finset.mem_range] at hi
        by_cases hctr : 2 * i + 1 = n
        · have hodd : n % 2 = 1 := by omega
          have hi_eq : i = n / 2 := by omega
          rw [hi_eq] at hmN ⊢
          have hpb : hasPath = true := by show Nat.beq (n % 2) 1 = true; rw [hodd]; rfl
          have hNb : Nat.blt N pathMax = true := Nat.blt_eq.mpr hmN
          obtain ⟨_, _, _, _, _, _, hper, _, _, _, hxep, hyep, _⟩ :=
            equal_step_path h₀ h₁ hx hy rfl hsz.symm hodd
          refine ⟨⟨x.ep, y.ep, x.tail + y.tail, pathMax⟩, ?_, rfl, hxep, hyep, hper⟩
          show _ ∈ if hasPath && Nat.blt N pathMax then _ :: st.overPaths else st.overPaths
          simp only [hpb, hNb, Bool.and_self, ite_true]
          exact List.mem_cons_self
        · exfalso
          have h2n : 2 ≤ n := by omega
          have hlb : hasLoops = true := Nat.ble_eq.mpr h2n
          have hnoL_def : (if hasLoops then st.noOverLoop && Nat.ble loopMax N else st.noOverLoop) = true := hnoL
          simp only [hlb, ite_true, Bool.and_eq_true] at hnoL_def
          have hleN := nat_le_of_ble hnoL_def.2
          dsimp only [loopMax] at hleN
          omega
    · -- Converse over-path membership
      intro op hop
      dsimp only at hop
      have hop_def : op ∈ (if hasPath && Nat.blt N pathMax then
          ⟨x.ep, y.ep, x.tail + y.tail, pathMax⟩ :: st.overPaths else st.overPaths) := hop
      split_ifs at hop_def with hc
      · simp only [List.mem_cons] at hop_def
        rcases hop_def with rfl | hop_old
        · simp only [Bool.and_eq_true] at hc
          have hodd : n % 2 = 1 := Nat.eq_of_beq_eq_true hc.1
          have hNlt : N < pathMax := nat_lt_of_blt hc.2
          obtain ⟨_, _, _, _, _, _, hper, _, _, _, hxep, hyep, _⟩ :=
            equal_step_path h₀ h₁ hx hy rfl hsz.symm hodd
          have hmem : pathMax ∈ S' :=
            Finset.mem_union_right S (Finset.mem_image.mpr ⟨n / 2, Finset.mem_range.mpr (by omega), rfl⟩)
          exact ⟨hmem, hNlt, hxep, hyep, hper⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hS_op op hop_old
          exact ⟨Finset.mem_union_left newPts h1, h2, h3, h4, h5⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hS_op op hop_def
        exact ⟨Finset.mem_union_left newPts h1, h2, h3, h4, h5⟩
    · -- Completeness for any `v` whose component lies in `[0, done + n)`
      intro v hbdd
      dsimp only at hbdd
      obtain ⟨M, hvM, hM_max⟩ := exists_max_of_bdd (inComp_refl h₀ h₁ v) hbdd
      by_cases hM_lt : M < st.done
      · obtain ⟨m, hm, z, hz⟩ := hS_comp v (fun u hvu => lt_of_le_of_lt (hM_max u hvu) hM_lt)
        exact ⟨m, Finset.mem_union_left newPts hm, z, hz⟩
      · have hMn : M < st.done + n := hbdd M hvM
        set idx := M - st.done
        have hidx : idx < n := by omega
        have hM_eq : M = st.done + idx := by omega
        have hMv : InComp h₀ h₁ M v := inComp_symm h₀ h₁ hvM
        by_cases hctr : 2 * idx + 1 = n
        · have hodd : n % 2 = 1 := by omega
          have hi_eq : idx = n / 2 := by omega
          have hmem : M ∈ S' :=
            Finset.mem_union_right S (Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, hM_eq.symm⟩)
          rw [hi_eq] at hM_eq
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htau0_orb, _⟩ :=
            equal_step_path h₀ h₁ hx hy rfl hsz.symm hodd
          rcases hMv with ⟨z, hz⟩ | ⟨z, hz⟩
          · exact ⟨M, hmem, z, hz⟩
          · obtain ⟨z', hz'⟩ := htau0_orb 0
            simp only [zpow_zero, Equiv.Perm.coe_one, id] at hz'
            rw [← hM_eq] at hz'
            refine ⟨M, hmem, z + z', ?_⟩
            rw [zpow_add, Equiv.Perm.mul_apply, hz', hz]
        · -- Loop case: `M` is either `u = done + i` or `v' = done + n - 1 - i`
          by_cases hlt : idx < n / 2
          · obtain ⟨_, _, _, _, _, _, _, _, _, hswap_uv, _⟩ :=
              equal_step_loop h₀ h₁ hx hy rfl hsz.symm hlt
            have hmem_u : st.done + idx ∈ S' :=
              Finset.mem_union_right S (Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, rfl⟩)
            have hmem_v : st.done + (n - 1 - idx) ∈ S' :=
              Finset.mem_union_right S (Finset.mem_image.mpr ⟨n - 1 - idx, Finset.mem_range.mpr (by omega), rfl⟩)
            rw [hM_eq] at hMv
            rcases hMv with ⟨z, hz⟩ | ⟨z, hz⟩
            · exact ⟨st.done + idx, hmem_u, z, hz⟩
            · obtain ⟨z', hz'⟩ := hswap_uv 0
              simp only [zpow_zero, Equiv.Perm.coe_one, id] at hz'
              have hveq : st.done + n - 1 - idx = st.done + (n - 1 - idx) := by omega
              rw [hveq] at hz'
              refine ⟨st.done + (n - 1 - idx), hmem_v, z + z', ?_⟩
              rw [zpow_add, Equiv.Perm.mul_apply, hz', hz]
          · set i' := n - 1 - idx
            have hi' : i' < n / 2 := by omega
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hswap_vu⟩ :=
              equal_step_loop h₀ h₁ hx hy rfl hsz.symm hi'
            have hmem_u : st.done + i' ∈ S' :=
              Finset.mem_union_right S (Finset.mem_image.mpr ⟨i', Finset.mem_range.mpr (by omega), rfl⟩)
            have hmem_v : st.done + idx ∈ S' :=
              Finset.mem_union_right S (Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx, rfl⟩)
            rw [hM_eq] at hMv
            rcases hMv with ⟨z, hz⟩ | ⟨z, hz⟩
            · exact ⟨st.done + idx, hmem_v, z, hz⟩
            · obtain ⟨z', hz'⟩ := hswap_vu 0
              simp only [zpow_zero, Equiv.Perm.coe_one, id] at hz'
              have hveq : st.done + n - 1 - i' = st.done + idx := by omega
              rw [hveq] at hz'
              refine ⟨st.done + i', hmem_u, z + z', ?_⟩
              rw [zpow_add, Equiv.Perm.mul_apply, hz', hz]

theorem runCensusSteps_preserves {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (k0 k1 : StreamKind) (N : ℕ) (checkRatio : Bool) :
    ∀ n st, CensusInv h₀ h₁ k0 k1 N checkRatio st →
      CensusInv h₀ h₁ k0 k1 N checkRatio (runCensusSteps k0 k1 N checkRatio n st) := by
  intro n
  induction n with
  | zero => intro st h; exact h
  | succ n ih =>
    intro st h
    exact ih _ (censusStep_preserves h₀ h₁ k0 k1 N checkRatio st h)

theorem checkCensusChain_sound {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (k0 k1 : StreamKind) (N : ℕ) (checkRatio : Bool) :
    ∀ (st : CensusState) (chain : List (ℕ × CensusState)),
      CensusInv h₀ h₁ k0 k1 N checkRatio st →
      checkCensusChain k0 k1 N checkRatio st chain = true →
      CensusInv h₀ h₁ k0 k1 N checkRatio ((chain.getLast?.map Prod.snd).getD st) := by
  intro st chain
  induction chain generalizing st with
  | nil => intro hinv _; simpa using hinv
  | cons hd tl ih =>
    rcases hd with ⟨n, nxt⟩
    intro hinv hchk
    unfold checkCensusChain at hchk
    simp only [Bool.and_eq_true] at hchk
    have heq : runCensusSteps k0 k1 N checkRatio n st = nxt := censusStateBeq_eq hchk.1
    have hnxt : CensusInv h₀ h₁ k0 k1 N checkRatio nxt :=
      heq ▸ runCensusSteps_preserves h₀ h₁ k0 k1 N checkRatio n st hinv
    have htl := ih nxt hnxt hchk.2
    cases tl with
    | nil => simpa using hnxt
    | cons hd2 tl2 =>
      simp only [List.getLast?_cons_cons] at htl ⊢
      cases hgl : (hd2 :: tl2).getLast? with
      | none => simp [List.getLast?_eq_none_iff] at hgl
      | some p => simpa [hgl] using htl

/-- Initial `CensusInv` at `done = 0` with empty fronts and `S = ∅`. -/
theorem censusInit_inv {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (k0 k1 : StreamKind) (N : ℕ) (checkRatio : Bool)
    (hs0 : StreamValid τ₀ τ₁ false k0 0 0)
    (hs1 : StreamValid τ₀ τ₁ true k1 0 0) :
    CensusInv h₀ h₁ k0 k1 N checkRatio ⟨0, 0, 0, 0, 0, [], [], 0, 0, true, true, []⟩ := by
  refine ⟨rfl, rfl, hs0, hs1, ∅, by simp, rfl, by simp, by simp, by simp, by simp, by simp, ?_⟩
  intro v hbdd
  have := hbdd v (inComp_refl h₀ h₁ v)
  dsimp only at this
  omega

/-- **Complete Census Assembly Theorem**: once a `CensusState` satisfies `CensusInv` and
`censusSeparated N st = true`, the finset `S` of finished cycle maxima covers EVERY `v ≤ N`
(every `v ≤ N` lies in the `compPerm`-orbit of a UNIQUE `m ∈ S`). -/
theorem census_covers_all_le {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    {k0 k1 : StreamKind} {N : ℕ} {checkRatio : Bool} {st : CensusState}
    (hinv : CensusInv h₀ h₁ k0 k1 N checkRatio st)
    (hsep : censusSeparated N st = true) :
    ∃ S : Finset ℕ,
      S.card = st.eqVerts ∧
      (∀ m ∈ S, IsCycleMax h₀ h₁ m) ∧
      (∀ m₁ ∈ S, ∀ m₂ ∈ S, (∃ z : ℤ, (compPerm h₀ h₁ ^ z) m₁ = m₂) → m₁ = m₂) ∧
      (∀ v ≤ N, ∃! m, m ∈ S ∧ ∃ z : ℤ, (compPerm h₀ h₁ ^ z) m = v) ∧
      (∀ m ∈ S, ∃ L, 0 < L ∧ L ≤ st.maxLen ∧ (τ₀ ∘ τ₁)^[L] m = m) ∧
      (checkRatio = true → st.ratioOk = true → ∀ m ∈ S,
        m = 6 ∨ m = 47 ∨ (∀ z : ℤ, 0 < (compPerm h₀ h₁ ^ z) m ∧ 2 * m < 47 * (compPerm h₀ h₁ ^ z) m)) ∧
      (st.noOverLoop = true → ∀ m ∈ S, N < m →
        ∃ op ∈ st.overPaths, op.maxV = m ∧
          (∃ z : ℤ, (compPerm h₀ h₁ ^ z) m = op.ep0) ∧
          (∃ z : ℤ, (compPerm h₀ h₁ ^ z) m = op.ep1) ∧
          (τ₀ ∘ τ₁)^[op.edges + 1] m = m) ∧
      (∀ op ∈ st.overPaths, op.maxV ∈ S ∧ N < op.maxV ∧
        (∃ z : ℤ, (compPerm h₀ h₁ ^ z) op.maxV = op.ep0) ∧
        (∃ z : ℤ, (compPerm h₀ h₁ ^ z) op.maxV = op.ep1) ∧
        (τ₀ ∘ τ₁)^[op.edges + 1] op.maxV = op.maxV) := by
  unfold censusSeparated at hsep
  simp only [Bool.and_eq_true] at hsep
  obtain ⟨⟨hN_b, ha0⟩, ha1⟩ := hsep
  have hN : N < st.done := nat_lt_of_blt hN_b
  obtain ⟨hf0, hf1, hs0, hs1, S, _, hS_card, hS_max, hS_len, hS_rat, hS_over, hS_op, hS_comp⟩ := hinv
  refine ⟨S, hS_card, hS_max, ?_, ?_, hS_len, hS_rat, hS_over, hS_op⟩
  · intro m₁ hm1 m₂ hm2 ⟨z, hz⟩
    exact eq_of_isCycleMax_of_zpow h₀ h₁ (hS_max m₁ hm1) (hS_max m₂ hm2) hz
  · intro v hv
    have hbdd := component_lt_done_of_separated h₀ h₁ hN hf0 hf1 hs0 hs1 ha0 ha1 hv
    obtain ⟨m, hm, z, hz⟩ := hS_comp v hbdd
    refine ⟨m, ⟨hm, z, hz⟩, ?_⟩
    rintro m' ⟨hm', z', hz'⟩
    apply eq_of_isCycleMax_of_zpow h₀ h₁ (hS_max m' hm') (hS_max m hm) (z := -z + z')
    rw [zpow_add, Equiv.Perm.mul_apply, hz', ← hz, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id]

end TwoMirrors
