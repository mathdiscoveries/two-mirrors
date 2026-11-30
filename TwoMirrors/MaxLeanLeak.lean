/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors.PellGate
public import TwoMirrors.MaxLeanLeakEngine

import Mathlib.Tactic

/-!
# Pure-Kernel Soundness & Certified Leak Profiles (`MaxLeanLeak`)

Formalizes `leak x = |{n < x : x ≤ f n}|`, proves its exact step recurrence and constant-block
piecewise linearity, proves soundness of the binary divide-and-conquer verifier in
`MaxLeanLeakEngine`, and concludes:
- `leak_profile_100000`: exact leak profile on `[1, 100,000]` (Proposition 2, Item 3):
  `1 ≤ leak x ≤ 496`, maximum `496` at `x = 99,954`, and `leak x = 1` precisely at the 14
  integers `g_k, g_k + 1` for `k = 1..7`.
- `leak_profile_2000000`: extended leak profile on `[1, 2,000,000]` (matching `leak.out`):
  `1 ≤ leak x ≤ 2,258`, maximum `2,258` at `x = 1,994,266`, and `leak x = 1` precisely at the 18
  integers `g_k, g_k + 1` for `k = 1..9`.
-/

@[expose] public section

namespace TwoMirrors

/-- The leak across threshold `x`: number of `n < x` mapped by `f` to `≥ x`. -/
def leak (x : ℕ) : ℕ :=
  ((Finset.range x).filter (fun n => x ≤ f n)).card

theorem leak_zero : leak 0 = 0 := rfl

private theorem f_fInv (x : ℕ) : f (fInv x) = x := fEquiv.right_inv x
private theorem fInv_f (x : ℕ) : fInv (f x) = x := fEquiv.left_inv x

/-- If `fInv x < x`, then `fInv x` witnesses `1 ≤ leak x`. -/
theorem leak_pos_of_fInv_lt {x : ℕ} (h : fInv x < x) : 1 ≤ leak x := by
  unfold leak
  refine Finset.card_pos.mpr ⟨fInv x, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨h, ?_⟩
  rw [f_fInv]

/-- Exact unit-step recurrence for `leak` in `ℕ`. -/
theorem leak_succ_nat (x : ℕ) :
    leak (x + 1) + (if fInv x < x then 1 else 0) =
    leak x + (if x < f x then 1 else 0) := by
  unfold leak
  set Sx := (Finset.range x).filter (fun n => x ≤ f n)
  set Sx1 := (Finset.range x).filter (fun n => x + 1 ≤ f n)
  have hrange : (Finset.range (x + 1)).filter (fun n => x + 1 ≤ f n) =
      if x < f x then insert x Sx1 else Sx1 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl
  have hx_not_mem : x ∉ Sx1 := by
    intro hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    omega
  have hcard_top : ((Finset.range (x + 1)).filter (fun n => x + 1 ≤ f n)).card =
      Sx1.card + (if x < f x then 1 else 0) := by
    rw [hrange]
    split_ifs with hlt
    · rw [Finset.card_insert_of_notMem hx_not_mem]
    · simp
  have hsplit : Sx = if fInv x < x then insert (fInv x) Sx1 else Sx1 := by
    ext n
    split_ifs with hinv
    · simp only [Sx, Sx1, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hn, hfn⟩
        by_cases heq : f n = x
        · left
          have h1 := congrArg fInv heq
          rw [fInv_f] at h1
          exact h1
        · right
          exact ⟨hn, by omega⟩
      · rintro (rfl | ⟨hn, hfn⟩)
        · exact ⟨hinv, by rw [f_fInv]⟩
        · exact ⟨hn, by omega⟩
    · simp only [Sx, Sx1, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hn, hfn⟩
        refine ⟨hn, ?_⟩
        by_contra hlt
        have heq : f n = x := by omega
        have hn_eq : n = fInv x := by
          have h1 := congrArg fInv heq
          rw [fInv_f] at h1
          exact h1
        omega
      · rintro ⟨hn, hfn⟩
        exact ⟨hn, by omega⟩
  have hinv_not_mem : fInv x ∉ Sx1 := by
    intro hm
    rw [Finset.mem_filter] at hm
    rw [f_fInv] at hm
    omega
  have hcard_bot : Sx.card = Sx1.card + (if fInv x < x then 1 else 0) := by
    rw [hsplit]
    split_ifs with hinv
    · rw [Finset.card_insert_of_notMem hinv_not_mem]
    · simp
  omega

/-- On an interval `[a, b)` where both `(mirrorD x, f x)` and `(mirrorA x, fInv x)` stay inside
fixed blocks `(m₁, s₁)` and `(s₂, m₂)`, the predicates `x < f x` and `fInv x < x` are constant. -/
theorem block_signs_const {a b m₁ s₁ s₂ m₂ : ℕ}
    (hm1_lo : 2 * m₁ * m₁ ≤ a) (hm1_hi : b ≤ 2 * (m₁ + 1) * (m₁ + 1))
    (hs1_lo : s₁ * s₁ + (b - 1) ≤ (2 * m₁ + 1) * (2 * m₁ + 1))
    (hs1_hi : (2 * m₁ + 1) * (2 * m₁ + 1) < (s₁ + 1) * (s₁ + 1) + a)
    (hs2_lo : s₂ * s₂ ≤ a) (hs2_hi : b ≤ (s₂ + 1) * (s₂ + 1))
    (hm2_lo : 2 * m₂ * m₂ + (b - 1) ≤ 2 * s₂ * (s₂ + 1))
    (hm2_hi : 2 * s₂ * (s₂ + 1) < 2 * (m₂ + 1) * (m₂ + 1) + a) :
    ∀ x, a ≤ x → x < b →
      (x < f x ↔ (2 * m₁ + 1) * (2 * m₁ + 1) < 2 * s₁ * (s₁ + 1)) ∧
      (fInv x < x ↔ (2 * m₂ + 1) * (2 * m₂ + 1) < 2 * s₂ * (s₂ + 1)) := by
  intro x hax hxb
  have hD_lo : 2 * m₁ ^ 2 ≤ x := by nlinarith
  have hD_hi : x < 2 * (m₁ + 1) ^ 2 := by nlinarith
  have hDx : mirrorD x = (2 * m₁ + 1) ^ 2 - x := mirrorD_eq_of_mem_block hD_lo hD_hi
  have hx_le_d1 : x ≤ (2 * m₁ + 1) ^ 2 := by
    have : 2 * (m₁ + 1) ^ 2 = 2 * m₁ ^ 2 + 4 * m₁ + 2 := by ring
    have : (2 * m₁ + 1) ^ 2 = 4 * m₁ ^ 2 + 4 * m₁ + 1 := by ring
    omega
  have hS1_lo : s₁ ^ 2 ≤ mirrorD x := by
    rw [hDx]
    have h1 : (2 * m₁ + 1) ^ 2 = (2 * m₁ + 1) * (2 * m₁ + 1) := by ring
    have h2 : s₁ ^ 2 = s₁ * s₁ := by ring
    omega
  have hS1_hi : mirrorD x < (s₁ + 1) ^ 2 := by
    rw [hDx]
    have h1 : (2 * m₁ + 1) ^ 2 = (2 * m₁ + 1) * (2 * m₁ + 1) := by ring
    have h2 : (s₁ + 1) ^ 2 = (s₁ + 1) * (s₁ + 1) := by ring
    omega
  have hfx : f x = 2 * s₁ * (s₁ + 1) - mirrorD x := by
    change mirrorA (mirrorD x) = _
    exact mirrorA_eq_of_mem_block hS1_lo hS1_hi
  have hDx_le_a1 : mirrorD x ≤ 2 * s₁ * (s₁ + 1) := by
    have : (s₁ + 1) ^ 2 = s₁ ^ 2 + 2 * s₁ + 1 := by ring
    have : 2 * s₁ * (s₁ + 1) = 2 * s₁ ^ 2 + 2 * s₁ := by ring
    omega
  have hA_lo : s₂ ^ 2 ≤ x := by nlinarith
  have hA_hi : x < (s₂ + 1) ^ 2 := by nlinarith
  have hAx : mirrorA x = 2 * s₂ * (s₂ + 1) - x := mirrorA_eq_of_mem_block hA_lo hA_hi
  have hx_le_a2 : x ≤ 2 * s₂ * (s₂ + 1) := by
    have : (s₂ + 1) ^ 2 = s₂ ^ 2 + 2 * s₂ + 1 := by ring
    have : 2 * s₂ * (s₂ + 1) = 2 * s₂ ^ 2 + 2 * s₂ := by ring
    omega
  have hM2_lo : 2 * m₂ ^ 2 ≤ mirrorA x := by
    rw [hAx]
    have h2 : 2 * m₂ ^ 2 = 2 * m₂ * m₂ := by ring
    omega
  have hM2_hi : mirrorA x < 2 * (m₂ + 1) ^ 2 := by
    rw [hAx]
    have h2 : 2 * (m₂ + 1) ^ 2 = 2 * (m₂ + 1) * (m₂ + 1) := by ring
    omega
  have hfinvx : fInv x = (2 * m₂ + 1) ^ 2 - mirrorA x := by
    change mirrorD (mirrorA x) = _
    exact mirrorD_eq_of_mem_block hM2_lo hM2_hi
  have hAx_le_d2 : mirrorA x ≤ (2 * m₂ + 1) ^ 2 := by
    have : 2 * (m₂ + 1) ^ 2 = 2 * m₂ ^ 2 + 4 * m₂ + 2 := by ring
    have : (2 * m₂ + 1) ^ 2 = 4 * m₂ ^ 2 + 4 * m₂ + 1 := by ring
    omega
  have hsq1 : (2 * m₁ + 1) ^ 2 = (2 * m₁ + 1) * (2 * m₁ + 1) := by ring
  have hsq2 : (2 * m₂ + 1) ^ 2 = (2 * m₂ + 1) * (2 * m₂ + 1) := by ring
  constructor <;> omega

theorem leak_const_of_slope_zero {a b : ℕ}
    (h : ∀ x, a ≤ x → x < b → (x < f x ↔ fInv x < x)) :
    ∀ k ≤ b - a, leak (a + k) = leak a := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := leak_succ_nat (a + k)
    have hiff := h (a + k) (by omega) (by omega)
    have hih := ih (by omega)
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    by_cases hlt : a + k < f (a + k)
    · have hinv : fInv (a + k) < a + k := hiff.mp hlt
      simp only [hlt, hinv, ite_true] at hstep
      omega
    · have hinv : ¬ fInv (a + k) < a + k := fun hi => hlt (hiff.mpr hi)
      simp only [hlt, hinv, ite_false] at hstep
      omega

theorem leak_inc_of_slope_pos {a b : ℕ}
    (h : ∀ x, a ≤ x → x < b → x < f x ∧ ¬ fInv x < x) :
    ∀ k ≤ b - a, leak (a + k) = leak a + k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := leak_succ_nat (a + k)
    obtain ⟨hlt, hinv⟩ := h (a + k) (by omega) (by omega)
    have hih := ih (by omega)
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    simp only [hlt, hinv, ite_true, ite_false] at hstep
    omega

theorem leak_dec_of_slope_neg {a b : ℕ}
    (h : ∀ x, a ≤ x → x < b → ¬ x < f x ∧ fInv x < x) :
    ∀ k ≤ b - a, leak (a + k) + k = leak a := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := leak_succ_nat (a + k)
    obtain ⟨hlt, hinv⟩ := h (a + k) (by omega) (by omega)
    have hih := ih (by omega)
    rw [show a + (k + 1) = (a + k) + 1 by omega]
    simp only [hlt, hinv, ite_true, ite_false] at hstep
    omega

/-! ### Soundness of the binary divide-and-conquer leak verifier -/

private theorem lt_of_blt {x y : ℕ} (h : Nat.blt x y = true) : x < y := by
  simpa [Nat.blt_eq] using h

private theorem le_of_ble {x y : ℕ} (h : Nat.ble x y = true) : x ≤ y := by
  simpa [Nat.ble_eq] using h

private theorem not_lt_of_blt_false {x y : ℕ} (h : Nat.blt x y = false) : ¬ x < y := by
  intro hlt
  have : Nat.blt x y = true := Nat.blt_eq.mpr hlt
  rw [this] at h; cases h

private theorem gt_of_ble_false {x y : ℕ} (h : Nat.ble x y = false) : y < x := by
  have : ¬ x ≤ y := by
    intro hle
    have : Nat.ble x y = true := Nat.ble_eq.mpr hle
    rw [this] at h; cases h
  omega

/-- Semantic validity of a verified `LeakSeg`. -/
def LeakSegValid (maxCap maxPos : ℕ) (s : LeakSeg) : Prop :=
  s.ok = true →
  s.a ≤ s.b ∧
  (leak s.a = s.curA →
    leak s.b = s.curB ∧
    (∀ x, s.a + 1 ≤ x → x ≤ s.b → 1 ≤ leak x) ∧
    (∀ x, s.a + 1 ≤ x → x ≤ s.b → leak x ≤ maxCap) ∧
    (s.hitMax = true → s.a + 1 ≤ maxPos ∧ maxPos ≤ s.b ∧ leak maxPos = maxCap) ∧
    (∀ x, s.a + 1 ≤ x → x ≤ s.b → (leak x = 1 ↔ x ∈ s.leak1)) ∧
    (∀ y ∈ s.leak1, s.a + 1 ≤ y ∧ y ≤ s.b))

theorem evalLeakLeaf_valid (maxCap maxPos word : ℕ) :
    LeakSegValid maxCap maxPos (evalLeakLeaf maxCap maxPos word) := by
  unfold evalLeakLeaf LeakSegValid
  dsimp only
  set mask := 0xffffff
  set a := word &&& mask
  set w1 := word >>> 24
  set b := w1 &&& mask
  set w2 := w1 >>> 24
  set curA := w2 &&& mask
  set w3 := w2 >>> 24
  set curB := w3 &&& mask
  set w4 := w3 >>> 24
  set m1 := w4 &&& mask
  set w5 := w4 >>> 24
  set s1 := w5 &&& mask
  set w6 := w5 >>> 24
  set s2 := w6 &&& mask
  set m2 := (w6 >>> 24) &&& mask
  set d1 := (2 * m1 + 1) * (2 * m1 + 1)
  set a2 := 2 * s2 * (s2 + 1)
  set valid :=
    Nat.blt a b &&
    Nat.ble (2 * m1 * m1) a && Nat.ble b (2 * (m1 + 1) * (m1 + 1)) &&
    Nat.ble (s1 * s1 + (b - 1)) d1 && Nat.blt d1 ((s1 + 1) * (s1 + 1) + a) &&
    Nat.ble (s2 * s2) a && Nat.ble b ((s2 + 1) * (s2 + 1)) &&
    Nat.ble (2 * m2 * m2 + (b - 1)) a2 && Nat.blt a2 (2 * (m2 + 1) * (m2 + 1) + a)
  cases hval : valid
  · simp only [Bool.not_false, ite_true]
    intro hc; cases hc
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    simp only [valid, Bool.and_eq_true] at hval
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hab_b, hm1_lo_b⟩, hm1_hi_b⟩, hs1_lo_b⟩, hs1_hi_b⟩, hs2_lo_b⟩, hs2_hi_b⟩, hm2_lo_b⟩, hm2_hi_b⟩ := hval
    have hab : a < b := lt_of_blt hab_b
    have hsigns := block_signs_const
      (le_of_ble hm1_lo_b) (le_of_ble hm1_hi_b)
      (le_of_ble hs1_lo_b) (lt_of_blt hs1_hi_b)
      (le_of_ble hs2_lo_b) (le_of_ble hs2_hi_b)
      (le_of_ble hm2_lo_b) (lt_of_blt hm2_hi_b)
    set L := b - a
    set fUp := Nat.blt d1 (2 * s1 * (s1 + 1))
    set fInvDn := Nat.blt ((2 * m2 + 1) * (2 * m2 + 1)) a2
    cases hslope0 : Bool.beq fUp fInvDn
    · simp only [Bool.false_eq_true, ite_false]
      cases hfup : fUp
      · -- Slope -1: fUp = false, fInvDn = true
        simp only [Bool.false_eq_true, ite_false]
        have hfinv_t : fInvDn = true := by
          cases hi : fInvDn
          · rw [hfup, hi] at hslope0; cases hslope0
          · rfl
        have hdec : ∀ k ≤ b - a, leak (a + k) + k = leak a := by
          apply leak_dec_of_slope_neg
          intro x hax hxb
          have hs := hsigns x hax hxb
          exact ⟨fun h => not_lt_of_blt_false hfup (hs.1.mp h),
                 hs.2.mpr (lt_of_blt hfinv_t)⟩
        intro hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨hcb_b, hcb1_b⟩, hcap_b⟩ := hok
        have hcb : curB + L = curA := Nat.eq_of_beq_eq_true hcb_b
        have hcb1 : 1 ≤ curB := le_of_ble hcb1_b
        have hcap : curA - 1 ≤ maxCap := le_of_ble hcap_b
        refine ⟨le_of_lt hab, fun hca => ?_⟩
        have hseg : ∀ x, a + 1 ≤ x → x ≤ b → leak x + (x - a) = curA := by
          intro x hx1 hx2
          have := hdec (x - a) (by omega)
          rw [Nat.add_sub_cancel' (by omega), hca] at this
          exact this
        refine ⟨by have := hseg b (by omega) (le_refl _); omega,
                fun x hx1 hx2 => by have := hseg x hx1 hx2; omega,
                fun x hx1 hx2 => by have := hseg x hx1 hx2; omega,
                ?_, ?_, ?_⟩
        · intro hhm
          simp only [Bool.and_eq_true] at hhm
          obtain ⟨⟨h1, h2⟩, h3⟩ := hhm
          have ha1 : a < maxPos := lt_of_blt h1
          have ha2 : maxPos ≤ b := le_of_ble h2
          have ha3 : curA - (maxPos - a) = maxCap := Nat.eq_of_beq_eq_true h3
          have := hseg maxPos (by omega) ha2
          exact ⟨by omega, ha2, by omega⟩
        · intro x hx1 hx2
          have hx := hseg x hx1 hx2
          cases hhit : (Nat.ble curB 1 && Nat.ble 2 curA)
          · simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, iff_false]
            simp only [Bool.and_eq_false_iff] at hhit
            rcases hhit with h1 | h2
            · have := gt_of_ble_false h1; omega
            · have := gt_of_ble_false h2; omega
          · simp only [ite_true, List.mem_singleton]
            simp only [Bool.and_eq_true] at hhit
            have := le_of_ble hhit.1
            have := le_of_ble hhit.2
            omega
        · intro y hy
          cases hhit : (Nat.ble curB 1 && Nat.ble 2 curA)
          · simp [hhit] at hy
          · simp only [hhit, ite_true, List.mem_singleton] at hy
            simp only [Bool.and_eq_true] at hhit
            have := le_of_ble hhit.1
            have := le_of_ble hhit.2
            omega
      · -- Slope +1: fUp = true, fInvDn = false
        simp only [ite_true]
        have hfinv_f : fInvDn = false := by
          cases hi : fInvDn
          · rfl
          · rw [hfup, hi] at hslope0; cases hslope0
        have hinc : ∀ k ≤ b - a, leak (a + k) = leak a + k := by
          apply leak_inc_of_slope_pos
          intro x hax hxb
          have hs := hsigns x hax hxb
          exact ⟨hs.1.mpr (lt_of_blt hfup),
                 fun h => not_lt_of_blt_false hfinv_f (hs.2.mp h)⟩
        intro hok
        simp only [Bool.and_eq_true] at hok
        have hcb : curB = curA + L := Nat.eq_of_beq_eq_true hok.1
        have hcap : curB ≤ maxCap := le_of_ble hok.2
        refine ⟨le_of_lt hab, fun hca => ?_⟩
        have hseg : ∀ x, a + 1 ≤ x → x ≤ b → leak x = curA + (x - a) := by
          intro x hx1 hx2
          have := hinc (x - a) (by omega)
          rw [Nat.add_sub_cancel' (by omega), hca] at this
          exact this
        refine ⟨by have := hseg b (by omega) (le_refl _); omega,
                fun x hx1 hx2 => by have := hseg x hx1 hx2; omega,
                fun x hx1 hx2 => by have := hseg x hx1 hx2; omega,
                ?_, ?_, ?_⟩
        · intro hhm
          simp only [Bool.and_eq_true] at hhm
          obtain ⟨⟨h1, h2⟩, h3⟩ := hhm
          have ha1 : a < maxPos := lt_of_blt h1
          have ha2 : maxPos ≤ b := le_of_ble h2
          have ha3 : curA + (maxPos - a) = maxCap := Nat.eq_of_beq_eq_true h3
          have := hseg maxPos (by omega) ha2
          exact ⟨by omega, ha2, by omega⟩
        · intro x hx1 hx2
          have hx := hseg x hx1 hx2
          cases hc0 : Nat.beq curA 0
          · simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, iff_false]
            have := Nat.ne_of_beq_eq_false hc0; omega
          · simp only [ite_true, List.mem_singleton]
            have := Nat.eq_of_beq_eq_true hc0; omega
        · intro y hy
          cases hc0 : Nat.beq curA 0
          · simp [hc0] at hy
          · simp only [hc0, ite_true, List.mem_singleton] at hy; omega
    · -- Slope 0: fUp = fInvDn
      simp only [ite_true]
      have hfeq : fUp = fInvDn := by
        cases h1 : fUp
        · cases h2 : fInvDn
          · rfl
          · rw [h1, h2] at hslope0; cases hslope0
        · cases h2 : fInvDn
          · rw [h1, h2] at hslope0; cases hslope0
          · rfl
      have hconst : ∀ k ≤ b - a, leak (a + k) = leak a := by
        apply leak_const_of_slope_zero
        intro x hax hxb
        have hs := hsigns x hax hxb
        have hiff : (d1 < 2 * s1 * (s1 + 1)) ↔ ((2 * m2 + 1) * (2 * m2 + 1) < a2) := by
          constructor <;> intro h
          · have hf : fUp = true := Nat.blt_eq.mpr h
            rw [hf] at hfeq
            exact lt_of_blt hfeq.symm
          · have hi : fInvDn = true := Nat.blt_eq.mpr h
            rw [hi] at hfeq
            exact lt_of_blt hfeq
        exact hs.1.trans (hiff.trans hs.2.symm)
      intro hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨hcb_b, hca1_b⟩, hcap_b⟩, hl1_b⟩ := hok
      have hcb : curB = curA := Nat.eq_of_beq_eq_true hcb_b
      have hca1 : 1 ≤ curA := le_of_ble hca1_b
      have hcap : curA ≤ maxCap := le_of_ble hcap_b
      refine ⟨le_of_lt hab, fun hca => ?_⟩
      have hseg : ∀ x, a + 1 ≤ x → x ≤ b → leak x = curA := by
        intro x hx1 hx2
        have := hconst (x - a) (by omega)
        rw [Nat.add_sub_cancel' (by omega), hca] at this
        exact this
      refine ⟨(hseg b (by omega) (le_refl _)).trans hcb.symm,
              fun x hx1 hx2 => by rw [hseg x hx1 hx2]; exact hca1,
              fun x hx1 hx2 => by rw [hseg x hx1 hx2]; exact hcap,
              ?_, ?_, ?_⟩
      · intro hhm
        simp only [Bool.and_eq_true] at hhm
        obtain ⟨⟨h1, h2⟩, h3⟩ := hhm
        have ha1 : a < maxPos := lt_of_blt h1
        have ha2 : maxPos ≤ b := le_of_ble h2
        have ha3 : curA = maxCap := Nat.eq_of_beq_eq_true h3
        exact ⟨by omega, ha2, (hseg maxPos (by omega) ha2).trans ha3⟩
      · intro x hx1 hx2
        rw [hseg x hx1 hx2]
        cases hc1 : Nat.beq curA 1
        · simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, iff_false]
          exact Nat.ne_of_beq_eq_false hc1
        · simp only [ite_true, List.mem_singleton]
          have h1 : curA = 1 := Nat.eq_of_beq_eq_true hc1
          simp only [hc1, Bool.not_true, Bool.false_or] at hl1_b
          have hL1 : L = 1 := Nat.eq_of_beq_eq_true hl1_b
          omega
      · intro y hy
        cases hc1 : Nat.beq curA 1
        · simp [hc1] at hy
        · simp only [hc1, ite_true, List.mem_singleton] at hy; omega

theorem mergeLeak_valid {maxCap maxPos : ℕ} {sL sR : LeakSeg}
    (hL : LeakSegValid maxCap maxPos sL) (hR : LeakSegValid maxCap maxPos sR) :
    LeakSegValid maxCap maxPos (mergeLeak sL sR) := by
  unfold mergeLeak LeakSegValid
  intro hok
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hokL, hokR⟩, hba_b⟩, hcb_b⟩ := hok
  have hba : sL.b = sR.a := Nat.eq_of_beq_eq_true hba_b
  have hcb : sL.curB = sR.curA := Nat.eq_of_beq_eq_true hcb_b
  obtain ⟨hleL, hfL⟩ := hL hokL
  obtain ⟨hleR, hfR⟩ := hR hokR
  refine ⟨by omega, fun hca => ?_⟩
  obtain ⟨hbL, hminL, hmaxL, hhmL, hl1L, hdomL⟩ := hfL hca
  have hcaR : leak sR.a = sR.curA := by rw [← hba, hbL, hcb]
  obtain ⟨hbR, hminR, hmaxR, hhmR, hl1R, hdomR⟩ := hfR hcaR
  refine ⟨hbR, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    by_cases hxb : x ≤ sL.b
    · exact hminL x hx1 hxb
    · exact hminR x (by omega) hx2
  · intro x hx1 hx2
    by_cases hxb : x ≤ sL.b
    · exact hmaxL x hx1 hxb
    · exact hmaxR x (by omega) hx2
  · intro hhm
    simp only [Bool.or_eq_true] at hhm
    rcases hhm with h1 | h2
    · obtain ⟨p1, p2, p3⟩ := hhmL h1; exact ⟨p1, by omega, p3⟩
    · obtain ⟨p1, p2, p3⟩ := hhmR h2; exact ⟨by omega, p2, p3⟩
  · intro x hx1 hx2
    rw [List.mem_append]
    by_cases hxb : x ≤ sL.b
    · rw [hl1L x hx1 hxb]
      constructor
      · intro hx; exact Or.inl hx
      · rintro (hx | hx)
        · exact hx
        · have := hdomR x hx; omega
    · rw [hl1R x (by omega) hx2]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (hx | hx)
        · have := hdomL x hx; omega
        · exact hx
  · intro y hy
    rw [List.mem_append] at hy
    rcases hy with h1 | h2
    · have := hdomL y h1; omega
    · have := hdomR y h2; omega

theorem evalLeakTree_valid (maxCap maxPos : ℕ) :
    ∀ d count packed : ℕ, LeakSegValid maxCap maxPos (evalLeakTree maxCap maxPos d count packed) := by
  intro d
  induction d with
  | zero =>
    intro count packed
    exact evalLeakLeaf_valid maxCap maxPos packed
  | succ d ih =>
    intro count packed
    unfold evalLeakTree
    dsimp only
    split_ifs
    · exact ih count packed
    · exact mergeLeak_valid (ih _ _) (ih _ _)

theorem checkLeak_sound {d count N maxCap maxPos packed : ℕ} {exp1 : List ℕ}
    (h : checkLeak d count N maxCap maxPos packed exp1 = true) :
    (∀ x, 1 ≤ x → x ≤ N → 1 ≤ leak x) ∧
    (∀ x, 1 ≤ x → x ≤ N → leak x ≤ maxCap) ∧
    (1 ≤ maxPos ∧ maxPos ≤ N ∧ leak maxPos = maxCap) ∧
    (∀ x, 1 ≤ x → x ≤ N → (leak x = 1 ↔ x ∈ exp1)) := by
  unfold checkLeak at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hok, ha0_b⟩, hbN_b⟩, hca0_b⟩, hhm⟩, hl1_b⟩ := h
  have ha0 : (evalLeakTree maxCap maxPos d count packed).a = 0 := Nat.eq_of_beq_eq_true ha0_b
  have hbN : (evalLeakTree maxCap maxPos d count packed).b = N := Nat.eq_of_beq_eq_true hbN_b
  have hca0 : (evalLeakTree maxCap maxPos d count packed).curA = 0 := Nat.eq_of_beq_eq_true hca0_b
  have hl1 : (evalLeakTree maxCap maxPos d count packed).leak1 = exp1 := eq_of_beq hl1_b
  obtain ⟨_, hf⟩ := evalLeakTree_valid maxCap maxPos d count packed hok
  have hca : leak (evalLeakTree maxCap maxPos d count packed).a =
      (evalLeakTree maxCap maxPos d count packed).curA := by
    rw [ha0, hca0, leak_zero]
  obtain ⟨_, hmin, hmax, hhmW, hmem, _⟩ := hf hca
  rw [ha0, hbN] at hmin hmax hhmW hmem
  rw [hl1] at hmem
  exact ⟨hmin, hmax, hhmW hhm, hmem⟩

/-! ### Pure-kernel certified leak profiles -/

/-- **Proposition 2 (Item 3)**: Exact leak profile on `[1, 100,000]` certified in Lean 4's pure kernel:
- `leak x ≥ 1` for every `x ∈ [1, 100,000]` (zero `leak = 0` values),
- `leak x ≤ 496` for every `x ∈ [1, 100,000]`, with maximum `496` attained at `x = 99,954`,
- `leak x = 1` occurs at precisely the 14 integers `g_k` and `g_k + 1` (`k = 1..7`). -/
theorem leak_profile_100000 :
    (∀ x, 1 ≤ x → x ≤ 100000 → 1 ≤ leak x) ∧
    (∀ x, 1 ≤ x → x ≤ 100000 → leak x ≤ 496) ∧
    (1 ≤ 99954 ∧ 99954 ≤ 100000 ∧ leak 99954 = 496) ∧
    (∀ x, 1 ≤ x → x ≤ 100000 → (leak x = 1 ↔ x ∈ leak1List100k)) :=
  checkLeak_sound checkLeak_100k_ok

/-- `leak1List100k` consists precisely of `pellG k` and `pellG k + 1` for `k = 0..6`. -/
theorem leak1List100k_eq_pellG :
    leak1List100k =
      [pellG 0, pellG 0 + 1, pellG 1, pellG 1 + 1, pellG 2, pellG 2 + 1,
       pellG 3, pellG 3 + 1, pellG 4, pellG 4 + 1, pellG 5, pellG 5 + 1,
       pellG 6, pellG 6 + 1] := by
  decide

/-- Extended leak profile on `[1, 2,000,000]` (matching `leak.out`) certified in Lean 4's pure kernel:
- `leak x ≥ 1` everywhere, maximum `2,258` attained at `x = 1,994,266`,
- `leak x = 1` at precisely the 18 integers `g_k` and `g_k + 1` (`k = 1..9`). -/
theorem leak_profile_2000000 :
    (∀ x, 1 ≤ x → x ≤ 2000000 → 1 ≤ leak x) ∧
    (∀ x, 1 ≤ x → x ≤ 2000000 → leak x ≤ 2258) ∧
    (1 ≤ 1994266 ∧ 1994266 ≤ 2000000 ∧ leak 1994266 = 2258) ∧
    (∀ x, 1 ≤ x → x ≤ 2000000 → (leak x = 1 ↔ x ∈ leak1List2M)) :=
  checkLeak_sound checkLeak_2M_ok

/-- `leak1List2M` consists precisely of `pellG k` and `pellG k + 1` for `k = 0..8`. -/
theorem leak1List2M_eq_pellG :
    leak1List2M =
      [pellG 0, pellG 0 + 1, pellG 1, pellG 1 + 1, pellG 2, pellG 2 + 1,
       pellG 3, pellG 3 + 1, pellG 4, pellG 4 + 1, pellG 5, pellG 5 + 1,
       pellG 6, pellG 6 + 1, pellG 7, pellG 7 + 1, pellG 8, pellG 8 + 1] := by
  decide

end TwoMirrors
