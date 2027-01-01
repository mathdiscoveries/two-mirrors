/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors.Defs

import Mathlib.Tactic

/-!
# The Pell Gate Lemma, Uniqueness of Any Runaway Orbit, and Pronic-Pairing Equivalence

Formalizes Section 6 and the Phase-4 Lemmas 1 & 2 of `XO01` (Two Mirrors):
- The Pell recurrence `(pellS k, pellM k)` with `(pellS k)^2 - 2*(pellM k)^2 = (-1)^(k+1)`
  and strictly increasing Pell levels `pellG k = min (pellS k ^ 2) (2 * pellM k ^ 2)`
  (`1, 8, 49, 288, 1681, ...`).
- `pell_gate_lemma`: At every Pell level `g = min (s^2) (2*m^2)`, there is a unique
  `x < g` with `g ≤ f x`, a unique `y ≥ g` with `f y < g`, and `g` lies in the `ℤ`-orbit
  of both `x` and `y`.
- `orbit_separated_by_pell_gate`: Every `n` outside the `ℤ`-orbit of `g` stays wholly in
  `[0, g)` or wholly in `[g, ∞)` under all iterates of `f` and `f⁻¹`.
- `at_most_one_infinite_orbit`: Any two non-periodic starts lie in the same `ℤ`-orbit of `f`.
- `all_below_periodic_iff_gate_periodic`: `(∀ n < g, IsPeriodic f n) ↔ IsPeriodic f g`.
- `all_periodic_iff_every_pronic_pairs` and `at_most_one_unpaired_pronic`: Every orbit is
  periodic iff every pronic pairs with a second pronic under alternating `D, A, D, ...`,
  and at most one pronic can fail to pair.
- Unconditional concrete periodicity certificates for `g = 1, 8, 49, 288, 1681` (gate
  returns computed in the kernel, such as `f^[92] 1681 = 1681`), from which Gate Reduction
  proves `∀ n < 288, IsPeriodic f n` and `∀ n < 1681, IsPeriodic f n`.
-/

@[expose] public section

namespace TwoMirrors

/-! ### Pell recurrence and Pell levels -/

/-- The Pell recurrence `(1, 1)`, `(s, m) ↦ (s + 2*m, s + m)` generating all positive
solutions of `s^2 - 2*m^2 = ±1`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let p := pellPair k
    (p.1 + 2 * p.2, p.1 + p.2)

/-- The `s`-coordinate of the `k`-th Pell solution (`1, 3, 7, 17, 41, ...`). -/
def pellS (k : ℕ) : ℕ := (pellPair k).1

/-- The `m`-coordinate of the `k`-th Pell solution (`1, 2, 5, 12, 29, ...`). -/
def pellM (k : ℕ) : ℕ := (pellPair k).2

/-- The `k`-th Pell level `g_k = min (s_k^2) (2*m_k^2)` (`1, 8, 49, 288, 1681, ...`). -/
def pellG (k : ℕ) : ℕ := min (pellS k ^ 2) (2 * pellM k ^ 2)

theorem pellS_zero : pellS 0 = 1 := rfl
theorem pellM_zero : pellM 0 = 1 := rfl
theorem pellS_succ (k : ℕ) : pellS (k + 1) = pellS k + 2 * pellM k := rfl
theorem pellM_succ (k : ℕ) : pellM (k + 1) = pellS k + pellM k := rfl

theorem pellS_pos (k : ℕ) : 1 ≤ pellS k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pellS_succ]; omega

theorem pellM_pos (k : ℕ) : 1 ≤ pellM k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pellM_succ]; omega

/-- Pell identity: `(pellS k : ℤ)^2 - 2*(pellM k : ℤ)^2 = (-1)^(k + 1)`. -/
theorem pell_eq (k : ℕ) :
    (pellS k : ℤ) ^ 2 - 2 * (pellM k : ℤ) ^ 2 = (-1 : ℤ) ^ (k + 1) := by
  induction k with
  | zero => norm_num [pellS_zero, pellM_zero]
  | succ k ih =>
    rw [pellS_succ, pellM_succ]
    push_cast
    calc
      ((pellS k : ℤ) + 2 * (pellM k : ℤ)) ^ 2 - 2 * ((pellS k : ℤ) + (pellM k : ℤ)) ^ 2
          = -((pellS k : ℤ) ^ 2 - 2 * (pellM k : ℤ) ^ 2) := by ring
      _ = -((-1 : ℤ) ^ (k + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 1 + 1) := by rw [pow_succ]; ring

/-- Every Pell pair satisfies the `±1` Pell equation. -/
theorem pell_eq_pm_one (k : ℕ) :
    (pellS k : ℤ) ^ 2 - 2 * (pellM k : ℤ) ^ 2 = 1 ∨
    (pellS k : ℤ) ^ 2 - 2 * (pellM k : ℤ) ^ 2 = -1 := by
  rw [pell_eq k]
  rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    rw [hr, show r + r = 2 * r by omega, pow_mul]
    norm_num
  · right
    rw [hr, pow_succ, pow_mul]
    norm_num

/-- The Pell levels `pellG k` are strictly increasing (`1 < 8 < 49 < 288 < ...`). -/
theorem pellG_strictMono : StrictMono pellG := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hs : 1 ≤ pellS k := pellS_pos k
  have hm : 1 ≤ pellM k := pellM_pos k
  have hs_lt : pellS k < pellS (k + 1) := by rw [pellS_succ]; omega
  have hm_lt : pellM k < pellM (k + 1) := by rw [pellM_succ]; omega
  unfold pellG
  simp only [lt_min_iff, min_lt_iff]
  exact ⟨Or.inl (by nlinarith), Or.inr (by nlinarith)⟩

/-- Pell levels are unbounded above. -/
theorem exists_pellG_gt (N : ℕ) : ∃ k : ℕ, N < pellG k :=
  ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (pellG_strictMono.id_le (N + 1))⟩

/-- First five Pell levels: `1, 8, 49, 288, 1681`. -/
theorem pellG_values :
    pellG 0 = 1 ∧ pellG 1 = 8 ∧ pellG 2 = 49 ∧ pellG 3 = 288 ∧ pellG 4 = 1681 := by
  decide

/-! ### Orbit-invariance and single-door crossing helpers -/

/-- Periodicity is invariant along any `ℤ`-orbit of `f`. -/
theorem isPeriodic_of_zpow {a b : ℕ} {z : ℤ} (h : (fEquiv ^ z) a = b)
    (ha : IsPeriodic f a) : IsPeriodic f b := by
  rcases ha with ⟨L, hL, hfix⟩
  refine ⟨L, hL, ?_⟩
  rw [← fEquiv_zpow_natCast, ← h, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, fEquiv_zpow_natCast, hfix]

/-- Periodicity is equivalent for any two points in the same `ℤ`-orbit of `f`. -/
theorem isPeriodic_iff_of_zpow {a b : ℕ} {z : ℤ} (h : (fEquiv ^ z) a = b) :
    IsPeriodic f a ↔ IsPeriodic f b :=
  ⟨isPeriodic_of_zpow h,
   isPeriodic_of_zpow (z := -z) (by rw [← h, ← Equiv.Perm.mul_apply, ← zpow_add]; simp)⟩

/-- General single-door return lemma: for any permutation `e` of `ℕ` and threshold `g`,
if `x₀` is the unique exit from `[0, g)` and `y₀ ≥ g` is the unique entrance into `[0, g)`,
then the forward orbit of `e y₀` must hit `x₀` in finitely many steps. -/
private theorem single_door_connects {e : Equiv.Perm ℕ} {g x₀ y₀ : ℕ}
    (hy₀ : g ≤ y₀)
    (hx_uniq : ∀ x < g, g ≤ e x ↔ x = x₀)
    (hy_uniq : ∀ y, g ≤ y → (e y < g ↔ y = y₀)) :
    ∃ k : ℕ, (e ^ k) (e y₀) = x₀ := by
  by_contra hno
  push Not at hno
  have hstay : ∀ k : ℕ, (e ^ k) (e y₀) < g := by
    intro k
    induction k with
    | zero => exact (hy_uniq y₀ hy₀).mpr rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_contra hge
      push Not at hge
      exact hno k ((hx_uniq _ ih).mp hge)
  obtain ⟨L, hL, hfix⟩ := periodic_of_bdd_orbit hstay
  have hpow : ∀ m x, (e ^ m) x = e^[m] x := by
    intro m x
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
  cases L with
  | zero => omega
  | succ L' =>
    rw [← hpow, pow_succ', Equiv.Perm.mul_apply] at hfix
    have heq : (e ^ L') (e y₀) = y₀ := e.injective hfix
    have hlt : y₀ < g := heq ▸ hstay L'
    omega

/-! ### The Pell Gate Lemma (both sign cases) -/

/-- Case `s^2 = 2*m^2 + 1` of the Pell Gate Lemma (`g = 2*m^2`):
- the unique exit below `g` is `x₀ = mirrorD ((s - 1)^2)`, with `f x₀ = g`;
- the unique entrance from `≥ g` is `y₀ = mirrorD g`, with `f y₀ = (s - 1)^2 < g`. -/
theorem pell_gate_case_pos {s m : ℕ} (_hs : 1 ≤ s) (hm : 1 ≤ m)
    (h : s ^ 2 = 2 * m ^ 2 + 1) :
    let g := 2 * m ^ 2
    let x₀ := mirrorD ((s - 1) ^ 2)
    let y₀ := mirrorD g
    x₀ < g ∧ g ≤ y₀ ∧ f x₀ = g ∧ f y₀ = (s - 1) ^ 2 ∧ (s - 1) ^ 2 < g ∧
    (∀ x < g, g ≤ f x ↔ x = x₀) ∧
    (∀ y, g ≤ y → (f y < g ↔ y = y₀)) := by
  intro g x₀ y₀
  have hs2 : 2 ≤ s := by nlinarith
  have hs1 : (s - 1) + 1 = s := by omega
  have hsum_A : 2 * (s - 1) * ((s - 1) + 1) = (s - 1) ^ 2 + g := by
    change 2 * (s - 1) * ((s - 1) + 1) = (s - 1) ^ 2 + 2 * m ^ 2
    nlinarith
  have hsm1_sq : (s - 1) ^ 2 < g := by
    change (s - 1) ^ 2 < 2 * m ^ 2
    nlinarith
  have hA_bound : ∀ z : ℕ, z < g → (g ≤ mirrorA z ↔ z = (s - 1) ^ 2) := by
    intro z hz
    by_cases hlt : z < (s - 1) ^ 2
    · have hAz : mirrorA z < (s - 1) ^ 2 := (mirrorA_lt_sq_iff z (s - 1)).mpr hlt
      constructor <;> intro hc <;> omega
    · push Not at hlt
      have hz_hi : z < ((s - 1) + 1) ^ 2 := by rw [hs1]; omega
      rw [mirrorA_eq_of_mem_block hlt hz_hi]
      omega
  have hA_enter : ∀ z : ℕ, g ≤ z → (mirrorA z < g ↔ z = g) := by
    intro z hz
    by_cases hzg : z = g
    · subst hzg
      have hlo : (s - 1) ^ 2 ≤ g := le_of_lt hsm1_sq
      have hhi : g < ((s - 1) + 1) ^ 2 := by rw [hs1]; omega
      rw [mirrorA_eq_of_mem_block hlo hhi]
      simp only [iff_true]
      omega
    · have hge_sq : s ^ 2 ≤ z := by omega
      have hAz : ¬ mirrorA z < s ^ 2 := by
        rw [mirrorA_lt_sq_iff]
        omega
      constructor <;> intro hc <;> omega
  have hx₀_lt : x₀ < g := (mirrorD_lt_dbl_sq_iff ((s - 1) ^ 2) m).mpr hsm1_sq
  have hy₀_ge : g ≤ y₀ := by
    by_contra hlt
    push Not at hlt
    have := (mirrorD_lt_dbl_sq_iff g m).mp hlt
    omega
  have hfx₀ : f x₀ = g := by
    change mirrorA (mirrorD (mirrorD ((s - 1) ^ 2))) = g
    rw [mirrorD_involutive]
    have hhi : (s - 1) ^ 2 < ((s - 1) + 1) ^ 2 := by rw [hs1]; omega
    rw [mirrorA_eq_of_mem_block (le_refl _) hhi]
    omega
  have hfy₀ : f y₀ = (s - 1) ^ 2 := by
    change mirrorA (mirrorD (mirrorD g)) = (s - 1) ^ 2
    rw [mirrorD_involutive]
    have hlo : (s - 1) ^ 2 ≤ g := le_of_lt hsm1_sq
    have hhi : g < ((s - 1) + 1) ^ 2 := by rw [hs1]; omega
    rw [mirrorA_eq_of_mem_block hlo hhi]
    omega
  refine ⟨hx₀_lt, hy₀_ge, hfx₀, hfy₀, hsm1_sq, ?_, ?_⟩
  · intro x hx
    have hDx : mirrorD x < g := (mirrorD_lt_dbl_sq_iff x m).mpr hx
    change g ≤ mirrorA (mirrorD x) ↔ x = mirrorD ((s - 1) ^ 2)
    rw [hA_bound (mirrorD x) hDx]
    constructor
    · intro heq; rw [← heq, mirrorD_involutive]
    · intro heq; rw [heq, mirrorD_involutive]
  · intro y hy
    have hDy : g ≤ mirrorD y := by
      by_contra hlt
      push Not at hlt
      have := (mirrorD_lt_dbl_sq_iff y m).mp hlt
      omega
    change mirrorA (mirrorD y) < g ↔ y = mirrorD g
    rw [hA_enter (mirrorD y) hDy]
    constructor
    · intro heq; rw [← heq, mirrorD_involutive]
    · intro heq; rw [heq, mirrorD_involutive]

/-- Case `2*m^2 = s^2 + 1` of the Pell Gate Lemma (`g = s^2`):
- the unique exit below `g` is `x₀ = 2*(m - 1)^2`, with `mirrorD x₀ = g` and `f x₀ = mirrorA g ≥ g`;
- the unique entrance from `≥ g` is `y₀ = g`, with `f g = mirrorA (2*(m - 1)^2) < g`. -/
theorem pell_gate_case_neg {s m : ℕ} (_hs : 1 ≤ s) (hm : 1 ≤ m)
    (h : 2 * m ^ 2 = s ^ 2 + 1) :
    let g := s ^ 2
    let x₀ := 2 * (m - 1) ^ 2
    x₀ < g ∧ mirrorD x₀ = g ∧ f x₀ = mirrorA g ∧ g ≤ f x₀ ∧ f g < g ∧
    (∀ x < g, g ≤ f x ↔ x = x₀) ∧
    (∀ y, g ≤ y → (f y < g ↔ y = g)) := by
  intro g x₀
  have hm1 : (m - 1) + 1 = m := by omega
  have hsum_D : (2 * (m - 1) + 1) ^ 2 = x₀ + g := by
    change (2 * (m - 1) + 1) ^ 2 = 2 * (m - 1) ^ 2 + s ^ 2
    nlinarith
  have hx₀_lt : x₀ < g := by
    change 2 * (m - 1) ^ 2 < s ^ 2
    nlinarith
  have hD_bound : ∀ z : ℕ, z < g → (g ≤ mirrorD z ↔ z = x₀) := by
    intro z hz
    by_cases hlt : z < x₀
    · have hDz : mirrorD z < x₀ := (mirrorD_lt_dbl_sq_iff z (m - 1)).mpr hlt
      constructor <;> intro hc <;> omega
    · push Not at hlt
      have hz_hi : z < 2 * ((m - 1) + 1) ^ 2 := by rw [hm1]; omega
      rw [mirrorD_eq_of_mem_block hlt hz_hi]
      omega
  have hD_enter : ∀ z : ℕ, g ≤ z → (mirrorD z < g ↔ z = g) := by
    intro z hz
    by_cases hzg : z = g
    · subst hzg
      have hlo : x₀ ≤ g := le_of_lt hx₀_lt
      have hhi : g < 2 * ((m - 1) + 1) ^ 2 := by rw [hm1]; omega
      rw [mirrorD_eq_of_mem_block hlo hhi]
      simp only [iff_true]
      omega
    · have hge_dbl : 2 * m ^ 2 ≤ z := by omega
      have hDz : ¬ mirrorD z < 2 * m ^ 2 := by
        rw [mirrorD_lt_dbl_sq_iff]
        omega
      constructor <;> intro hc <;> omega
  have hDx₀ : mirrorD x₀ = g := by
    have hhi : x₀ < 2 * ((m - 1) + 1) ^ 2 := by rw [hm1]; omega
    rw [mirrorD_eq_of_mem_block (le_refl _) hhi]
    omega
  have hfx₀ : f x₀ = mirrorA g := by
    change mirrorA (mirrorD x₀) = mirrorA g
    rw [hDx₀]
  have hfx₀_ge : g ≤ f x₀ := by
    rw [hfx₀]
    by_contra hlt
    push Not at hlt
    have := (mirrorA_lt_sq_iff g s).mp hlt
    omega
  have hfg_lt : f g < g := by
    change mirrorA (mirrorD g) < s ^ 2
    rw [mirrorA_lt_sq_iff]
    exact (hD_enter g (le_refl _)).mpr rfl
  refine ⟨hx₀_lt, hDx₀, hfx₀, hfx₀_ge, hfg_lt, ?_, ?_⟩
  · intro x hx
    change g ≤ mirrorA (mirrorD x) ↔ x = x₀
    have hiff : g ≤ mirrorA (mirrorD x) ↔ g ≤ mirrorD x := by
      have := mirrorA_lt_sq_iff (mirrorD x) s
      omega
    rw [hiff]
    exact hD_bound x hx
  · intro y hy
    change mirrorA (mirrorD y) < s ^ 2 ↔ y = g
    rw [mirrorA_lt_sq_iff]
    exact hD_enter y hy

/-- **The Pell Gate Lemma**: For every Pell solution `(s, m)` with `s ≥ 1`, `m ≥ 1`, and
`s^2 - 2*m^2 = ±1`, setting `g := min (s^2) (2*m^2)`:
1. There is a unique `x < g` with `g ≤ f x`.
2. There is a unique `y ≥ g` with `f y < g`.
3. `g` lies in the `ℤ`-orbit of that unique exit `x`.
4. `g` lies in the `ℤ`-orbit of that unique entrance `y`. -/
theorem pell_gate_lemma {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1) :
    let g := min (s ^ 2) (2 * m ^ 2)
    (∃! x : ℕ, x < g ∧ g ≤ f x) ∧
    (∃! y : ℕ, g ≤ y ∧ f y < g) ∧
    (∀ x : ℕ, x < g → g ≤ f x → ∃ z : ℤ, (fEquiv ^ z) x = g) ∧
    (∀ y : ℕ, g ≤ y → f y < g → ∃ z : ℤ, (fEquiv ^ z) y = g) := by
  intro g
  rcases hpell with hpos | hneg
  · have hnat : s ^ 2 = 2 * m ^ 2 + 1 := by
      exact_mod_cast (by linarith : (s : ℤ) ^ 2 = 2 * (m : ℤ) ^ 2 + 1)
    have hg : g = 2 * m ^ 2 := by
      show min (s ^ 2) (2 * m ^ 2) = 2 * m ^ 2
      omega
    rw [hg]
    obtain ⟨hx₀_lt, hy₀_ge, hfx₀, _, _, hx_uniq, hy_uniq⟩ := pell_gate_case_pos hs hm hnat
    set x₀ := mirrorD ((s - 1) ^ 2)
    set y₀ := mirrorD (2 * m ^ 2)
    obtain ⟨k, hk⟩ := single_door_connects (e := fEquiv) hy₀_ge hx_uniq hy_uniq
    have hkx : (fEquiv ^ ((k : ℤ) + 2)) y₀ = 2 * m ^ 2 := by
      have hsplit : (k : ℤ) + 2 = 1 + ((k : ℤ) + 1) := by ring
      rw [hsplit, zpow_add, zpow_one, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          Equiv.Perm.mul_apply, fEquiv_apply, fEquiv_zpow_natCast, ← fEquiv_pow_apply,
          hk, hfx₀]
    refine ⟨⟨x₀, ⟨hx₀_lt, hfx₀ ▸ le_refl _⟩, fun x ⟨hx1, hx2⟩ => (hx_uniq x hx1).mp hx2⟩,
            ⟨y₀, ⟨hy₀_ge, (hy_uniq y₀ hy₀_ge).mpr rfl⟩, fun y ⟨hy1, hy2⟩ => (hy_uniq y hy1).mp hy2⟩,
            ?_, ?_⟩
    · intro x hx1 hx2
      have hx : x = x₀ := (hx_uniq x hx1).mp hx2
      exact ⟨1, by rw [hx, zpow_one, fEquiv_apply, hfx₀]⟩
    · intro y hy1 hy2
      have hy : y = y₀ := (hy_uniq y hy1).mp hy2
      exact ⟨(k : ℤ) + 2, by rw [hy, hkx]⟩
  · have hnat : 2 * m ^ 2 = s ^ 2 + 1 := by
      exact_mod_cast (by linarith : 2 * (m : ℤ) ^ 2 = (s : ℤ) ^ 2 + 1)
    have hg : g = s ^ 2 := by
      show min (s ^ 2) (2 * m ^ 2) = s ^ 2
      omega
    rw [hg]
    obtain ⟨hx₀_lt, _, _, hfx₀_ge, hfg_lt, hx_uniq, hy_uniq⟩ := pell_gate_case_neg hs hm hnat
    set x₀ := 2 * (m - 1) ^ 2
    obtain ⟨k, hk⟩ := single_door_connects (e := fEquiv) (le_refl (s ^ 2)) hx_uniq hy_uniq
    have hgx : (fEquiv ^ ((k : ℤ) + 1)) (s ^ 2) = x₀ := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, fEquiv_zpow_natCast, ← fEquiv_pow_apply, hk]
    refine ⟨⟨x₀, ⟨hx₀_lt, hfx₀_ge⟩, fun x ⟨hx1, hx2⟩ => (hx_uniq x hx1).mp hx2⟩,
            ⟨s ^ 2, ⟨le_refl _, hfg_lt⟩, fun y ⟨hy1, hy2⟩ => (hy_uniq y hy1).mp hy2⟩,
            ?_, ?_⟩
    · intro x hx1 hx2
      have hx : x = x₀ := (hx_uniq x hx1).mp hx2
      refine ⟨-((k : ℤ) + 1), ?_⟩
      rw [hx, ← hgx, ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    · intro y hy1 hy2
      have hy : y = s ^ 2 := (hy_uniq y hy1).mp hy2
      exact ⟨0, by rw [hy, zpow_zero, Equiv.Perm.coe_one, id]⟩

/-- **Separation by a Pell gate**: Every `n : ℕ` outside the `ℤ`-orbit of a Pell level `g`
stays wholly in `[0, g)` or wholly in `[g, ∞)` under all forward and backward iterates of `f`. -/
theorem orbit_separated_by_pell_gate {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1)
    {n : ℕ} (hnot : ∀ z : ℤ, (fEquiv ^ z) (min (s ^ 2) (2 * m ^ 2)) ≠ n) :
    let g := min (s ^ 2) (2 * m ^ 2)
    (n < g → ∀ z : ℤ, (fEquiv ^ z) n < g) ∧
    (g ≤ n → ∀ z : ℤ, g ≤ (fEquiv ^ z) n) := by
  set g := min (s ^ 2) (2 * m ^ 2)
  obtain ⟨_, _, hxit, hyit⟩ := pell_gate_lemma hs hm hpell
  change ∀ x < g, g ≤ f x → ∃ z : ℤ, (fEquiv ^ z) x = g at hxit
  change ∀ y, g ≤ y → f y < g → ∃ z : ℤ, (fEquiv ^ z) y = g at hyit
  have hnot_orb : ∀ w : ℤ, ∀ u : ℤ, (fEquiv ^ u) g ≠ (fEquiv ^ w) n := by
    intro w u heq
    apply hnot (u - w)
    rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, heq,
        ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  have hstep_fwd_lt : ∀ w : ℤ, (fEquiv ^ w) n < g → (fEquiv ^ (w + 1)) n < g := by
    intro w hw
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, fEquiv_apply]
    by_contra hge
    push Not at hge
    obtain ⟨z, hz⟩ := hxit _ hw hge
    apply hnot_orb w (-z)
    rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  have hstep_bwd_lt : ∀ w : ℤ, (fEquiv ^ w) n < g → (fEquiv ^ (w - 1)) n < g := by
    intro w hw
    by_contra hge
    push Not at hge
    have hfy : f ((fEquiv ^ (w - 1)) n) < g := by
      have : f ((fEquiv ^ (w - 1)) n) = (fEquiv ^ w) n := by
        rw [← fEquiv_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add]
        have h1 : (1 : ℤ) + (w - 1) = w := by ring
        rw [h1]
      rw [this]; exact hw
    obtain ⟨z, hz⟩ := hyit _ hge hfy
    apply hnot_orb (w - 1) (-z)
    rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  have hstep_fwd_ge : ∀ w : ℤ, g ≤ (fEquiv ^ w) n → g ≤ (fEquiv ^ (w + 1)) n := by
    intro w hw
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, fEquiv_apply]
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hz⟩ := hyit _ hw hlt
    apply hnot_orb w (-z)
    rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  have hstep_bwd_ge : ∀ w : ℤ, g ≤ (fEquiv ^ w) n → g ≤ (fEquiv ^ (w - 1)) n := by
    intro w hw
    by_contra hlt
    push Not at hlt
    have hfx : g ≤ f ((fEquiv ^ (w - 1)) n) := by
      have : f ((fEquiv ^ (w - 1)) n) = (fEquiv ^ w) n := by
        rw [← fEquiv_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add]
        have h1 : (1 : ℤ) + (w - 1) = w := by ring
        rw [h1]
      rw [this]; exact hw
    obtain ⟨z, hz⟩ := hxit _ hlt hfx
    apply hnot_orb (w - 1) (-z)
    rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  constructor
  · intro hn z
    induction z using Int.induction_on with
    | zero => simpa using hn
    | succ k ih => exact hstep_fwd_lt k ih
    | pred k ih => exact hstep_bwd_lt (-k) ih
  · intro hn z
    induction z using Int.induction_on with
    | zero => simpa using hn
    | succ k ih => exact hstep_fwd_ge k ih
    | pred k ih => exact hstep_bwd_ge (-k) ih

/-! ### Consequences 1 & 2: Uniqueness of any runaway orbit & Gate Reduction -/

/-- Any non-periodic point `a` lying below a Pell level `g` must lie in the `ℤ`-orbit of `g`. -/
theorem mem_pell_gate_orbit_of_not_periodic {s m a : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1)
    (ha_lt : a < min (s ^ 2) (2 * m ^ 2)) (hnp : ¬ IsPeriodic f a) :
    ∃ z : ℤ, (fEquiv ^ z) (min (s ^ 2) (2 * m ^ 2)) = a := by
  by_contra hnot
  push Not at hnot
  have hstay := (orbit_separated_by_pell_gate hs hm hpell hnot).1 ha_lt
  apply hnp
  exact periodic_of_bdd_orbit (e := fEquiv) (B := min (s ^ 2) (2 * m ^ 2)) fun k => by
    simpa [zpow_natCast] using hstay (k : ℤ)

/-- **Consequence 1 — Uniqueness of any runaway orbit**: `f` has at most one infinite
(non-periodic) orbit; any two non-periodic starts lie in the same `ℤ`-orbit of `f`. -/
theorem at_most_one_infinite_orbit {a b : ℕ}
    (ha : ¬ IsPeriodic f a) (hb : ¬ IsPeriodic f b) :
    ∃ z : ℤ, (fEquiv ^ z) a = b := by
  obtain ⟨k, hk⟩ := exists_pellG_gt (max a b)
  have ha_lt : a < pellG k := lt_of_le_of_lt (le_max_left a b) hk
  have hb_lt : b < pellG k := lt_of_le_of_lt (le_max_right a b) hk
  obtain ⟨z₁, hz₁⟩ := mem_pell_gate_orbit_of_not_periodic
    (pellS_pos k) (pellM_pos k) (pell_eq_pm_one k) ha_lt ha
  obtain ⟨z₂, hz₂⟩ := mem_pell_gate_orbit_of_not_periodic
    (pellS_pos k) (pellM_pos k) (pell_eq_pm_one k) hb_lt hb
  refine ⟨z₂ - z₁, ?_⟩
  rw [← hz₁, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hz₂]

/-- **Consequence 2 — Gate Reduction**: At every Pell level `g = min (s^2) (2*m^2)`,
every number below `g` is periodic if and only if `g` itself is periodic. -/
theorem all_below_periodic_iff_gate_periodic {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1) :
    let g := min (s ^ 2) (2 * m ^ 2)
    (∀ n < g, IsPeriodic f n) ↔ IsPeriodic f g := by
  intro g
  constructor
  · intro hall
    obtain ⟨⟨x, ⟨hx_lt, hfx_ge⟩, _⟩, _, hxit, _⟩ := pell_gate_lemma hs hm hpell
    obtain ⟨z, hz⟩ := hxit x hx_lt hfx_ge
    exact isPeriodic_of_zpow hz (hall x hx_lt)
  · intro hg n hn
    by_contra hnp
    obtain ⟨z, hz⟩ := mem_pell_gate_orbit_of_not_periodic hs hm hpell hn hnp
    exact hnp (isPeriodic_of_zpow hz hg)

/-- Global Gate Reduction: every `n : ℕ` is periodic iff every Pell level `pellG k` is periodic. -/
theorem all_periodic_iff_all_pellG_periodic :
    (∀ n : ℕ, IsPeriodic f n) ↔ (∀ k : ℕ, IsPeriodic f (pellG k)) := by
  constructor
  · intro h k; exact h (pellG k)
  · intro h n
    obtain ⟨k, hk⟩ := exists_pellG_gt n
    exact (all_below_periodic_iff_gate_periodic
      (pellS_pos k) (pellM_pos k) (pell_eq_pm_one k)).mpr (h k) n hk

/-! ### Consequence 3 — Pronic-Pairing Equivalence (Phase-4 Lemmas 1 & 2) -/

/-- Alternating mirror walk starting with `mirrorD`, then `mirrorA`, then `mirrorD`, ...:
`altStep 0 n = n`, `altStep 1 n = D(n)`, `altStep 2 n = A(D(n)) = f(n)`,
`altStep 3 n = D(f(n))`, etc. -/
def altStep : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => if k % 2 = 0 then mirrorD (altStep k n) else mirrorA (altStep k n)

theorem altStep_zero (n : ℕ) : altStep 0 n = n := rfl

theorem altStep_even (k n : ℕ) : altStep (2 * k) n = f^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, altStep, altStep]
    have hm1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hm0 : (2 * k) % 2 = 0 := by omega
    simp only [hm1, hm0, ite_false, ite_true, ih, Function.iterate_succ_apply', f]

theorem altStep_odd (k n : ℕ) : altStep (2 * k + 1) n = mirrorD (f^[k] n) := by
  rw [altStep]
  have hm0 : (2 * k) % 2 = 0 := by omega
  simp only [hm0, ite_true, altStep_even]

/-- A number `p` *pairs* with a second pronic if the alternating `D, A, D, ...` chain from `p`
eventually hits a pronic number `q ≠ p`. -/
def PronicPairs (p : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ IsPronic (altStep k p) ∧ altStep k p ≠ p

/-- Helper: if `fEquiv ^ z` fixes `n` with `z ≠ 0`, then `n` is periodic under `f`. -/
private theorem isPeriodic_of_zpow_eq_self {n : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hfix : (fEquiv ^ z) n = n) : IsPeriodic f n := by
  by_cases hpos : 0 < z
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [← fEquiv_zpow_natCast, Int.toNat_of_nonneg (le_of_lt hpos), hfix]
  · have hneg : 0 < -z := by omega
    refine ⟨(-z).toNat, by omega, ?_⟩
    rw [← fEquiv_zpow_natCast, Int.toNat_of_nonneg (le_of_lt hneg)]
    calc
      (fEquiv ^ (-z)) n = (fEquiv ^ (-z)) ((fEquiv ^ z) n) := by rw [hfix]
      _ = (fEquiv ^ (-z + z)) n := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
      _ = n := by simp

/-- A pronic `p` pairs with a second distinct pronic iff `p` is periodic under `f`. -/
theorem pronic_pairs_iff_periodic {p : ℕ} (hp : IsPronic p) :
    PronicPairs p ↔ IsPeriodic f p := by
  have hAp : mirrorA p = p := (mirrorA_fixed_iff_pronic p).mpr hp
  constructor
  · rintro ⟨k, hk, hq_pronic, hqp⟩
    have hAq : mirrorA (altStep k p) = altStep k p := (mirrorA_fixed_iff_pronic _).mpr hq_pronic
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj_pos : 0 < j := by omega
      have hstep : altStep k p = f^[j] p := by
        rw [hj, show j + j = 2 * j by omega, altStep_even]
      rw [hstep] at hAq
      have hrev : (fEquiv ^ (-(j : ℤ))) p = (fEquiv ^ (j : ℤ)) p := by
        have := mirrorA_zpow (j : ℤ) p
        rw [hAp, fEquiv_zpow_natCast, hAq] at this
        rw [fEquiv_zpow_natCast, ← this]
      have h2j : (fEquiv ^ ((2 * j : ℕ) : ℤ)) p = p := by
        have hsum : ((2 * j : ℕ) : ℤ) = (j : ℤ) + (j : ℤ) := by push_cast; ring
        rw [hsum, zpow_add, Equiv.Perm.mul_apply, ← hrev, ← Equiv.Perm.mul_apply, ← zpow_add]
        simp
      exact ⟨2 * j, by omega, by rwa [fEquiv_zpow_natCast] at h2j⟩
    · have hstep : altStep k p = mirrorD (f^[j] p) := by
        rw [hj, altStep_odd]
      rw [hstep] at hAq
      have hnext : f^[j + 1] p = mirrorD (f^[j] p) := by
        rw [Function.iterate_succ_apply', f, hAq]
      have hA_next : mirrorA (f^[j + 1] p) = f^[j + 1] p := by
        rw [hnext, hAq]
      have hrev : (fEquiv ^ (-((j + 1 : ℕ) : ℤ))) p = (fEquiv ^ ((j + 1 : ℕ) : ℤ)) p := by
        have := mirrorA_zpow ((j + 1 : ℕ) : ℤ) p
        rw [hAp, fEquiv_zpow_natCast, hA_next] at this
        rw [fEquiv_zpow_natCast, ← this]
      have h2j : (fEquiv ^ ((2 * (j + 1) : ℕ) : ℤ)) p = p := by
        have hsum : ((2 * (j + 1) : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [hsum, zpow_add, Equiv.Perm.mul_apply, ← hrev, ← Equiv.Perm.mul_apply, ← zpow_add]
        simp
      exact ⟨2 * (j + 1), by omega, by rwa [fEquiv_zpow_natCast] at h2j⟩
  · intro hper
    classical
    let L := Nat.find hper
    have hL_spec : 0 < L ∧ f^[L] p = p := Nat.find_spec hper
    have h4 : 4 ∣ L := cycle_length_dvd_four p L hL_spec.2
    obtain ⟨r, hr⟩ := h4
    have hr_pos : 0 < r := by omega
    let h := 2 * r
    have hh_pos : 0 < h := by omega
    have hh_lt : h < L := by omega
    have hq_ne : f^[h] p ≠ p := by
      intro heq
      exact Nat.find_min hper hh_lt ⟨hh_pos, heq⟩
    have hAq : mirrorA (f^[h] p) = f^[h] p := by
      have h1 : mirrorA (f^[h] p) = (fEquiv ^ (-(h : ℤ))) p := by
        rw [← fEquiv_zpow_natCast, mirrorA_zpow, hAp]
      rw [h1, ← fEquiv_zpow_natCast]
      have hL_z : (fEquiv ^ ((2 * h : ℕ) : ℤ)) p = p := by
        rw [fEquiv_zpow_natCast, show 2 * h = L by omega, hL_spec.2]
      have hsum : (-(h : ℤ)) + ((2 * h : ℕ) : ℤ) = (h : ℤ) := by push_cast; ring
      calc
        (fEquiv ^ (-(h : ℤ))) p = (fEquiv ^ (-(h : ℤ))) ((fEquiv ^ ((2 * h : ℕ) : ℤ)) p) := by
          rw [hL_z]
        _ = (fEquiv ^ (-(h : ℤ) + ((2 * h : ℕ) : ℤ))) p := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = (fEquiv ^ (h : ℤ)) p := by rw [hsum]
    refine ⟨2 * h, by omega, ?_, ?_⟩
    · rw [altStep_even]
      exact (mirrorA_fixed_iff_pronic _).mp hAq
    · rw [altStep_even]
      exact hq_ne

/-- If `a` is non-periodic, then `mirrorA a` is also non-periodic. -/
theorem not_periodic_mirrorA {a : ℕ} (ha : ¬ IsPeriodic f a) : ¬ IsPeriodic f (mirrorA a) := by
  rintro ⟨L, hL, hfix⟩
  apply ha
  have h1 : (fEquiv ^ (-(L : ℤ))) a = a := by
    have hconj := mirrorA_zpow (L : ℤ) (mirrorA a)
    rw [fEquiv_zpow_natCast, hfix, mirrorA_involutive a] at hconj
    exact hconj.symm
  exact isPeriodic_of_zpow_eq_self (z := -(L : ℤ)) (by omega) h1

/-- Any infinite orbit of `f` contains a unique pronic number. -/
theorem infinite_orbit_has_unique_pronic {a : ℕ} (ha : ¬ IsPeriodic f a) :
    ∃! p : ℕ, IsPronic p ∧ ∃ z : ℤ, (fEquiv ^ z) a = p := by
  have hAa_np : ¬ IsPeriodic f (mirrorA a) := not_periodic_mirrorA ha
  obtain ⟨c, hc⟩ := at_most_one_infinite_orbit ha hAa_np
  have hc_even : c % 2 = 0 := by
    by_contra hodd
    have hq : c = 2 * (c / 2) + 1 := by omega
    let k : ℤ := c / 2
    let u : ℕ := (fEquiv ^ k) a
    have hDu : mirrorD u = u := by
      have hD_eq : mirrorD u = mirrorA (f u) := (mirrorA_involutive (mirrorD u)).symm
      rw [hD_eq]
      have hfu : f u = (fEquiv ^ (k + 1)) a := by
        show fEquiv ((fEquiv ^ k) a) = (fEquiv ^ (k + 1)) a
        rw [← Equiv.Perm.mul_apply, add_comm, zpow_one_add]
      rw [hfu, mirrorA_zpow, ← hc, ← Equiv.Perm.mul_apply, ← zpow_add]
      have hsum : -(k + 1) + c = k := by omega
      rw [hsum]
    exact mirrorD_no_fixed u hDu
  let k : ℤ := c / 2
  have hc_eq : c = 2 * k := by omega
  let p : ℕ := (fEquiv ^ k) a
  have hAp : mirrorA p = p := by
    change mirrorA ((fEquiv ^ k) a) = (fEquiv ^ k) a
    rw [mirrorA_zpow, ← hc, ← Equiv.Perm.mul_apply, ← zpow_add]
    have hsum : -k + c = k := by omega
    rw [hsum]
  have hp_pronic : IsPronic p := (mirrorA_fixed_iff_pronic p).mp hAp
  refine ⟨p, ⟨hp_pronic, k, rfl⟩, ?_⟩
  rintro p' ⟨hp'_pronic, z, hz⟩
  have hAp' : mirrorA p' = p' := (mirrorA_fixed_iff_pronic p').mpr hp'_pronic
  have hdiff : (fEquiv ^ (z - k)) p = p' := by
    rw [← hz, show p = (fEquiv ^ k) a from rfl, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
  have hrev : (fEquiv ^ (-(z - k))) p = (fEquiv ^ (z - k)) p := by
    have hconj := mirrorA_zpow (z - k) p
    rw [hAp, hdiff, hAp'] at hconj
    rw [hdiff, hconj]
  have h2 : (fEquiv ^ (2 * (z - k))) p = p := by
    have hsum : 2 * (z - k) = (z - k) + (z - k) := by ring
    rw [hsum, zpow_add, Equiv.Perm.mul_apply, ← hrev, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  have hp_np : ¬ IsPeriodic f p := fun hper => ha ((isPeriodic_iff_of_zpow (z := k) rfl).mpr hper)
  have hzk : z - k = 0 := by
    by_contra hne
    exact hp_np (isPeriodic_of_zpow_eq_self (z := 2 * (z - k)) (by omega) h2)
  rw [← hdiff, hzk, zpow_zero, Equiv.Perm.coe_one, id]

/-- **At most one pronic fails to pair** (Phase-4 Lemma 2): if two pronics `p₁, p₂` both fail
to pair, then `p₁ = p₂`. -/
theorem at_most_one_unpaired_pronic {p₁ p₂ : ℕ}
    (hp₁ : IsPronic p₁) (hp₂ : IsPronic p₂)
    (hu₁ : ¬ PronicPairs p₁) (hu₂ : ¬ PronicPairs p₂) : p₁ = p₂ := by
  have hnp₁ : ¬ IsPeriodic f p₁ := mt (pronic_pairs_iff_periodic hp₁).mpr hu₁
  have hnp₂ : ¬ IsPeriodic f p₂ := mt (pronic_pairs_iff_periodic hp₂).mpr hu₂
  obtain ⟨z, hz⟩ := at_most_one_infinite_orbit hnp₁ hnp₂
  obtain ⟨p, _, huniq⟩ := infinite_orbit_has_unique_pronic hnp₁
  have h1 : p₁ = p := huniq p₁ ⟨hp₁, 0, by simp⟩
  have h2 : p₂ = p := huniq p₂ ⟨hp₂, z, hz⟩
  exact h1.trans h2.symm

/-- **Pronic-Pairing Equivalence** (Phase-4 Lemma 1): every natural number is periodic under `f`
if and only if every pronic pairs with a second pronic under alternating `D, A, D, ...`. -/
theorem all_periodic_iff_every_pronic_pairs :
    (∀ n : ℕ, IsPeriodic f n) ↔ (∀ p : ℕ, IsPronic p → PronicPairs p) := by
  constructor
  · intro hall p hp
    exact (pronic_pairs_iff_periodic hp).mpr (hall p)
  · intro hpair a
    by_contra ha
    obtain ⟨p, ⟨hp_pronic, z, hz⟩, _⟩ := infinite_orbit_has_unique_pronic ha
    have hp_per : IsPeriodic f p := (pronic_pairs_iff_periodic hp_pronic).mp (hpair p hp_pronic)
    exact ha ((isPeriodic_iff_of_zpow hz).mpr hp_per)

/-! ### Unconditional concrete Pell-level checks (`g = 1, 8, 49, 288, 1681`) -/

/-- Exact kernel-checked return `f^[4] 1 = 1` (`pellG 0 = 1`). -/
theorem f_iter_4_one : f^[4] 1 = 1 :=
  checkOrbitFast_sound 4 1 1 (by decide)

/-- Exact kernel-checked return `f^[28] 8 = 8` (`pellG 1 = 8`). -/
theorem f_iter_28_eight : f^[28] 8 = 8 :=
  checkOrbitFast_sound 28 8 8 (by decide)

/-- Exact kernel-checked return `f^[28] 49 = 49` (`pellG 2 = 49`). -/
theorem f_iter_28_49 : f^[28] 49 = 49 :=
  checkOrbitFast_sound 28 49 49 (by decide)

/-- Exact kernel-checked return `f^[128] 288 = 288` (`pellG 3 = 288`). -/
theorem f_iter_128_288 : f^[128] 288 = 288 :=
  checkOrbitFast_sound 128 288 288 (by decide)

/-- Exact kernel-checked return `f^[92] 1681 = 1681` (`pellG 4 = 1681`). -/
theorem f_iter_92_1681 : f^[92] 1681 = 1681 :=
  checkOrbitFast_sound 92 1681 1681 (by decide)

theorem isPeriodic_pellG_0 : IsPeriodic f 1 := ⟨4, by decide, f_iter_4_one⟩
theorem isPeriodic_pellG_1 : IsPeriodic f 8 := ⟨28, by decide, f_iter_28_eight⟩
theorem isPeriodic_pellG_2 : IsPeriodic f 49 := ⟨28, by decide, f_iter_28_49⟩
theorem isPeriodic_pellG_3 : IsPeriodic f 288 := ⟨128, by decide, f_iter_128_288⟩
theorem isPeriodic_pellG_4 : IsPeriodic f 1681 := ⟨92, by decide, f_iter_92_1681⟩

/-- By Gate Reduction at `g = 288 = pellG 3`, every `n < 288` is periodic under `f`. -/
theorem all_periodic_lt_288 : ∀ n < 288, IsPeriodic f n := by
  have h := (all_below_periodic_iff_gate_periodic
    (pellS_pos 3) (pellM_pos 3) (pell_eq_pm_one 3)).mpr
  have hg : min (pellS 3 ^ 2) (2 * pellM 3 ^ 2) = 288 := by decide
  rw [hg] at h
  exact h isPeriodic_pellG_3

/-- By Gate Reduction at `g = 1681 = pellG 4`, every `n < 1681` is periodic under `f`. -/
theorem all_periodic_lt_1681 : ∀ n < 1681, IsPeriodic f n := by
  have h := (all_below_periodic_iff_gate_periodic
    (pellS_pos 4) (pellM_pos 4) (pell_eq_pm_one 4)).mpr
  have hg : min (pellS 4 ^ 2) (2 * pellM 4 ^ 2) = 1681 := by decide
  rw [hg] at h
  exact h isPeriodic_pellG_4

end TwoMirrors
