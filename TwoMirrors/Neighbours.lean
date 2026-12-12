/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors.PellGate

import Mathlib.Tactic

/-!
# Pell-Level 4-Cycles (Lemma 6) and Settled Neighbour Mirror Pairs (Section 7)

Formalizes:
1. **Lemma 6 (`pell_level_four_cycle`, `pellG_four_cycle`, `pell_four_cycle_g8`)**:
   At every Pell level `g = min (s^2) (2*m^2)`, the pronics `(g - 1)*g` and `(g + 1)*(g + 2)`
   pair in three mirror swaps `D, A, D` (`altStep 3 ((g - 1)*g) = (g + 1)*(g + 2)`) and form
   an exact 4-cycle of `f`.
2. **Neighbour 1 — Triangular mirror `mirrorB` + `mirrorA` (`triangular_all_periodic`)**:
   Every square-triangular number `(pellS k * pellM k)^2 = tri (pellG k)` is an exact wall
   for both `mirrorA` and `mirrorB`, so every `n : ℕ` is periodic under `mirrorA ∘ mirrorB`.
3. **Neighbour 2 — Pronic mirror `mirrorC` + `mirrorA` (`pronic_no_periodic`)**:
   Writing `n = s^2 + d` (`s = Nat.sqrt n`), one step of `mirrorA ∘ mirrorC` sends `n` to
   `(s + 1)^2 + (d + 2)` when `s ≤ d` and to `(s - 1)^2 + d` when `d < s`. In both cases
   the invariant `pronicPhi n = d - s` increases by `1`, so no `n : ℕ` is periodic.
4. **Neighbour 3 — `4*m^2` mirror `mirror4` + `mirrorA` (`quadSquare_all_periodic`)**:
   Every `4*m^2 = (2*m)^2` is an exact wall for both `mirrorA` and `mirror4`, so every
   `n : ℕ` is periodic under `mirrorA ∘ mirror4`.
-/

@[expose] public section

namespace TwoMirrors

/-! ### Part 1: Pell-Level 4-Cycles (Phase-4 Lemma 6) -/

/-- Fundamental product identity for any Pell pair `(s, m)` with `s^2 - 2*m^2 = ±1`:
setting `g := min (s^2) (2*m^2)`, we have `2 * (s * m)^2 = g * (g + 1)`. -/
theorem pell_product_identity {s m : ℕ}
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1) :
    let g := min (s ^ 2) (2 * m ^ 2)
    2 * (s * m) ^ 2 = g * (g + 1) := by
  intro g
  rcases hpell with hpos | hneg
  · have hnat : s ^ 2 = 2 * m ^ 2 + 1 := by
      exact_mod_cast (by linarith : (s : ℤ) ^ 2 = 2 * (m : ℤ) ^ 2 + 1)
    have hg : g = 2 * m ^ 2 := by
      show min (s ^ 2) (2 * m ^ 2) = 2 * m ^ 2
      omega
    rw [hg]
    calc
      2 * (s * m) ^ 2 = (2 * m ^ 2) * s ^ 2 := by ring
      _ = (2 * m ^ 2) * (2 * m ^ 2 + 1) := by rw [hnat]
  · have hnat : 2 * m ^ 2 = s ^ 2 + 1 := by
      exact_mod_cast (by linarith : 2 * (m : ℤ) ^ 2 = (s : ℤ) ^ 2 + 1)
    have hg : g = s ^ 2 := by
      show min (s ^ 2) (2 * m ^ 2) = s ^ 2
      omega
    rw [hg]
    calc
      2 * (s * m) ^ 2 = s ^ 2 * (2 * m ^ 2) := by ring
      _ = s ^ 2 * (s ^ 2 + 1) := by rw [hnat]

/-- **Lemma 6 (Pell-level 4-cycle for pronics)**:
For any Pell pair `(s, m)` with `s ≥ 1`, `m ≥ 1`, `s^2 - 2*m^2 = ±1`, let
`g := min (s^2) (2*m^2)`, `p₀ := (g - 1) * g`, `p₁ := (g + 1) * (g + 2)`.
Then:
- `p₀` and `p₁` are pronic,
- `altStep 3 p₀ = p₁` (three mirror swaps `D, A, D` pair `p₀` with `p₁`),
- `f^[4] p₀ = p₀` with all four cycle points strictly ordered `p₀ < mirrorD p₀ < f p₀ < p₁`. -/
theorem pell_level_four_cycle {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1) :
    let g := min (s ^ 2) (2 * m ^ 2)
    let p₀ := (g - 1) * g
    let p₁ := (g + 1) * (g + 2)
    IsPronic p₀ ∧ IsPronic p₁ ∧
    altStep 3 p₀ = p₁ ∧
    f^[2] p₀ = p₁ ∧
    f^[4] p₀ = p₀ ∧
    p₀ < mirrorD p₀ ∧ mirrorD p₀ < f p₀ ∧ f p₀ < p₁ := by
  set g := min (s ^ 2) (2 * m ^ 2)
  set p₀ := (g - 1) * g
  set p₁ := (g + 1) * (g + 2)
  have hg_pos : 1 ≤ g := by
    have h1 : 1 ≤ s ^ 2 := by nlinarith
    have h2 : 2 ≤ 2 * m ^ 2 := by nlinarith
    exact le_min h1 (by omega)
  set u := s * m
  have hu_pos : 1 ≤ u := Nat.mul_pos hs hm
  have hprod : 2 * u ^ 2 = g * (g + 1) := pell_product_identity hpell
  -- Eliminate all `Nat` subtraction by introducing `g' = g - 1` and `u' = u - 1`
  obtain ⟨g', hg'⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  obtain ⟨u', hu'⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  have hprod' : 2 * (u' + 1) ^ 2 = (g' + 1) * (g' + 2) := by
    rw [hg', hu'] at hprod
    exact hprod
  have h4u_lo : 2 * g' + 4 ≤ 4 * (u' + 1) := by
    have hsq : (2 * g' + 4) ^ 2 ≤ (4 * (u' + 1)) ^ 2 := by nlinarith only [hprod']
    nlinarith only [hsq]
  have h4u_hi : 4 * (u' + 1) ≤ 3 * g' + 4 := by
    have hsq : (4 * (u' + 1)) ^ 2 ≤ (3 * g' + 4) ^ 2 := by nlinarith only [hprod']
    nlinarith only [hsq]
  have hp₀_val : p₀ = g' * (g' + 1) := by
    show (g - 1) * g = g' * (g' + 1)
    rw [hg', Nat.add_sub_cancel]
  have hp₁_val : p₁ = (g' + 2) * (g' + 3) := by
    show (g + 1) * (g + 2) = (g' + 2) * (g' + 3)
    rw [hg']
  -- Step 1: `p₀` lies in the D-block `[2*u'^2, 2*(u'+1)^2 - 1]`
  have hD1_lo : 2 * u' ^ 2 ≤ p₀ := by
    rw [hp₀_val]
    nlinarith only [hprod', h4u_lo]
  have hD1_hi : p₀ < 2 * (u' + 1) ^ 2 := by
    rw [hp₀_val]
    nlinarith only [hprod']
  set x := mirrorD p₀
  have hx_eq : x = (2 * u' + 1) ^ 2 - p₀ := mirrorD_eq_of_mem_block hD1_lo hD1_hi
  have hx_add : x + 4 * (u' + 1) = (g' + 1) ^ 2 + 3 * (g' + 1) + 1 := by
    have hle : p₀ ≤ (2 * u' + 1) ^ 2 := by
      rw [hp₀_val]; nlinarith only [hprod']
    have hpoly : (2 * u' + 1) ^ 2 + 4 * (u' + 1) = p₀ + ((g' + 1) ^ 2 + 3 * (g' + 1) + 1) := by
      rw [hp₀_val]; nlinarith only [hprod']
    omega
  -- Step 2: `x` lies in the A-block `[(g'+1)^2, (g'+2)^2 - 1]`
  have hA_lo : (g' + 1) ^ 2 ≤ x := by omega
  have hA_hi : x < (g' + 1 + 1) ^ 2 := by
    have hsq1 : (g' + 1 + 1) ^ 2 = (g' + 1) ^ 2 + 2 * (g' + 1) + 1 := by ring
    omega
  set y := mirrorA x
  have hy_eq : y = 2 * (g' + 1) * ((g' + 1) + 1) - x := mirrorA_eq_of_mem_block hA_lo hA_hi
  have hy_add : y + (g' + 1) + 1 = (g' + 1) ^ 2 + 4 * (u' + 1) := by
    have hpoly : 2 * (g' + 1) * ((g' + 1) + 1) = 2 * (g' + 1) ^ 2 + 2 * (g' + 1) := by ring
    omega
  -- Step 3: `y` lies in the D-block `[2*(u'+1)^2, 2*(u'+2)^2 - 1]`
  have hD2_lo : 2 * (u' + 1) ^ 2 ≤ y := by
    have hpoly : (g' + 1) * (g' + 2) = (g' + 1) ^ 2 + (g' + 1) := by ring
    omega
  have hD2_hi : y < 2 * (u' + 1 + 1) ^ 2 := by
    have hpoly1 : 2 * (u' + 1 + 1) ^ 2 = 2 * (u' + 1) ^ 2 + 4 * (u' + 1) + 2 := by ring
    have hpoly2 : (g' + 1) * (g' + 2) = (g' + 1) ^ 2 + (g' + 1) := by ring
    omega
  have hDy : mirrorD y = p₁ := by
    rw [mirrorD_eq_of_mem_block hD2_lo hD2_hi, hp₁_val]
    have hpoly1 : (2 * (u' + 1) + 1) ^ 2 = 4 * (u' + 1) ^ 2 + 4 * (u' + 1) + 1 := by ring
    have hpoly2 : (g' + 1) * (g' + 2) = (g' + 1) ^ 2 + (g' + 1) := by ring
    have hpoly3 : (g' + 2) * (g' + 3) = (g' + 1) ^ 2 + 3 * (g' + 1) + 2 := by ring
    omega
  -- Pronic fixed-point properties
  have hp₀_pronic : IsPronic p₀ := ⟨g', hp₀_val⟩
  have hp₁_pronic : IsPronic p₁ := ⟨g' + 2, hp₁_val⟩
  have hAp₀ : mirrorA p₀ = p₀ := (mirrorA_fixed_iff_pronic p₀).mpr hp₀_pronic
  have hAp₁ : mirrorA p₁ = p₁ := (mirrorA_fixed_iff_pronic p₁).mpr hp₁_pronic
  -- Exact 4-cycle of `f`
  have hf1 : f p₀ = y := rfl
  have hf2 : f y = p₁ := by
    change mirrorA (mirrorD y) = p₁
    rw [hDy, hAp₁]
  have hf3 : f p₁ = x := by
    change mirrorA (mirrorD p₁) = x
    rw [← hDy, mirrorD_involutive y, mirrorA_involutive x]
  have hf4 : f x = p₀ := by
    change mirrorA (mirrorD x) = p₀
    rw [mirrorD_involutive p₀, hAp₀]
  have halt3 : altStep 3 p₀ = p₁ := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, altStep_odd, Function.iterate_one, hf1, hDy]
  have hf_iter2 : f^[2] p₀ = p₁ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hf1, hf2]
  have hf_iter4 : f^[4] p₀ = p₀ := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', Function.iterate_one, hf1, hf2, hf3, hf4]
  -- Strict ordering `p₀ < x < y < p₁`
  have hord1 : p₀ < x := by
    have hpoly : (g' + 1) ^ 2 = g' * (g' + 1) + (g' + 1) := by ring
    rw [hp₀_val]; omega
  have hord2 : x < y := by omega
  have hord3 : y < p₁ := by
    have hpoly : (g' + 2) * (g' + 3) = (g' + 1) ^ 2 + 3 * (g' + 1) + 2 := by ring
    rw [hp₁_val]; omega
  exact ⟨hp₀_pronic, hp₁_pronic, halt3, hf_iter2, hf_iter4, hord1, hord2, hord3⟩

/-- Specialization of Lemma 6 to every indexed Pell level `pellG k`. -/
theorem pellG_four_cycle (k : ℕ) :
    let g := pellG k
    altStep 3 ((g - 1) * g) = (g + 1) * (g + 2) ∧
    f^[4] ((g - 1) * g) = (g - 1) * g := by
  have h := pell_level_four_cycle (pellS_pos k) (pellM_pos k) (pell_eq_pm_one k)
  exact ⟨h.2.2.1, h.2.2.2.2.1⟩

/-- Full Theorem 6 specialization at every indexed Pell level `pellG k`
(all 8 conjuncts: pronicity of `p₀` and `p₁`, 3-swap pairing, `f^[2]` and `f^[4]`,
and the strict ordering `p₀ < mirrorD p₀ < f p₀ < p₁`). -/
theorem pellG_four_cycle_full (k : ℕ) :
    let g := pellG k
    let p₀ := (g - 1) * g
    let p₁ := (g + 1) * (g + 2)
    IsPronic p₀ ∧ IsPronic p₁ ∧
    altStep 3 p₀ = p₁ ∧
    f^[2] p₀ = p₁ ∧
    f^[4] p₀ = p₀ ∧
    p₀ < mirrorD p₀ ∧ mirrorD p₀ < f p₀ ∧ f p₀ < p₁ :=
  pell_level_four_cycle (pellS_pos k) (pellM_pos k) (pell_eq_pm_one k)

/-- Concrete Lemma 6 check at `g = 8`: `56 → 79 → 90 → 65 → 56` (exact 4-cycle). -/
theorem pell_four_cycle_g8 :
    f 56 = 79 ∧ f 79 = 90 ∧ f 90 = 65 ∧ f 65 = 56 ∧ f^[4] 56 = 56 := by
  have h1 : f 56 = 79 := by rw [← fFast_eq (by decide) (by decide)]; decide
  have h2 : f 79 = 90 := by rw [← fFast_eq (by decide) (by decide)]; decide
  have h3 : f 90 = 65 := by rw [← fFast_eq (by decide) (by decide)]; decide
  have h4 : f 65 = 56 := by rw [← fFast_eq (by decide) (by decide)]; decide
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one, h1, h2, h3, h4]

/-! ### Part 2: Neighbour 1 — Triangular mirror `mirrorB` + `mirrorA` -/

/-- The `t`-th triangular number `T(t) = t * (t + 1) / 2` (`0, 1, 3, 6, 10, 15, ...`). -/
def tri (t : ℕ) : ℕ := t * (t + 1) / 2

/-- Triangular block index of `n`: the unique `t` with `tri t ≤ n < tri (t + 1)`. -/
def triIdx (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- Triangular mirror `B`: reverses each triangular block `[tri t, tri (t + 1) - 1]`. -/
def mirrorB (n : ℕ) : ℕ :=
  let t := triIdx n
  tri t + (tri (t + 1) - 1) - n

theorem two_mul_tri (t : ℕ) : 2 * tri t = t * (t + 1) := by
  unfold tri
  have heven : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
  exact Nat.mul_div_cancel' heven

theorem tri_succ (t : ℕ) : tri (t + 1) = tri t + (t + 1) := by
  have h1 := two_mul_tri t
  have h2 := two_mul_tri (t + 1)
  nlinarith only [h1, h2]

theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun t => by rw [tri_succ]; omega

theorem triIdx_eq_iff {n t : ℕ} : triIdx n = t ↔ tri t ≤ n ∧ n < tri (t + 1) := by
  have h2t := two_mul_tri t
  have h2t1 := two_mul_tri (t + 1)
  unfold triIdx
  set r := Nat.sqrt (8 * n + 1)
  have hr : r ^ 2 ≤ 8 * n + 1 ∧ 8 * n + 1 < (r + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
  have hr_pos : 1 ≤ r := by nlinarith only [hr.2]
  constructor
  · intro h
    have hlo : 2 * t + 1 ≤ r := by omega
    have hhi : r ≤ 2 * t + 2 := by omega
    have h1 : (2 * t + 1) ^ 2 ≤ 8 * n + 1 := by nlinarith only [hr.1, hlo]
    have h2 : 8 * n + 1 < (2 * t + 3) ^ 2 := by nlinarith only [hr.2, hhi]
    constructor
    · nlinarith only [h1, h2t]
    · nlinarith only [h2, h2t1]
  · rintro ⟨hlo, hhi⟩
    have h1 : (2 * t + 1) ^ 2 ≤ 8 * n + 1 := by nlinarith only [hlo, h2t]
    have h2 : 8 * n + 1 < (2 * t + 3) ^ 2 := by nlinarith only [hhi, h2t1]
    have hr1 : 2 * t + 1 ≤ r := by nlinarith only [hr.2, h1]
    have hr2 : r < 2 * t + 3 := by nlinarith only [hr.1, h2]
    omega

theorem mirrorB_eq_of_mem_block {n t : ℕ} (hlo : tri t ≤ n) (hhi : n < tri (t + 1)) :
    mirrorB n = tri t + (tri (t + 1) - 1) - n := by
  unfold mirrorB
  rw [triIdx_eq_iff.mpr ⟨hlo, hhi⟩]

theorem mirrorB_mem_block {n t : ℕ} (hlo : tri t ≤ n) (hhi : n < tri (t + 1)) :
    tri t ≤ mirrorB n ∧ mirrorB n < tri (t + 1) := by
  rw [mirrorB_eq_of_mem_block hlo hhi]
  have hpos : 1 ≤ tri (t + 1) := by rw [tri_succ]; omega
  omega

/-- `mirrorB` is an involution: `mirrorB (mirrorB n) = n`. -/
theorem mirrorB_involutive : Function.Involutive mirrorB := by
  intro n
  set t := triIdx n
  have ht : tri t ≤ n ∧ n < tri (t + 1) := triIdx_eq_iff.mp rfl
  have hB := mirrorB_mem_block ht.1 ht.2
  rw [mirrorB_eq_of_mem_block hB.1 hB.2, mirrorB_eq_of_mem_block ht.1 ht.2]
  have hpos : 1 ≤ tri (t + 1) := by rw [tri_succ]; omega
  omega

/-- `mirrorB` keeps every interval `[0, tri t)` invariant. -/
theorem mirrorB_lt_tri_iff (n t : ℕ) : mirrorB n < tri t ↔ n < tri t := by
  have hdir : ∀ x : ℕ, x < tri t → mirrorB x < tri t := by
    intro x hx
    set r := triIdx x
    have hr : tri r ≤ x ∧ x < tri (r + 1) := triIdx_eq_iff.mp rfl
    have hrt : r < t := by
      by_contra hge
      push Not at hge
      have := tri_strictMono.monotone hge
      omega
    have hB := mirrorB_mem_block hr.1 hr.2
    have hle : tri (r + 1) ≤ tri t := tri_strictMono.monotone hrt
    omega
  exact ⟨fun h => by simpa [mirrorB_involutive n] using hdir (mirrorB n) h, hdir n⟩

/-- Every Pell pair yields an exact square-triangular wall `(pellS k * pellM k)^2 = tri (pellG k)`. -/
theorem sqTri_eq (k : ℕ) : (pellS k * pellM k) ^ 2 = tri (pellG k) := by
  have hprod : 2 * (pellS k * pellM k) ^ 2 = pellG k * (pellG k + 1) :=
    pell_product_identity (pell_eq_pm_one k)
  have h2t := two_mul_tri (pellG k)
  omega

/-- There are arbitrarily large square-triangular numbers. -/
theorem exists_sqTri_gt (N : ℕ) : ∃ s t : ℕ, N < s ^ 2 ∧ s ^ 2 = tri t := by
  obtain ⟨k, hk⟩ := exists_pellG_gt N
  refine ⟨pellS k * pellM k, pellG k, ?_, sqTri_eq k⟩
  have hg_pos : 1 ≤ pellG k := by
    have h1 := pellS_pos k
    have h2 := pellM_pos k
    show 1 ≤ min (pellS k ^ 2) (2 * pellM k ^ 2)
    have : 1 ≤ pellS k ^ 2 := by nlinarith
    have : 2 ≤ 2 * pellM k ^ 2 := by nlinarith
    omega
  have hle : pellG k ≤ tri (pellG k) := by
    have h2t := two_mul_tri (pellG k)
    nlinarith
  rw [sqTri_eq k]
  omega

theorem fTriEquiv_left_inv : Function.LeftInverse (mirrorB ∘ mirrorA) (mirrorA ∘ mirrorB) := by
  intro n
  change mirrorB (mirrorA (mirrorA (mirrorB n))) = n
  rw [mirrorA_involutive (mirrorB n), mirrorB_involutive n]

theorem fTriEquiv_right_inv : Function.RightInverse (mirrorB ∘ mirrorA) (mirrorA ∘ mirrorB) := by
  intro n
  change mirrorA (mirrorB (mirrorB (mirrorA n))) = n
  rw [mirrorB_involutive (mirrorA n), mirrorA_involutive n]

/-- Permutation packaging `mirrorA ∘ mirrorB`. -/
def fTriEquiv : Equiv.Perm ℕ where
  toFun := mirrorA ∘ mirrorB
  invFun := mirrorB ∘ mirrorA
  left_inv := fTriEquiv_left_inv
  right_inv := fTriEquiv_right_inv

/-- **Settled Neighbour 1 (`mirrorA ∘ mirrorB`)**: Because infinitely many square-triangular
numbers act as exact walls for both `mirrorA` and `mirrorB`, every `n : ℕ` is periodic
under `mirrorA ∘ mirrorB`. -/
theorem triangular_all_periodic : ∀ n : ℕ, IsPeriodic (mirrorA ∘ mirrorB) n := by
  intro n
  obtain ⟨s, t, hn_lt, hwall⟩ := exists_sqTri_gt n
  have hstay : ∀ k : ℕ, (fTriEquiv ^ k) n < s ^ 2 := by
    intro k
    induction k with
    | zero => simpa using hn_lt
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change mirrorA (mirrorB ((fTriEquiv ^ k) n)) < s ^ 2
      rw [mirrorA_lt_sq_iff, hwall, mirrorB_lt_tri_iff, ← hwall]
      exact ih
  exact periodic_of_bdd_orbit hstay

/-! ### Part 3: Neighbour 2 — Pronic mirror `mirrorC` + `mirrorA` -/

/-- The `s`-th pronic number `s * (s + 1)` (`0, 2, 6, 12, 20, ...`). -/
def pronic (s : ℕ) : ℕ := s * (s + 1)

/-- Pronic block index of `n`: the unique `s` with `pronic s ≤ n < pronic (s + 1)`. -/
def pronicIdx (n : ℕ) : ℕ := (Nat.sqrt (4 * n + 1) - 1) / 2

/-- Pronic mirror `C`: reverses each pronic block `[s*(s+1), (s+1)*(s+2) - 1]`. -/
def mirrorC (n : ℕ) : ℕ :=
  let s := pronicIdx n
  pronic s + (pronic (s + 1) - 1) - n

theorem pronicIdx_eq_iff {n s : ℕ} :
    pronicIdx n = s ↔ pronic s ≤ n ∧ n < pronic (s + 1) := by
  unfold pronicIdx pronic
  set r := Nat.sqrt (4 * n + 1)
  have hr : r ^ 2 ≤ 4 * n + 1 ∧ 4 * n + 1 < (r + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
  have hr_pos : 1 ≤ r := by nlinarith only [hr.2]
  constructor
  · intro h
    have hlo : 2 * s + 1 ≤ r := by omega
    have hhi : r ≤ 2 * s + 2 := by omega
    have h1 : (2 * s + 1) ^ 2 ≤ 4 * n + 1 := by nlinarith only [hr.1, hlo]
    have h2 : 4 * n + 1 < (2 * s + 3) ^ 2 := by nlinarith only [hr.2, hhi]
    constructor <;> nlinarith only [h1, h2]
  · rintro ⟨hlo, hhi⟩
    have h1 : (2 * s + 1) ^ 2 ≤ 4 * n + 1 := by nlinarith only [hlo]
    have h2 : 4 * n + 1 < (2 * s + 3) ^ 2 := by nlinarith only [hhi]
    have hr1 : 2 * s + 1 ≤ r := by nlinarith only [hr.2, h1]
    have hr2 : r < 2 * s + 3 := by nlinarith only [hr.1, h2]
    omega

theorem mirrorC_eq_of_mem_block {n s : ℕ} (hlo : pronic s ≤ n) (hhi : n < pronic (s + 1)) :
    mirrorC n = pronic s + (pronic (s + 1) - 1) - n := by
  unfold mirrorC
  rw [pronicIdx_eq_iff.mpr ⟨hlo, hhi⟩]

theorem mirrorC_mem_block {n s : ℕ} (hlo : pronic s ≤ n) (hhi : n < pronic (s + 1)) :
    pronic s ≤ mirrorC n ∧ mirrorC n < pronic (s + 1) := by
  rw [mirrorC_eq_of_mem_block hlo hhi]
  have hpos : 1 ≤ pronic (s + 1) := by unfold pronic; nlinarith
  omega

/-- `mirrorC` is an involution: `mirrorC (mirrorC n) = n`. -/
theorem mirrorC_involutive : Function.Involutive mirrorC := by
  intro n
  set s := pronicIdx n
  have hs : pronic s ≤ n ∧ n < pronic (s + 1) := pronicIdx_eq_iff.mp rfl
  have hC := mirrorC_mem_block hs.1 hs.2
  rw [mirrorC_eq_of_mem_block hC.1 hC.2, mirrorC_eq_of_mem_block hs.1 hs.2]
  have hpos : 1 ≤ pronic (s + 1) := by unfold pronic; nlinarith
  omega

/-- The strictly increasing invariant `d - s` for `n = s^2 + d` (`s = Nat.sqrt n`)
under `mirrorA ∘ mirrorC`. -/
def pronicPhi (n : ℕ) : ℤ :=
  ((n - Nat.sqrt n ^ 2 : ℕ) : ℤ) - (Nat.sqrt n : ℤ)

/-- Closed-form step of `mirrorA ∘ mirrorC` on `n = s^2 + d` (`s = Nat.sqrt n`, `d = n - s^2`):
sends `n` to `(s + 1)^2 + (d + 2)` if `s ≤ d`, and to `(s - 1)^2 + d` if `d < s`. -/
theorem mirrorA_mirrorC_formula (n : ℕ) :
    let s := Nat.sqrt n
    let d := n - s ^ 2
    (mirrorA ∘ mirrorC) n = if s ≤ d then (s + 1) ^ 2 + (d + 2) else (s - 1) ^ 2 + d := by
  set s := Nat.sqrt n
  set d := n - s ^ 2
  have hs : s ^ 2 ≤ n ∧ n < (s + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
  have hsq1 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  have hn_eq : n = s ^ 2 + d := by omega
  have hd_le : d ≤ 2 * s := by omega
  change mirrorA (mirrorC n) = _
  split_ifs with hsd
  · have hClo : pronic s ≤ n := by
      unfold pronic
      have : s * (s + 1) = s ^ 2 + s := by ring
      omega
    have hChi : n < pronic (s + 1) := by
      unfold pronic
      have : (s + 1) * (s + 1 + 1) = s ^ 2 + 3 * s + 2 := by ring
      omega
    rw [mirrorC_eq_of_mem_block hClo hChi]
    have hCval : pronic s + (pronic (s + 1) - 1) - n = s ^ 2 + 4 * s + 1 - d := by
      unfold pronic
      have h1 : s * (s + 1) = s ^ 2 + s := by ring
      have h2 : (s + 1) * (s + 1 + 1) = s ^ 2 + 3 * s + 2 := by ring
      omega
    rw [hCval]
    have hAlo : (s + 1) ^ 2 ≤ s ^ 2 + 4 * s + 1 - d := by omega
    have hAhi : s ^ 2 + 4 * s + 1 - d < (s + 1 + 1) ^ 2 := by
      have hsq2 : (s + 1 + 1) ^ 2 = s ^ 2 + 4 * s + 4 := by ring
      omega
    rw [mirrorA_eq_of_mem_block hAlo hAhi]
    have hA2 : 2 * (s + 1) * ((s + 1) + 1) = 2 * s ^ 2 + 6 * s + 4 := by ring
    omega
  · push Not at hsd
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hsm1 : s - 1 = s' := by omega
    have hClo : pronic s' ≤ n := by
      unfold pronic
      have : s' * (s' + 1) ≤ (s' + 1) ^ 2 := by nlinarith
      rw [hs'] at hn_eq
      omega
    have hChi : n < pronic (s' + 1) := by
      unfold pronic
      have : (s' + 1) * (s' + 1 + 1) = (s' + 1) ^ 2 + (s' + 1) := by ring
      rw [hs'] at hn_eq hsd
      omega
    rw [mirrorC_eq_of_mem_block hClo hChi]
    have hCval : pronic s' + (pronic (s' + 1) - 1) - n = (s' + 1) ^ 2 - 1 - d := by
      unfold pronic
      have h1 : s' * (s' + 1) + (s' + 1) * (s' + 1 + 1) = 2 * (s' + 1) ^ 2 := by ring
      have h2 : 1 ≤ (s' + 1) * (s' + 1 + 1) := by nlinarith
      rw [hs'] at hn_eq
      omega
    rw [hCval]
    have hsd' : d < s' + 1 := by omega
    have hAlo : s' ^ 2 ≤ (s' + 1) ^ 2 - 1 - d := by
      have h1 : (s' + 1) ^ 2 = s' ^ 2 + 2 * s' + 1 := by ring
      omega
    have hAhi : (s' + 1) ^ 2 - 1 - d < (s' + 1) ^ 2 := by
      have h1 : 1 ≤ (s' + 1) ^ 2 := by nlinarith
      omega
    rw [mirrorA_eq_of_mem_block hAlo hAhi, hsm1]
    have h1 : 2 * s' * (s' + 1) = 2 * s' ^ 2 + 2 * s' := by ring
    have h2 : (s' + 1) ^ 2 = s' ^ 2 + 2 * s' + 1 := by ring
    omega

/-- At every step of `mirrorA ∘ mirrorC`, the invariant `pronicPhi` increases by exactly `1`. -/
theorem pronicPhi_step (n : ℕ) : pronicPhi ((mirrorA ∘ mirrorC) n) = pronicPhi n + 1 := by
  set s := Nat.sqrt n
  set d := n - s ^ 2
  have hs : s ^ 2 ≤ n ∧ n < (s + 1) ^ 2 := sqrt_eq_iff_mem_sq_block.mp rfl
  have hsq1 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
  have hd_le : d ≤ 2 * s := by omega
  have hform := mirrorA_mirrorC_formula n
  dsimp only at hform
  unfold pronicPhi
  rw [hform]
  split_ifs with hsd
  · have hlo : (s + 1) ^ 2 ≤ (s + 1) ^ 2 + (d + 2) := by omega
    have hhi : (s + 1) ^ 2 + (d + 2) < ((s + 1) + 1) ^ 2 := by
      have hsq2 : ((s + 1) + 1) ^ 2 = (s + 1) ^ 2 + 2 * (s + 1) + 1 := by ring
      omega
    have hsq : Nat.sqrt ((s + 1) ^ 2 + (d + 2)) = s + 1 :=
      sqrt_eq_iff_mem_sq_block.mpr ⟨hlo, hhi⟩
    rw [hsq, Nat.add_sub_cancel_left]
    push_cast
    ring
  · push Not at hsd
    have hsd_d : d < s := hsd
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hsm1 : s - 1 = s' := by omega
    rw [hsm1]
    have hlo : s' ^ 2 ≤ s' ^ 2 + d := by omega
    have hhi : s' ^ 2 + d < (s' + 1) ^ 2 := by
      have h1 : (s' + 1) ^ 2 = s' ^ 2 + 2 * s' + 1 := by ring
      omega
    have hsq : Nat.sqrt (s' ^ 2 + d) = s' :=
      sqrt_eq_iff_mem_sq_block.mpr ⟨hlo, hhi⟩
    rw [hsq, Nat.add_sub_cancel_left]
    have hcast : (Nat.sqrt n : ℤ) = (s' : ℤ) + 1 := by
      change (s : ℤ) = (s' : ℤ) + 1
      omega
    rw [hcast]
    ring

/-- After `L` steps of `mirrorA ∘ mirrorC`, `pronicPhi` increases by `L`. -/
theorem pronicPhi_iterate (n L : ℕ) :
    pronicPhi ((mirrorA ∘ mirrorC)^[L] n) = pronicPhi n + (L : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', pronicPhi_step, ih]
    push_cast
    ring

/-- **Settled Neighbour 2 (`mirrorA ∘ mirrorC`)**: No natural number is periodic under
`mirrorA ∘ mirrorC`. -/
theorem pronic_no_periodic : ∀ n : ℕ, ¬ IsPeriodic (mirrorA ∘ mirrorC) n := by
  rintro n ⟨L, hL, hfix⟩
  have h := pronicPhi_iterate n L
  rw [hfix] at h
  omega

/-! ### Part 4: Neighbour 3 — `4*m^2` mirror `mirror4` + `mirrorA` -/

/-- Quad-square mirror: reverses each block `[4*m^2, 4*(m+1)^2 - 1]`. -/
def mirror4 (n : ℕ) : ℕ :=
  let m := Nat.sqrt (n / 4)
  4 * m ^ 2 + (4 * (m + 1) ^ 2 - 1) - n

theorem sqrt_div_four_eq_iff {n m : ℕ} :
    Nat.sqrt (n / 4) = m ↔ 4 * m ^ 2 ≤ n ∧ n < 4 * (m + 1) ^ 2 := by
  rw [sqrt_eq_iff_mem_sq_block]
  omega

theorem mirror4_eq_of_mem_block {n m : ℕ} (hlo : 4 * m ^ 2 ≤ n) (hhi : n < 4 * (m + 1) ^ 2) :
    mirror4 n = 4 * m ^ 2 + (4 * (m + 1) ^ 2 - 1) - n := by
  unfold mirror4
  rw [sqrt_div_four_eq_iff.mpr ⟨hlo, hhi⟩]

theorem mirror4_mem_block {n m : ℕ} (hlo : 4 * m ^ 2 ≤ n) (hhi : n < 4 * (m + 1) ^ 2) :
    4 * m ^ 2 ≤ mirror4 n ∧ mirror4 n < 4 * (m + 1) ^ 2 := by
  rw [mirror4_eq_of_mem_block hlo hhi]
  have h1 : 4 * (m + 1) ^ 2 = 4 * m ^ 2 + 8 * m + 4 := by ring
  omega

/-- `mirror4` is an involution: `mirror4 (mirror4 n) = n`. -/
theorem mirror4_involutive : Function.Involutive mirror4 := by
  intro n
  set m := Nat.sqrt (n / 4)
  have hm : 4 * m ^ 2 ≤ n ∧ n < 4 * (m + 1) ^ 2 := sqrt_div_four_eq_iff.mp rfl
  have h4 := mirror4_mem_block hm.1 hm.2
  rw [mirror4_eq_of_mem_block h4.1 h4.2, mirror4_eq_of_mem_block hm.1 hm.2]
  have h1 : 4 * (m + 1) ^ 2 = 4 * m ^ 2 + 8 * m + 4 := by ring
  omega

/-- `mirror4` keeps every interval `[0, 4*m^2)` invariant. -/
theorem mirror4_lt_quad_sq_iff (n m : ℕ) : mirror4 n < 4 * m ^ 2 ↔ n < 4 * m ^ 2 := by
  have hdir : ∀ x : ℕ, x < 4 * m ^ 2 → mirror4 x < 4 * m ^ 2 := by
    intro x hx
    set r := Nat.sqrt (x / 4)
    have hr : 4 * r ^ 2 ≤ x ∧ x < 4 * (r + 1) ^ 2 := sqrt_div_four_eq_iff.mp rfl
    have hrm : r < m := by nlinarith
    have h4 := mirror4_mem_block hr.1 hr.2
    have hr1 : r + 1 ≤ m := hrm
    nlinarith
  exact ⟨fun h => by simpa [mirror4_involutive n] using hdir (mirror4 n) h, hdir n⟩

/-- Permutation packaging `mirrorA ∘ mirror4`. -/
def fQuadEquiv : Equiv.Perm ℕ where
  toFun := mirrorA ∘ mirror4
  invFun := mirror4 ∘ mirrorA
  left_inv n := by
    change mirror4 (mirrorA (mirrorA (mirror4 n))) = n
    rw [mirrorA_involutive (mirror4 n), mirror4_involutive n]
  right_inv n := by
    change mirrorA (mirror4 (mirror4 (mirrorA n))) = n
    rw [mirror4_involutive (mirrorA n), mirrorA_involutive n]

/-- **Settled Neighbour 3 (`mirrorA ∘ mirror4`)**: Every `4*m^2 = (2*m)^2` is an exact wall
for both `mirrorA` and `mirror4`, so every `n : ℕ` is periodic under `mirrorA ∘ mirror4`. -/
theorem quadSquare_all_periodic : ∀ n : ℕ, IsPeriodic (mirrorA ∘ mirror4) n := by
  intro n
  let m := n + 1
  have hn_lt : n < 4 * m ^ 2 := by
    have : m = n + 1 := rfl
    nlinarith
  have hstay : ∀ k : ℕ, (fQuadEquiv ^ k) n < 4 * m ^ 2 := by
    intro k
    induction k with
    | zero => simpa using hn_lt
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change mirrorA (mirror4 ((fQuadEquiv ^ k) n)) < 4 * m ^ 2
      have hwall : 4 * m ^ 2 = (2 * m) ^ 2 := by ring
      rw [hwall, mirrorA_lt_sq_iff, ← hwall, mirror4_lt_quad_sq_iff]
      exact ih
  exact periodic_of_bdd_orbit hstay

end TwoMirrors
