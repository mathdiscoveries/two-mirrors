/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace TwoMirrors

def mirrorA (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  2 * s * (s + 1) - n

def mirrorD (n : ℕ) : ℕ :=
  let m := Nat.sqrt (n / 2)
  (2 * m + 1) ^ 2 - n

def f (n : ℕ) : ℕ :=
  mirrorA (mirrorD n)

def fInv (n : ℕ) : ℕ :=
  mirrorD (mirrorA n)

def IsPeriodic (g : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ g^[L] n = n

def Conjecture1GlobalPeriodicity : Prop :=
  ∀ n : ℕ, IsPeriodic f n

def IsPronic (n : ℕ) : Prop :=
  ∃ s : ℕ, n = s * (s + 1)

theorem mirrorA_involutive : Function.Involutive mirrorA := by sorry

theorem mirrorD_involutive : Function.Involutive mirrorD := by sorry

theorem fEquiv_left_inv : Function.LeftInverse fInv f := by sorry

theorem fEquiv_right_inv : Function.RightInverse fInv f := by sorry

def fEquiv : Equiv.Perm ℕ where
  toFun := f
  invFun := fInv
  left_inv := fEquiv_left_inv
  right_inv := fEquiv_right_inv

theorem mirrorA_fixed_iff_pronic (n : ℕ) : mirrorA n = n ↔ IsPronic n := by sorry

theorem mirrorD_no_fixed (n : ℕ) : mirrorD n ≠ n := by sorry

theorem no_exact_walls : ∀ s m : ℕ, 0 < m → s ^ 2 ≠ 2 * m ^ 2 := by sorry

theorem mirrorA_conj_f (n : ℕ) : mirrorA (f n) = fInv (mirrorA n) := by sorry

theorem mirrorA_zpow (z : ℤ) (n : ℕ) :
    mirrorA ((fEquiv ^ z) n) = (fEquiv ^ (-z)) (mirrorA n) := by sorry

theorem f_sub_mod_four (n : ℕ) : ((f n : ℤ) - (n : ℤ)) % 4 = 3 := by sorry

theorem f_no_fixed (n : ℕ) : f n ≠ n := by sorry

theorem f_iterate_sub_mod_four (n L : ℕ) :
    ((f^[L] n : ℤ) - (n : ℤ)) % 4 = (3 * (L : ℤ)) % 4 := by sorry

theorem cycle_length_dvd_four (n L : ℕ) (h : f^[L] n = n) : 4 ∣ L := by sorry

theorem periodic_of_bdd_orbit {e : Equiv.Perm ℕ} {n B : ℕ}
    (hbdd : ∀ k : ℕ, (e ^ k) n < B) : IsPeriodic e n := by sorry

def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let p := pellPair k
    (p.1 + 2 * p.2, p.1 + p.2)

def pellS (k : ℕ) : ℕ := (pellPair k).1

def pellM (k : ℕ) : ℕ := (pellPair k).2

def pellG (k : ℕ) : ℕ := min (pellS k ^ 2) (2 * pellM k ^ 2)

theorem pell_eq (k : ℕ) :
    (pellS k : ℤ) ^ 2 - 2 * (pellM k : ℤ) ^ 2 = (-1 : ℤ) ^ (k + 1) := by sorry

theorem pell_eq_pm_one (k : ℕ) :
    (pellS k : ℤ) ^ 2 - 2 * (pellM k : ℤ) ^ 2 = 1 ∨
    (pellS k : ℤ) ^ 2 - 2 * (pellM k : ℤ) ^ 2 = -1 := by sorry

theorem pellG_strictMono : StrictMono pellG := by sorry

theorem exists_pellG_gt (N : ℕ) : ∃ k : ℕ, N < pellG k := by sorry

theorem pellG_values :
    pellG 0 = 1 ∧ pellG 1 = 8 ∧ pellG 2 = 49 ∧ pellG 3 = 288 ∧ pellG 4 = 1681 := by sorry

theorem pell_gate_lemma {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1) :
    let g := min (s ^ 2) (2 * m ^ 2)
    (∃! x : ℕ, x < g ∧ g ≤ f x) ∧
    (∃! y : ℕ, g ≤ y ∧ f y < g) ∧
    (∀ x : ℕ, x < g → g ≤ f x → ∃ z : ℤ, (fEquiv ^ z) x = g) ∧
    (∀ y : ℕ, g ≤ y → f y < g → ∃ z : ℤ, (fEquiv ^ z) y = g) := by sorry

theorem orbit_separated_by_pell_gate {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1)
    {n : ℕ} (hnot : ∀ z : ℤ, (fEquiv ^ z) (min (s ^ 2) (2 * m ^ 2)) ≠ n) :
    let g := min (s ^ 2) (2 * m ^ 2)
    (n < g → ∀ z : ℤ, (fEquiv ^ z) n < g) ∧
    (g ≤ n → ∀ z : ℤ, g ≤ (fEquiv ^ z) n) := by sorry

theorem at_most_one_infinite_orbit {a b : ℕ}
    (ha : ¬ IsPeriodic f a) (hb : ¬ IsPeriodic f b) :
    ∃ z : ℤ, (fEquiv ^ z) a = b := by sorry

theorem all_below_periodic_iff_gate_periodic {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1) :
    let g := min (s ^ 2) (2 * m ^ 2)
    (∀ n < g, IsPeriodic f n) ↔ IsPeriodic f g := by sorry

theorem all_periodic_iff_all_pellG_periodic :
    (∀ n : ℕ, IsPeriodic f n) ↔ (∀ k : ℕ, IsPeriodic f (pellG k)) := by sorry

def altStep : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => if k % 2 = 0 then mirrorD (altStep k n) else mirrorA (altStep k n)

def PronicPairs (p : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ IsPronic (altStep k p) ∧ altStep k p ≠ p

theorem pronic_pairs_iff_periodic {p : ℕ} (hp : IsPronic p) :
    PronicPairs p ↔ IsPeriodic f p := by sorry

theorem infinite_orbit_has_unique_pronic {a : ℕ} (ha : ¬ IsPeriodic f a) :
    ∃! p : ℕ, IsPronic p ∧ ∃ z : ℤ, (fEquiv ^ z) a = p := by sorry

theorem at_most_one_unpaired_pronic {p₁ p₂ : ℕ}
    (hp₁ : IsPronic p₁) (hp₂ : IsPronic p₂)
    (hu₁ : ¬ PronicPairs p₁) (hu₂ : ¬ PronicPairs p₂) : p₁ = p₂ := by sorry

theorem all_periodic_iff_every_pronic_pairs :
    (∀ n : ℕ, IsPeriodic f n) ↔ (∀ p : ℕ, IsPronic p → PronicPairs p) := by sorry

theorem all_periodic_lt_1681 : ∀ n < 1681, IsPeriodic f n := by sorry

theorem pell_product_identity {s m : ℕ}
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1) :
    let g := min (s ^ 2) (2 * m ^ 2)
    2 * (s * m) ^ 2 = g * (g + 1) := by sorry

theorem pell_level_four_cycle {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hpell : (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = 1 ∨ (s : ℤ) ^ 2 - 2 * (m : ℤ) ^ 2 = -1) :
    let g := min (s ^ 2) (2 * m ^ 2)
    let p₀ := (g - 1) * g
    let p₁ := (g + 1) * (g + 2)
    IsPronic p₀ ∧ IsPronic p₁ ∧
    altStep 3 p₀ = p₁ ∧
    f^[2] p₀ = p₁ ∧
    f^[4] p₀ = p₀ ∧
    p₀ < mirrorD p₀ ∧ mirrorD p₀ < f p₀ ∧ f p₀ < p₁ := by sorry

theorem pellG_four_cycle (k : ℕ) :
    let g := pellG k
    altStep 3 ((g - 1) * g) = (g + 1) * (g + 2) ∧
    f^[4] ((g - 1) * g) = (g - 1) * g := by sorry

theorem pell_four_cycle_g8 :
    f 56 = 79 ∧ f 79 = 90 ∧ f 90 = 65 ∧ f 65 = 56 ∧ f^[4] 56 = 56 := by sorry

def tri (t : ℕ) : ℕ := t * (t + 1) / 2

def triIdx (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

def mirrorB (n : ℕ) : ℕ :=
  let t := triIdx n
  tri t + (tri (t + 1) - 1) - n

theorem mirrorB_involutive : Function.Involutive mirrorB := by sorry

theorem fTriEquiv_left_inv : Function.LeftInverse (mirrorB ∘ mirrorA) (mirrorA ∘ mirrorB) := by sorry

theorem fTriEquiv_right_inv : Function.RightInverse (mirrorB ∘ mirrorA) (mirrorA ∘ mirrorB) := by sorry

def fTriEquiv : Equiv.Perm ℕ where
  toFun := mirrorA ∘ mirrorB
  invFun := mirrorB ∘ mirrorA
  left_inv := fTriEquiv_left_inv
  right_inv := fTriEquiv_right_inv

theorem sqTri_eq (k : ℕ) : (pellS k * pellM k) ^ 2 = tri (pellG k) := by sorry

theorem triangular_all_periodic : ∀ n : ℕ, IsPeriodic (mirrorA ∘ mirrorB) n := by sorry

def pronic (s : ℕ) : ℕ := s * (s + 1)

def pronicIdx (n : ℕ) : ℕ := (Nat.sqrt (4 * n + 1) - 1) / 2

def mirrorC (n : ℕ) : ℕ :=
  let s := pronicIdx n
  pronic s + (pronic (s + 1) - 1) - n

theorem mirrorC_involutive : Function.Involutive mirrorC := by sorry

def pronicPhi (n : ℕ) : ℤ :=
  ((n - Nat.sqrt n ^ 2 : ℕ) : ℤ) - (Nat.sqrt n : ℤ)

theorem mirrorA_mirrorC_formula (n : ℕ) :
    let s := Nat.sqrt n
    let d := n - s ^ 2
    (mirrorA ∘ mirrorC) n = if s ≤ d then (s + 1) ^ 2 + (d + 2) else (s - 1) ^ 2 + d := by sorry

theorem pronicPhi_step (n : ℕ) : pronicPhi ((mirrorA ∘ mirrorC) n) = pronicPhi n + 1 := by sorry

theorem pronicPhi_iterate (n L : ℕ) :
    pronicPhi ((mirrorA ∘ mirrorC)^[L] n) = pronicPhi n + (L : ℤ) := by sorry

theorem pronic_no_periodic : ∀ n : ℕ, ¬ IsPeriodic (mirrorA ∘ mirrorC) n := by sorry

def mirror4 (n : ℕ) : ℕ :=
  let m := Nat.sqrt (n / 4)
  4 * m ^ 2 + (4 * (m + 1) ^ 2 - 1) - n

theorem mirror4_involutive : Function.Involutive mirror4 := by sorry

theorem quadSquare_all_periodic : ∀ n : ℕ, IsPeriodic (mirrorA ∘ mirror4) n := by sorry

theorem compPerm_left_inv {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) :
    Function.LeftInverse (τ₁ ∘ τ₀) (τ₀ ∘ τ₁) := by sorry

theorem compPerm_right_inv {τ₀ τ₁ : ℕ → ℕ}
    (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) :
    Function.RightInverse (τ₁ ∘ τ₀) (τ₀ ∘ τ₁) := by sorry

def compPerm {τ₀ τ₁ : ℕ → ℕ} (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁) :
    Equiv.Perm ℕ where
  toFun := τ₀ ∘ τ₁
  invFun := τ₁ ∘ τ₀
  left_inv := compPerm_left_inv h₀ h₁
  right_inv := compPerm_right_inv h₀ h₁

def IsCycleMax {τ₀ τ₁ : ℕ → ℕ} (h₀ : Function.Involutive τ₀) (h₁ : Function.Involutive τ₁)
    (m : ℕ) : Prop :=
  IsPeriodic (τ₀ ∘ τ₁) m ∧ ∀ z : ℤ, (compPerm h₀ h₁ ^ z) m ≤ m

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

def leak (x : ℕ) : ℕ :=
  ((Finset.range x).filter (fun n => x ≤ f n)).card

theorem quadSquare_block_confined (n : ℕ) :
    let m := Nat.sqrt (n / 4)
    4 * m ^ 2 ≤ (mirrorA ∘ mirror4) n ∧ (mirrorA ∘ mirror4) n < 4 * (m + 1) ^ 2 := by sorry

theorem leak_profile_100000_pellG :
    let L :=
      [pellG 0, pellG 0 + 1, pellG 1, pellG 1 + 1, pellG 2, pellG 2 + 1,
       pellG 3, pellG 3 + 1, pellG 4, pellG 4 + 1, pellG 5, pellG 5 + 1,
       pellG 6, pellG 6 + 1]
    L.length = 14 ∧ L.Nodup ∧
    (∀ x, 1 ≤ x → x ≤ 100000 → 1 ≤ leak x) ∧
    (∀ x, 1 ≤ x → x ≤ 100000 → leak x ≤ 496) ∧
    (1 ≤ 99954 ∧ 99954 ≤ 100000 ∧ leak 99954 = 496) ∧
    (∀ x, 1 ≤ x → x ≤ 100000 → (leak x = 1 ↔ x ∈ L)) := by sorry

theorem leak_profile_2000000_pellG :
    let L :=
      [pellG 0, pellG 0 + 1, pellG 1, pellG 1 + 1, pellG 2, pellG 2 + 1,
       pellG 3, pellG 3 + 1, pellG 4, pellG 4 + 1, pellG 5, pellG 5 + 1,
       pellG 6, pellG 6 + 1, pellG 7, pellG 7 + 1, pellG 8, pellG 8 + 1]
    L.length = 18 ∧ L.Nodup ∧
    (∀ x, 1 ≤ x → x ≤ 2000000 → 1 ≤ leak x) ∧
    (∀ x, 1 ≤ x → x ≤ 2000000 → leak x ≤ 2258) ∧
    (1 ≤ 1994266 ∧ 1994266 ≤ 2000000 ∧ leak 1994266 = 2258) ∧
    (∀ x, 1 ≤ x → x ≤ 2000000 → (leak x = 1 ↔ x ∈ L)) := by sorry

theorem gate_orbit_1 :
    pellG 0 = 1 ∧ PellGateOrbitSpec 1 4 0 6 0 6 := by sorry

theorem gate_orbit_2 :
    pellG 1 = 8 ∧ PellGateOrbitSpec 8 28 2 47 2 12 := by sorry

theorem gate_orbit_3 :
    pellG 2 = 49 ∧ PellGateOrbitSpec 49 28 19 161 30 132 := by sorry

theorem gate_orbit_4 :
    pellG 3 = 288 ∧ PellGateOrbitSpec 288 128 204 390 210 342 := by sorry

theorem gate_orbit_5 :
    pellG 4 = 1681 ∧ PellGateOrbitSpec 1681 92 1473 1905 1640 1722 := by sorry

theorem gate_orbit_6 :
    pellG 5 = 9800 ∧ PellGateOrbitSpec 9800 472 8507 10812 8556 10100 := by sorry

theorem gate_orbit_7 :
    pellG 6 = 57121 ∧ PellGateOrbitSpec 57121 548 55809 59528 56406 57360 := by sorry

theorem gate_orbit_8 :
    pellG 7 = 332928 ∧ PellGateOrbitSpec 332928 1272 327200 347763 331200 335820 := by sorry

theorem gate_orbit_9 :
    pellG 8 = 1940449 ∧ PellGateOrbitSpec 1940449 8588 1905161 1948134 1908542 1947420 := by sorry

theorem gate_orbit_10 :
    pellG 9 = 11309768 ∧ PellGateOrbitSpec 11309768 6788 11262869 11356760 11286240 11333322 := by sorry

theorem gate_orbit_11 :
    pellG 10 = 65918161 ∧ PellGateOrbitSpec 65918161 99556 65762890 66238781 65877572 66235182 := by sorry

theorem gate_orbit_12 :
    pellG 11 = 384199200 ∧ PellGateOrbitSpec 384199200 11048 383824187 384472463 383905242 384258006 := by sorry

theorem gate_orbit_13 :
    pellG 12 = 2239277041 ∧ PellGateOrbitSpec 2239277041 862132 2237008528 2241544865 2238188790 2239986912 := by sorry

theorem gate_orbit_14 :
    pellG 13 = 13051463048 ∧ PellGateOrbitSpec 13051463048 169552 13049278148 13054368031 13050891840 13053633756 := by sorry

theorem gate_orbit_15 :
    pellG 14 = 76069501249 ∧ PellGateOrbitSpec 76069501249 399692 76064224545 76078849198 76065915800 76073086782 := by sorry

theorem all_periodic_lt_g15 : ∀ n < 76069501249, IsPeriodic f n := by sorry

theorem isPeriodic_pellG_24 :
    pellG 24 = 3441313796169221281 ∧ IsPeriodic f 3441313796169221281 := by sorry

theorem all_periodic_lt_g25 : ∀ n < 3441313796169221281, IsPeriodic f n := by sorry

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
    (∀ n < 76069501249, IsPeriodic f n) := by sorry

theorem cycle_of_2_full :
    f^[28] 2 = 2 ∧
    (∀ j, 0 < j → j < 28 → f^[j] 2 ≠ 2) ∧
    (∀ z : ℤ, 2 ≤ (fEquiv ^ z) 2 ∧ (fEquiv ^ z) 2 ≤ 47) ∧
    (∃ z : ℤ, (fEquiv ^ z) 2 = 47) ∧
    f^[14] 2 = 12 ∧
    IsPronic 2 ∧ IsPronic 12 := by sorry

theorem longest_cycle_100000 :
    f^[4392] 65537 = 65537 ∧
    (∀ j, 0 < j → j < 4392 → f^[j] 65537 ≠ 65537) ∧
    (∀ z : ℤ, 65537 ≤ (fEquiv ^ z) 65537 ∧ (fEquiv ^ z) 65537 ≤ 77256) ∧
    (∃ z : ℤ, (fEquiv ^ z) 65537 = 77256) := by sorry

theorem census_AD_100000 :
    ∃ S : Finset ℕ,
      S.card = 450 ∧
      (∀ m ∈ S, IsCycleMax mirrorA_involutive mirrorD_involutive m) ∧
      (∀ m₁ ∈ S, ∀ m₂ ∈ S, (∃ z : ℤ, (fEquiv ^ z) m₁ = m₂) → m₁ = m₂) ∧
      (∀ m ∈ S, ∃ z : ℤ, (fEquiv ^ z) m ≤ 100000) ∧
      (∀ v ≤ 100000, ∃! m, m ∈ S ∧ ∃ z : ℤ, (fEquiv ^ z) m = v) ∧
      (∀ m ∈ S, ∃ L, 0 < L ∧ 4 ∣ L ∧ L ≤ 4392 ∧ f^[L] m = m) ∧
      (∀ m ∈ S, (∀ z : ℤ, 0 < (fEquiv ^ z) m) →
        m = 47 ∨ ∀ z : ℤ, 2 * m < 47 * (fEquiv ^ z) m) := by sorry

theorem census_AB_100000 :
    ∃ S : Finset ℕ,
      S.card = 727 ∧
      (∀ m ∈ S, IsCycleMax mirrorA_involutive mirrorB_involutive m) ∧
      (∀ m₁ ∈ S, ∀ m₂ ∈ S, (∃ z : ℤ, (fTriEquiv ^ z) m₁ = m₂) → m₁ = m₂) ∧
      (∀ m ∈ S, ∃ z : ℤ, (fTriEquiv ^ z) m ≤ 100000) ∧
      (∀ v ≤ 100000, ∃! m, m ∈ S ∧ ∃ z : ℤ, (fTriEquiv ^ z) m = v) := by sorry

theorem f_first_25 :
    (List.range 25).map f =
      [3, 0, 5, 6, 7, 8, 1, 2, 23, 24, 9, 10, 11, 12, 13, 14, 15, 4, 29, 30, 31, 32, 33, 34, 35] := by sorry

theorem cycle_of_0 : f 0 = 3 ∧ f 3 = 6 ∧ f 6 = 1 ∧ f 1 = 0 ∧ f^[4] 0 = 0 := by sorry

theorem neighbour_AC_orbit_10 :
    (mirrorA ∘ mirrorC) 10 = 5 ∧
    (mirrorA ∘ mirrorC) 5 = 2 ∧
    (mirrorA ∘ mirrorC) 2 = 7 ∧
    (mirrorA ∘ mirrorC) 7 = 14 ∧
    (mirrorA ∘ mirrorC) 14 = 23 := by sorry

theorem sqTri_walls_first_5 :
    (List.range 5).map (fun k => (pellS k * pellM k) ^ 2) = [1, 36, 1225, 41616, 1413721] ∧
    ∀ k < 5, (pellS k * pellM k) ^ 2 = tri (pellG k) := by sorry

theorem pell_four_cycles_first_6 :
    ∀ k < 6, let g := pellG k
      altStep 3 ((g - 1) * g) = (g + 1) * (g + 2) ∧ f^[4] ((g - 1) * g) = (g - 1) * g := by sorry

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
        altStep 3 ((g - 1) * g) = (g + 1) * (g + 2) ∧ f^[4] ((g - 1) * g) = (g - 1) * g)) := by sorry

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
     (∀ x, 1 ≤ x → x ≤ 2000000 → (leak x = 1 ↔ x ∈ L))) := by sorry

theorem pellG_four_cycle_full (k : ℕ) :
    let g := pellG k
    let p₀ := (g - 1) * g
    let p₁ := (g + 1) * (g + 2)
    IsPronic p₀ ∧ IsPronic p₁ ∧
    altStep 3 p₀ = p₁ ∧
    f^[2] p₀ = p₁ ∧
    f^[4] p₀ = p₀ ∧
    p₀ < mirrorD p₀ ∧ mirrorD p₀ < f p₀ ∧ f p₀ < p₁ := by sorry

end TwoMirrors
