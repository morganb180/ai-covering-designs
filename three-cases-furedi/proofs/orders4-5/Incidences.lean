import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset BigOperators
namespace L14Incidences

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def degree (B : J → Finset X) (x : X) : ℕ := (univ.filter (fun j => x ∈ B j)).card

def loads (B : J → Finset X) (w : X → ℚ) (j : J) : ℚ := ∑ x ∈ B j, w x

def covers (B : J → Finset X) : Prop := ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j

theorem row_bound_actual (B : J → Finset X) (hcov : covers B)
    (w : X → ℚ) (hw0 : ∀ x, 0 ≤ w x) (x : X) :
    (∑ y, w y) + ((degree B x : ℚ) - 1) * w x ≤
      ∑ j ∈ univ.filter (fun j => x ∈ B j), loads B w j := by
  set S := univ.filter (fun j => x ∈ B j) with hS
  unfold loads
  have hrw : ∑ j ∈ S, ∑ y ∈ B j, w y = ∑ y, w y * ((S.filter (fun j => y ∈ B j)).card : ℚ) := by
    have h1 : ∀ j ∈ S, ∑ y ∈ B j, w y = ∑ y, if y ∈ B j then w y else 0 := by
      intro j _; rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlow : ∑ y, w y * ((S.filter (fun j => y ∈ B j)).card : ℚ)
      ≥ ∑ y, (w y + if y = x then ((degree B x : ℚ) - 1) * w x else 0) := by
    apply Finset.sum_le_sum; intro y _
    by_cases hyx : y = x
    · subst hyx
      have : S.filter (fun j => y ∈ B j) = S := by
        ext j; simp [hS]
      rw [this]; simp [degree, hS]; ring_nf; rfl
    · obtain ⟨j, hxj, hyj⟩ := hcov x y
      have hpos : 1 ≤ (S.filter (fun j => y ∈ B j)).card := by
        apply Finset.card_pos.mpr; exact ⟨j, by simp [hS, hxj, hyj]⟩
      simp only [hyx, ite_false, add_zero]
      have hpos' : (1:ℚ) ≤ ((S.filter (fun j => y ∈ B j)).card : ℚ) := by exact_mod_cast hpos
      nlinarith [hw0 y]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ x] at hlow
  simp at hlow
  linarith

theorem row_bound (B : J → Finset X) (hcov : covers B)
    (w : X → ℚ) (hw0 : ∀ x, 0 ≤ w x) (t : ℚ)
    (hload : ∀ j, loads B w j ≤ t) (x : X) :
    (∑ y, w y) + ((degree B x : ℚ) - 1) * w x ≤ (degree B x : ℚ) * t := by
  apply (row_bound_actual B hcov w hw0 x).trans
  have hh := Finset.sum_le_sum (s := univ.filter (fun j => x ∈ B j)) (fun j _ => hload j)
  simpa [degree, Finset.sum_const, nsmul_eq_mul] using hh

theorem double_count (B : J → Finset X) (w : X → ℚ) :
    ∑ x, (degree B x : ℚ) * w x = ∑ j, loads B w j := by
  unfold loads
  have h1 : ∀ j, ∑ x ∈ B j, w x = ∑ x, if x ∈ B j then w x else 0 := by
    intro j; rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

/-! Cardinality moments for the low-type subfamily. -/
def pic (P : Finset X) (B : J → Finset X) (j : J) : ℚ := ((P ∩ B j).card : ℚ)

theorem low_moments (B : J → Finset X) (hc : covers B) (P : Finset X)
    (r : ℕ) (hdeg : ∀ x ∈ P, degree B x = r) :
    (∑ j, pic P B j) = (P.card : ℚ)*r ∧
    (P.card : ℚ)*((P.card : ℚ)+r-1) ≤ ∑ j, pic P B j * pic P B j := by
  let v : X → ℚ := fun x => if x ∈ P then 1 else 0
  have hv : ∀ x, 0 ≤ v x := by intro x; unfold v; split <;> norm_num
  have hvc : ∑ x, v x = (P.card : ℚ) := by
    simp [v, Finset.sum_ite_mem]
  have hvp : ∀ j, loads B v j = pic P B j := by
    intro j
    simp [loads, pic, v, Finset.sum_ite_mem, inter_comm]
  constructor
  · have H := double_count B v
    simp_rw [hvp] at H
    rw [← H]
    simp only [v, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    simp [Finset.sum_congr rfl fun x hx => congrArg (fun n : ℕ => (n : ℚ)) (hdeg x hx),
      Finset.sum_const, nsmul_eq_mul]
  · have hrow : ∀ x ∈ P, ((P.card : ℚ)+r-1) ≤
          ∑ j ∈ univ.filter (fun j => x ∈ B j), pic P B j := by
      intro x hx
      have H := row_bound_actual B hc v hv x
      simp only [hvc, hvp, hdeg x hx, v, hx, ite_true, mul_one] at H
      linarith
    have H := Finset.sum_le_sum (s := P) hrow
    rw [Finset.sum_const, nsmul_eq_mul] at H
    have hrewrite : ∀ x ∈ P, (∑ j ∈ univ.filter (fun j => x ∈ B j), pic P B j) =
        ∑ j, if x ∈ B j then pic P B j else 0 := by
      intro x _
      exact Finset.sum_filter (p := fun j => x ∈ B j) (f := pic P B)
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm] at H
    simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul] at H
    simpa [pic] using H

theorem eleven_lows_no_single_column (B : Fin 14 → Finset X) (hc : covers B)
    (P : Finset X) (hP : P.card = 11) (hd : ∀ x ∈ P, degree B x = 4)
    (hmax : ∀ j, pic P B j ≤ 4) (j : Fin 14) : pic P B j ≠ 1 := by
  intro hp
  have hcard : (P ∩ B j).card = 1 := by
    unfold pic at hp
    exact_mod_cast hp
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (hcard ▸ (by decide : 0 < 1))
  have hxP := (Finset.mem_inter.mp hx).1
  have hxB := (Finset.mem_inter.mp hx).2
  let v : X → ℚ := fun x => if x ∈ P then 1 else 0
  have hv : ∀ x, 0 ≤ v x := by intro x; unfold v; split <;> norm_num
  have hvc : ∑ x, v x = 11 := by simp [v, Finset.sum_ite_mem, hP]
  have hvp : ∀ j, loads B v j = pic P B j := by
    intro j
    simp [loads, pic, v, Finset.sum_ite_mem, inter_comm]
  let S := univ.filter (fun i => x ∈ B i)
  have hjS : j ∈ S := by simp [S,hxB]
  have hs : S.card = 4 := hd x hxP
  have hE : (S.erase j).card = 3 := by simp [Finset.card_erase_of_mem hjS, hs]
  have hr := row_bound_actual B hc v hv x
  simp only [hvc, hvp, hd x hxP, v, hxP, ite_true, mul_one] at hr
  change _ ≤ ∑ i ∈ S, pic P B i at hr
  have H := Finset.sum_le_sum (s := S.erase j) (fun i _ => hmax i)
  rw [Finset.sum_const, nsmul_eq_mul,hE] at H
  have H2 := Finset.sum_erase_add (s := S) (f := pic P B) hjS
  norm_num at hr H
  linarith

theorem eleven_lows_has_empty_column (B : Fin 14 → Finset X) (hc : covers B)
    (P : Finset X) (hP : P.card = 11) (hd : ∀ x ∈ P, degree B x = 4)
    (hmax : ∀ j, pic P B j ≤ 4) : ∃ j, (P ∩ B j).card = 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨h1,h2⟩ := low_moments B hc P 4 hd
  norm_num [hP] at h1 h2
  have hI : ∀ j, pic P B j * pic P B j + 8 ≤ 6 * pic P B j := by
    intro j
    have hne := eleven_lows_no_single_column B hc P hP hd hmax j
    have h4 : (P ∩ B j).card ≤ 4 := by
      have H := hmax j
      unfold pic at H
      exact_mod_cast H
    have h1n : (P ∩ B j).card ≠ 1 := by
      intro H; exact hne (by simp [pic,H])
    have hv : (P ∩ B j).card = 2 ∨ (P ∩ B j).card = 3 ∨ (P ∩ B j).card = 4 := by
      have := hn j
      omega
    rcases hv with a|a|a <;> norm_num [pic,a]
  have H := Finset.sum_le_sum (s := (univ : Finset (Fin 14))) (fun j _ => hI j)
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,h1] at H
  norm_num [nsmul_eq_mul] at H
  linarith

section BasicLoad
variable (B : Fin 14 → Finset X) (hc : covers B) (w : X → ℚ)
  (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69) {l : ℚ}
  (hload : ∀ j, loads B w j ≤ l) (hl : l < 21)
include hc hw h69 hload hl

theorem deg_ge4 (x : X) : 4 ≤ degree B x := by
  obtain ⟨j,hj,_⟩ := hc x x
  have h1 : 1 ≤ degree B x := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  have h1' : (1:ℚ) ≤ (degree B x : ℚ) := by exact_mod_cast h1
  have h0 : 0 ≤ l := (Finset.sum_nonneg fun y _ => hw y).trans (hload j)
  have hr := row_bound B hc w hw l hload x
  rw [h69] at hr
  by_contra hn
  have H : (degree B x : ℚ) ≤ 3 := by exact_mod_cast (show degree B x ≤ 3 by omega)
  nlinarith [mul_nonneg (show 0 ≤ (degree B x : ℚ)-1 by linarith) (hw x),
    mul_nonneg (show 0 ≤ 3-(degree B x : ℚ) by linarith) h0]

theorem low_cap (x : X) (hd : degree B x = 4) : w x < 5 := by
  have hr := row_bound B hc w hw l hload x
  rw [h69,hd] at hr
  norm_num at hr
  linarith

theorem high_cap_five (x : X) (hd : degree B x = 5) : w x < 9 := by
  have hr := row_bound B hc w hw l hload x
  rw [h69,hd] at hr
  norm_num at hr
  linarith

theorem surplus_lt : ∑ x, ((degree B x : ℚ) - 4) * w x < 18 := by
  have ht : ∑ j, loads B w j ≤ 14*l := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (univ : Finset (Fin 14))) (fun j _ => hload j))
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, double_count, ← Finset.mul_sum, h69]
  linarith

end BasicLoad

/-! Additional combinatorial links for the lower bound. -/
def lowSet (B : Fin 14 → Finset X) : Finset X := univ.filter fun x => degree B x = 4

def highSet (B : Fin 14 → Finset X) : Finset X := univ.filter fun x => degree B x ≠ 4

theorem sum_partition (B : Fin 14 → Finset X) (v : X → ℚ) :
    (∑ x ∈ lowSet B, v x) + (∑ x ∈ highSet B, v x) = ∑ x, v x := by
  simpa [lowSet,highSet] using
    (Finset.sum_filter_add_sum_filter_not (s := (univ : Finset X))
       (p := fun x => degree B x = 4) (f := v))

theorem outside_column_bound (B : Fin 14 → Finset X) (w : X → ℚ)
    (hdeg : ∀ x, 4 ≤ degree B x) (hw : ∀ x, 0 ≤ w x)
    (j : Fin 14) (he : (lowSet B ∩ B j).card = 0) :
    4 * (∑ x, w x) ≤ ∑ k ∈ univ.erase j, loads B w k := by
  have he' : lowSet B ∩ B j = ∅ := Finset.card_eq_zero.mp he
  have hload' : loads B w j = ∑ x, (if x ∈ B j then w x else 0) := by
    simp [loads, Finset.sum_ite_mem]
  have H := Finset.sum_erase_add (s := (univ : Finset (Fin 14)))
      (f := loads B w) (Finset.mem_univ j)
  rw [← double_count, hload'] at H
  have hh : ∑ x, 4*w x + (∑ x, (if x ∈ B j then w x else 0)) ≤
       ∑ x, (degree B x : ℚ)*w x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hxj : x ∈ B j
    · have hnot : degree B x ≠ 4 := by
        intro hx
        have hmem : x ∈ lowSet B ∩ B j := by simp [lowSet,hx,hxj]
        simpa [he'] using hmem
      have hd : (5:ℚ) ≤ (degree B x:ℚ) := by
        exact_mod_cast (show 5 ≤ degree B x by have := hdeg x; omega)
      simp [hxj]
      nlinarith [mul_nonneg (show 0 ≤ (degree B x:ℚ)-5 by linarith) (hw x)]
    · have hd : (4:ℚ) ≤ (degree B x:ℚ) := by exact_mod_cast hdeg x
      simp [hxj]
      nlinarith [mul_nonneg (show 0 ≤ (degree B x:ℚ)-4 by linarith) (hw x)]
  rw [← Finset.mul_sum] at hh
  linarith

theorem high_meets_lows (B : Fin 14 → Finset X) (hc : covers B)
    (P : Finset X) (x : X) (hx : x ∉ P) :
    (P.card : ℚ) ≤ ∑ j ∈ univ.filter (fun j => x ∈ B j), pic P B j := by
  let v : X → ℚ := fun y => if y ∈ P then 1 else 0
  have h0 : ∀ y, 0 ≤ v y := by intro y; unfold v; split <;> norm_num
  have hm : ∑ y, v y = (P.card : ℚ) := by simp [v,Finset.sum_ite_mem]
  have hv : ∀ j, loads B v j = pic P B j := by
    intro j
    simp [loads,pic,v,Finset.sum_ite_mem,inter_comm]
  have h := row_bound_actual B hc v h0 x
  simpa [hm,hv,v,hx] using h

theorem low_and_deficit (B : Fin 14 → Finset X) (w : X → ℚ)
    (hcap : ∀ x ∈ lowSet B, w x ≤ 5) (j : Fin 14) :
    5*pic (lowSet B) B j - (5 * ((lowSet B).card : ℚ) - ∑ x ∈ lowSet B, w x) ≤
      ∑ x ∈ lowSet B ∩ B j, w x := by
  have H := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_left (s₁ := lowSet B) (s₂ := B j))
      (f := fun x => (5:ℚ)-w x) (fun x hx _ => sub_nonneg.mpr (hcap x hx))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at H
  unfold pic
  linarith

theorem load_partition (B : Fin 14 → Finset X) (w : X → ℚ) (j : Fin 14) :
    loads B w j = (∑ x ∈ lowSet B ∩ B j, w x) + ∑ x ∈ highSet B ∩ B j, w x := by
  have H := Finset.sum_filter_add_sum_filter_not (s := B j)
      (p := fun x => degree B x = 4) (f := w)
  have he : lowSet B ∩ B j = (B j).filter (fun x => degree B x = 4) := by
    ext x; simp [lowSet,and_comm]
  have he' : highSet B ∩ B j = (B j).filter (fun x => degree B x ≠ 4) := by
    ext x; simp [highSet,and_comm]
  simpa [loads,he,he'] using H.symm

theorem high_mass_lt (B : Fin 14 → Finset X) (w : X → ℚ)
    (hdeg : ∀ x, 4 ≤ degree B x) (hw : ∀ x, 0 ≤ w x)
    (hex : ∑ x, ((degree B x : ℚ)-4)*w x < 18) :
    ∑ x ∈ highSet B,w x < 18 := by
  have H := sum_partition B (fun x => ((degree B x : ℚ)-4)*w x)
  have HL : ∑ x ∈ lowSet B, ((degree B x : ℚ)-4)*w x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have := (Finset.mem_filter.mp hx).2
    simp [this]
  rw [HL,zero_add] at H
  have HH : ∑ x ∈ highSet B,w x ≤ ∑ x ∈ highSet B,((degree B x : ℚ)-4)*w x := by
    apply Finset.sum_le_sum
    intro x hx
    have hne := (Finset.mem_filter.mp hx).2
    have hd : (5:ℚ) ≤ (degree B x:ℚ) := by
      exact_mod_cast (show 5 ≤ degree B x by have := hdeg x; omega)
    nlinarith [mul_nonneg (show 0 ≤ (degree B x:ℚ)-5 by linarith) (hw x)]
  linarith

theorem exclude_eleven_full_core (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69)
    (l : ℚ) (hload : ∀ j, loads B w j ≤ l) (hl : l < 21)
    (h11 : (lowSet B).card = 11) : False := by
  have hd := deg_ge4 B hc w hw h69 hload hl
  have hcap : ∀ x ∈ lowSet B, w x ≤ 5 := by
    intro x hx
    exact (low_cap B hc w hw h69 hload hl x (Finset.mem_filter.mp hx).2).le
  have hs := sum_partition B w
  rw [h69] at hs
  have hH := high_mass_lt B w hd hw (surplus_lt B hc w hw h69 hload hl)
  have hpmax : ∀ j, pic (lowSet B) B j ≤ 4 := by
    intro j
    have H := low_and_deficit B w hcap j
    rw [h11] at H
    norm_num at H
    have H2 := load_partition B w j
    have H3 : 0 ≤ ∑ x ∈ highSet B ∩ B j, w x := Finset.sum_nonneg fun x _ => hw x
    have hpc : (lowSet B ∩ B j).card ≤ 4 := by
      by_contra hn
      have hp : (5:ℚ) ≤ pic (lowSet B) B j := by
        unfold pic
        exact_mod_cast (show 5 ≤ (lowSet B ∩ B j).card by omega)
      linarith [hload j]
    unfold pic
    exact_mod_cast hpc
  obtain ⟨j,hj⟩ := eleven_lows_has_empty_column B hc (lowSet B) h11
      (fun x hx => (Finset.mem_filter.mp hx).2) hpmax
  have H := outside_column_bound B w hd hw j hj
  rw [h69] at H
  have U := Finset.sum_le_sum (s := (univ : Finset (Fin 14)).erase j) (fun k _ => hload k)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ j)] at U
  have hc13 : (((Fintype.card (Fin 14) - 1 : ℕ) : ℚ)) = 13 := by decide
  rw [Finset.card_univ, hc13] at U
  linarith

theorem low_card_bounds (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69)
    (l : ℚ) (hload : ∀ j, loads B w j ≤ l) (hl : l < 21) :
    12 ≤ (lowSet B).card := by
  have hd := deg_ge4 B hc w hw h69 hload hl
  have hs := sum_partition B w
  rw [h69] at hs
  have hH := high_mass_lt B w hd hw (surplus_lt B hc w hw h69 hload hl)
  have hc' : (∑ x ∈ lowSet B, w x) ≤ 5*((lowSet B).card:ℚ) := by
    calc
      _ ≤ ∑ _x ∈ lowSet B, (5:ℚ) := Finset.sum_le_sum (fun x hx =>
        (low_cap B hc w hw h69 hload hl x (Finset.mem_filter.mp hx).2).le)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  by_contra hb
  by_cases h11 : (lowSet B).card = 11
  · exact exclude_eleven_full_core B hc w hw h69 l hload hl h11
  have h10 : ((lowSet B).card : ℚ) ≤ 10 := by
    exact_mod_cast (show (lowSet B).card ≤ 10 by omega)
  linarith

theorem upper_low_column (B : Fin 14 → Finset X) (w : X → ℚ)
    (hcap : ∀ x ∈ lowSet B, w x ≤ 5) (j : Fin 14) :
    ∑ x ∈ lowSet B ∩ B j, w x ≤ 5*pic (lowSet B) B j := by
  calc
    _ ≤ ∑ _x ∈ lowSet B ∩ B j, (5:ℚ) :=
      Finset.sum_le_sum (fun x hx => hcap x (Finset.mem_inter.mp hx).1)
    _ = _ := by simp [pic,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem surplus_high_eq (B : Fin 14 → Finset X) (w : X → ℚ) :
    (∑ x, ((degree B x:ℚ)-4)*w x) = ∑ x ∈ highSet B, ((degree B x:ℚ)-4)*w x := by
  have H := sum_partition B (fun x => ((degree B x : ℚ)-4)*w x)
  have HL : ∑ x ∈ lowSet B, ((degree B x : ℚ)-4)*w x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have := (Finset.mem_filter.mp hx).2
    simp [this]
  rw [HL,zero_add] at H
  exact H.symm

theorem exclude_twelve_one (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69)
    (l : ℚ) (hload : ∀ j, loads B w j ≤ l) (hl : l < 21)
    (h12 : (lowSet B).card = 12) (a : X) (ha : highSet B = {a}) : False := by
  have hma : a ∈ highSet B := by rw [ha]; simp
  have hna : a ∉ lowSet B := by
    have hn := (Finset.mem_filter.mp hma).2
    simp [lowSet,hn]
  have hcap : ∀ x ∈ lowSet B, w x < 5 := by
    intro x hx
    exact low_cap B hc w hw h69 hload hl x (Finset.mem_filter.mp hx).2
  have hH := sum_partition B w
  simp [ha,h69] at hH
  have hL : ∑ x ∈ lowSet B,w x < 60 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (lowSet B).card by rw [h12]; decide)
    have H := Finset.sum_lt_sum (s := lowSet B) (g := fun _ => (5:ℚ))
      (fun x hx => (hcap x hx).le) ⟨x,hx,hcap x hx⟩
    norm_num [h12,Finset.sum_const,nsmul_eq_mul] at H; exact H
  have h9 : 9 < w a := by linarith
  have E := surplus_lt B hc w hw h69 hload hl
  rw [surplus_high_eq,ha,Finset.sum_singleton] at E
  have hd5 : degree B a = 5 := by
    have H : 4 ≤ degree B a := deg_ge4 B hc w hw h69 hload hl a
    have hn := (Finset.mem_filter.mp hma).2
    by_contra Hn
    have H6 : (6:ℚ) ≤ (degree B a:ℚ) := by
      exact_mod_cast (show 6 ≤ degree B a by omega)
    nlinarith [mul_nonneg (show 0 ≤ (degree B a:ℚ)-6 by linarith) (hw a)]
  have hp : ∀ j, a ∈ B j → pic (lowSet B) B j ≤ 2 := by
    intro j hj
    have L := low_and_deficit B w (fun x hx => (hcap x hx).le) j
    rw [h12] at L
    norm_num at L
    have F := load_partition B w j
    simp [ha,hj] at F
    have hcard : (lowSet B ∩ B j).card ≤ 2 := by
      by_contra Hn
      have H3 : (3:ℚ) ≤ pic (lowSet B) B j := by
        unfold pic
        exact_mod_cast (show 3 ≤ (lowSet B ∩ B j).card by omega)
      linarith [hload j]
    unfold pic
    exact_mod_cast hcard
  have H := high_meets_lows B hc (lowSet B) a hna
  rw [h12] at H
  have U := Finset.sum_le_sum (s := univ.filter (fun j => a ∈ B j))
      (fun j hj => hp j (Finset.mem_filter.mp hj).2)
  change _ ≤ ∑ _j ∈ univ.filter (fun j => a ∈ B j), (2:ℚ) at U
  rw [Finset.sum_const,nsmul_eq_mul] at U
  change _ ≤ (degree B a:ℚ)*2 at U
  rw [hd5] at U
  norm_num at U H
  linarith

theorem exclude_no_high (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69)
    (l : ℚ) (hload : ∀ j, loads B w j ≤ l) (hl : l < 21)
    (hcX : Fintype.card X ≤ 14)
    (ht : Fintype.card X = 14 → ∀ j, loads B w j = l)
    (hh : highSet B = ∅) : False := by
  have hd : ∀ x, degree B x = 4 := by
    intro x
    by_contra H
    have hmem : x ∈ highSet B := by simp [highSet,H]
    simpa [hh] using hmem
  have ht14 : Fintype.card X = 14 := by
    by_contra hn
    have h13 : (Fintype.card X:ℚ) ≤ 13 := by exact_mod_cast (show Fintype.card X ≤ 13 by omega)
    have H := Finset.sum_le_sum (s := (univ:Finset X))
       (fun x _ => (low_cap B hc w hw h69 hload hl x (hd x)).le)
    rw [h69] at H
    simp [Finset.sum_const,nsmul_eq_mul] at H
    linarith
  have HE := double_count B w
  simp_rw [hd,ht ht14] at HE
  rw [← Finset.mul_sum,h69,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at HE
  have HH := Finset.sum_le_sum (s := (univ:Finset X)) (fun x _ =>
    (show (3:ℚ)*w x ≤ 4*l-69 by
      have H := row_bound B hc w hw l hload x
      rw [h69,hd x] at H
      norm_num at H
      linarith))
  rw [← Finset.mul_sum,h69,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ht14] at HH
  norm_num at HE HH
  linarith

#print axioms exclude_no_high
#print axioms exclude_twelve_one
#print axioms low_card_bounds
#print axioms exclude_eleven_full_core
#print axioms high_meets_lows
#print axioms low_moments
#print axioms eleven_lows_no_single_column
#print axioms eleven_lows_has_empty_column
#print axioms row_bound_actual
#print axioms row_bound
#print axioms double_count
#print axioms deg_ge4
#print axioms low_cap
#print axioms high_cap_five
#print axioms surplus_lt

end L14Incidences
