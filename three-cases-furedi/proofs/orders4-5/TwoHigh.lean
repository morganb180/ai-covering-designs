import Incidences
import Arithmetic
import Mathlib.Tactic.IntervalCases

open Finset BigOperators L14Incidences
namespace L14TwoHigh
variable {X : Type} [Fintype X] [DecidableEq X]

theorem sum_pair_part (B : Fin 14 → Finset X) (v : X → ℚ) (a b : X) (hab : a ≠ b)
    (j : Fin 14) :
    (∑ x ∈ ({a,b} : Finset X) ∩ B j, v x) =
      (if a ∈ B j then v a else 0)+(if b ∈ B j then v b else 0) := by
  calc
    _ = ∑ x ∈ ({a,b} : Finset X), (if x ∈ B j then v x else 0) :=
      (Finset.sum_ite_mem (s := ({a,b} : Finset X)) (t := B j) (f := v)).symm
    _ = _ := by rw [Finset.sum_insert (by simpa using hab),Finset.sum_singleton]

theorem two_five_closed (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69)
    (l : ℚ) (hload : ∀ j, loads B w j ≤ l) (hl : l < 21)
    (h12 : (lowSet B).card = 12) (a b : X) (hab : a ≠ b)
    (hpair : highSet B = {a,b}) (ht : ∀ j, loads B w j = l)
    (h20 : 20 < l) (hH : w a + w b < 18)
    (ha5 : degree B a = 5) (hb5 : degree B b = 5) : False := by
  have ha9 := high_cap_five B hc w hw h69 hload hl a ha5
  have hb9 := high_cap_five B hc w hw h69 hload hl b hb5
  have hcap : ∀ x ∈ lowSet B, w x ≤ 5 :=
    fun x hx => (low_cap B hc w hw h69 hload hl x (Finset.mem_filter.mp hx).2).le
  let ia : Fin 14 → ℚ := fun j => if a ∈ B j then 1 else 0
  let ib : Fin 14 → ℚ := fun j => if b ∈ B j then 1 else 0
  have hsum : ∀ j, 5-2*ia j-2*ib j ≤ pic (lowSet B) B j := by
    intro j
    have H := upper_low_column B w hcap j
    have E := load_partition B w j
    rw [ht j,hpair,sum_pair_part B w a b hab] at E
    have hnot (n : ℕ) (hn : pic (lowSet B) B j < (n : ℚ)) :
        pic (lowSet B) B j ≤ ((n-1 : ℕ) : ℚ) := by
      unfold pic at hn ⊢
      have hh : (lowSet B ∩ B j).card < n := by exact_mod_cast hn
      exact_mod_cast (show (lowSet B ∩ B j).card ≤ n-1 by omega)
    by_cases hA : a ∈ B j <;> by_cases hB : b ∈ B j
    · simp [ia,ib,hA,hB] at E ⊢
      by_contra hn
      push Not at hn
      have H1 := hnot 1 (by norm_num; linarith)
      norm_num at H1
      linarith
    · simp [ia,ib,hA,hB] at E ⊢
      by_contra hn
      push Not at hn
      have H1 := hnot 3 (by norm_num; linarith)
      norm_num at H1
      linarith
    · simp [ia,ib,hA,hB] at E ⊢
      by_contra hn
      push Not at hn
      have H1 := hnot 3 (by norm_num; linarith)
      norm_num at H1
      linarith
    · simp [ia,ib,hA,hB] at E ⊢
      by_contra hn
      push Not at hn
      have H1 := hnot 5 (by simpa using hn)
      norm_num at H1
      linarith
  have hia : ∑ j, ia j = 5 := by
    have E : ∑ j, ia j = (degree B a : ℚ) := by
      simp [ia,degree,← Finset.sum_filter]
    simpa [ha5] using E
  have hib : ∑ j, ib j = 5 := by
    have E : ∑ j, ib j = (degree B b : ℚ) := by
      simp [ib,degree,← Finset.sum_filter]
    simpa [hb5] using E
  have H := Finset.sum_le_sum (s := (univ : Finset (Fin 14))) (fun j _ => hsum j)
  simp_rw [Finset.sum_sub_distrib,← Finset.mul_sum,hia,hib] at H
  have Hm := (low_moments B hc (lowSet B) 4 (fun x hx => (Finset.mem_filter.mp hx).2)).1
  norm_num [h12] at Hm
  rw [Hm] at H
  norm_num [Finset.sum_const,nsmul_eq_mul] at H

theorem outside_deficit_upper (B : Fin 14 → Finset X) (w : X → ℚ)
    (hcap : ∀ x ∈ lowSet B, w x ≤ 5) (S : Finset (Fin 14))
    (hm : ∀ x ∈ lowSet B, ∃ j ∈ S, x ∈ B j) :
    (∑ j ∈ univ \ S, ∑ x ∈ lowSet B ∩ B j, (5-w x)) ≤
      3 * ∑ x ∈ lowSet B, (5-w x) := by
  have he : ∀ j ∈ (univ \ S), (∑ x ∈ lowSet B ∩ B j, (5-w x)) =
      ∑ x ∈ lowSet B, if x ∈ B j then (5-w x) else 0 := by
    intro j _
    rw [Finset.sum_ite_mem]
  rw [Finset.sum_congr rfl he,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨j,hj,hxj⟩ := hm x hx
  let T := univ.filter (fun k => x ∈ B k)
  have hT : T.card = 4 := (Finset.mem_filter.mp hx).2
  have hjT : j ∈ T := by simp [T,hxj]
  have hsub : ((univ \ S) ∩ T) ⊆ T.erase j := by
    intro k hk
    have H := Finset.mem_inter.mp hk
    have Hn := (Finset.mem_sdiff.mp H.1).2
    exact Finset.mem_erase.mpr ⟨fun h => Hn (h ▸ hj),H.2⟩
  have ha : ((univ \ S) ∩ T).card ≤ 3 := by
    have H := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hjT,hT] at H
    exact H
  have hw : 0 ≤ 5-w x := sub_nonneg.mpr (hcap x hx)
  have hform : (∑ k ∈ univ \ S, if x ∈ B k then (5-w x) else 0) =
      ((((univ \ S) ∩ T).card : ℚ))*(5-w x) := by
    have H : ((univ \ S) ∩ T) = (univ \ S).filter (fun k => x ∈ B k) := by
      ext k; simp [T]
    calc
      _ = ∑ _k ∈ (univ \ S).filter (fun k => x ∈ B k), (5-w x) := (Finset.sum_filter (p := fun k => x ∈ B k) (f := fun _ => (5-w x))).symm
      _ = _ := by rw [← H,Finset.sum_const,nsmul_eq_mul]
  rw [hform]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hw

theorem from_one_five (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69)
    (l : ℚ) (hload : ∀ j, loads B w j ≤ l) (hl : l < 21)
    (h12 : (lowSet B).card = 12) (a b : X) (hab : a ≠ b)
    (hpair : highSet B = {a,b}) (ht : ∀ j, loads B w j = l)
    (h20 : 20 < l) (h9 : 9 < w a + w b) (hH : w a + w b < 18)
    (ha5 : degree B a = 5)
    (hex : w a + ((degree B b : ℚ)-4)*w b < 18) : False := by
  by_cases hb5 : degree B b = 5
  · exact two_five_closed B hc w hw h69 l hload hl h12 a b hab hpair ht h20 hH ha5 hb5
  have hd6 : 6 ≤ degree B b := by
    have H := deg_ge4 B hc w hw h69 hload hl b
    have hb : b ∈ highSet B := by rw [hpair]; simp
    have Hn := (Finset.mem_filter.mp hb).2
    omega
  have hacap := high_cap_five B hc w hw h69 hload hl a ha5
  have hpart := sum_partition B w
  rw [hpair,Finset.sum_insert (by simpa using hab),Finset.sum_singleton,h69] at hpart
  have hc' : ∀ x ∈ lowSet B, w x ≤ 5 :=
    fun x hx => (low_cap B hc w hw h69 hload hl x (Finset.mem_filter.mp hx).2).le
  let D := w a + w b - 9
  have hb3 : 3 < w b := by
    by_contra hb3
    push Not at hb3
    have hpa : ∀ j, a ∈ B j → pic (lowSet B) B j ≤ 2 := by
      intro j hj
      have HP := low_and_deficit B w hc' j
      rw [h12] at HP
      norm_num at HP
      have E := load_partition B w j
      rw [hpair,sum_pair_part B w a b hab] at E
      simp only [hj,ite_true] at E
      have hn : 0 ≤ (if b ∈ B j then w b else 0) := by split <;> first | exact hw b | norm_num
      by_contra hf
      push Not at hf
      have hpc : (3:ℚ) ≤ pic (lowSet B) B j := by
        unfold pic at hf ⊢
        have F : 2 < (lowSet B ∩ B j).card := by exact_mod_cast hf
        exact_mod_cast (show 3 ≤ (lowSet B ∩ B j).card by omega)
      linarith [hload j]
    have hn : a ∉ lowSet B := by
      have hm : a ∈ highSet B := by rw [hpair]; simp
      simp [lowSet,(Finset.mem_filter.mp hm).2]
    have H := high_meets_lows B hc (lowSet B) a hn
    rw [h12] at H
    have U := Finset.sum_le_sum (s := univ.filter (fun j => a ∈ B j))
      (fun j hj => hpa j (Finset.mem_filter.mp hj).2)
    rw [Finset.sum_const,nsmul_eq_mul] at U
    change _ ≤ (degree B a:ℚ)*2 at U
    rw [ha5] at U
    norm_num at U H
    linarith
  have hcases := L14Arithmetic.twoHighLargerSizes (degree B b) (w a) (w b) hd6 hb3 h9 hex
  let S := univ.filter (fun j => a ∈ B j ∨ b ∈ B j)
  let A := univ.filter (fun j => a ∈ B j)
  let BB := univ.filter (fun j => b ∈ B j)
  have he : S = A ∪ BB := by ext j; simp [S,A,BB]
  have hS : S.card ≤ 4 + degree B b := by
    obtain ⟨j,haj,hbj⟩ := hc a b
    have hj : j ∈ A ∩ BB := by simp [A,BB,haj,hbj]
    have hn : 1 ≤ (A ∩ BB).card := Finset.card_pos.mpr ⟨j,hj⟩
    have H := Finset.card_union_add_card_inter A BB
    have haA : A.card = 5 := ha5
    have hbB : BB.card = degree B b := rfl
    rw [← he,haA,hbB] at H
    omega
  have hOut : 10 - degree B b ≤ ((univ : Finset (Fin 14)) \ S).card := by
    have H := Finset.card_sdiff_of_subset (Finset.subset_univ S)
    have hCard : (univ : Finset (Fin 14)).card = 14 := by decide
    rw [hCard] at H
    omega
  have hOutne : ((univ : Finset (Fin 14)) \ S).Nonempty := by
    apply Finset.card_pos.mp
    omega
  have hmeet : ∀ x ∈ lowSet B, ∃ j ∈ S, x ∈ B j := by
    intro x _
    obtain ⟨j,hxj,haj⟩ := hc x a
    exact ⟨j,by simp [S,haj],hxj⟩
  have hloc : ∀ j ∈ (univ \ S), 4 < ∑ x ∈ lowSet B ∩ B j, (5-w x) := by
    intro j hj
    have hnot := (Finset.mem_sdiff.mp hj).2
    have hna : a ∉ B j := by intro H; exact hnot (by simp [S,H])
    have hnb : b ∉ B j := by intro H; exact hnot (by simp [S,H])
    have HE := load_partition B w j
    rw [hpair,sum_pair_part B w a b hab,ht j] at HE
    simp [hna,hnb] at HE
    have HC := upper_low_column B w hc' j
    have hpc : (5:ℚ) ≤ pic (lowSet B) B j := by
      by_contra H
      push Not at H
      unfold pic at H
      have HP : (lowSet B ∩ B j).card < 5 := by exact_mod_cast H
      have HQ : pic (lowSet B) B j ≤ 4 := by
        unfold pic
        exact_mod_cast (show (lowSet B ∩ B j).card ≤ 4 by omega)
      linarith
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    unfold pic at hpc
    nlinarith
  have hD : ∑ x ∈ lowSet B, (5-w x) = D := by
    simp [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,h12,D]
    linarith
  have H := outside_deficit_upper B w hc' S hmeet
  rw [hD] at H
  obtain ⟨j,hj⟩ := hOutne
  have Hlow := Finset.sum_lt_sum (s := (univ \ S)) (f := fun _ => (4:ℚ))
    (fun k hk => (hloc k hk).le) ⟨j,hj,hloc j hj⟩
  rw [Finset.sum_const,nsmul_eq_mul] at Hlow
  have hyp : 4*(10-(degree B b:ℚ)) < 3*D := by
    rcases hcases with h6 | h7
    · have hC : (4:ℚ) ≤ (((univ : Finset (Fin 14)) \ S).card : ℚ) := by
        exact_mod_cast (show 4 ≤ ((univ : Finset (Fin 14)) \ S).card by omega)
      rw [h6]; norm_num
      linarith
    · have hC : (3:ℚ) ≤ (((univ : Finset (Fin 14)) \ S).card : ℚ) := by
        exact_mod_cast (show 3 ≤ ((univ : Finset (Fin 14)) \ S).card by omega)
      rw [h7]; norm_num
      linarith
  exact L14Arithmetic.twoHighOutside (degree B b) (w a) (w b) D hcases rfl hacap hex hyp

theorem exclude_twelve_two (B : Fin 14 → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69)
    (l : ℚ) (hload : ∀ j, loads B w j ≤ l) (hl : l < 21)
    (h12 : (lowSet B).card = 12) (a b : X) (hab : a ≠ b)
    (hpair : highSet B = {a,b}) (ht : ∀ j, loads B w j = l) : False := by
  have hp := sum_partition B w
  rw [hpair,Finset.sum_insert (by simpa using hab),Finset.sum_singleton,h69] at hp
  have hL : ∑ x ∈ lowSet B, w x < 60 := by
    have H := Finset.sum_lt_sum_of_nonempty
      (Finset.card_pos.mp (show 0 < (lowSet B).card by rw [h12]; decide))
      (g := fun _ => (5:ℚ))
      (fun x hx => low_cap B hc w hw h69 hload hl x (Finset.mem_filter.mp hx).2)
    norm_num [Finset.sum_const,nsmul_eq_mul,h12] at H
    exact H
  have h9 : 9 < w a + w b := by linarith
  have hsa : 5 ≤ degree B a := by
    have H := deg_ge4 B hc w hw h69 hload hl a
    have ha : a ∈ highSet B := by rw [hpair]; simp
    have N := (Finset.mem_filter.mp ha).2
    omega
  have hsb : 5 ≤ degree B b := by
    have H := deg_ge4 B hc w hw h69 hload hl b
    have hb : b ∈ highSet B := by rw [hpair]; simp
    have N := (Finset.mem_filter.mp hb).2
    omega
  have eqE : (∑ x, ((degree B x:ℚ)-4)*w x) =
    ((degree B a:ℚ)-4)*w a + ((degree B b:ℚ)-4)*w b := by
    rw [surplus_high_eq,hpair,Finset.sum_insert (by simpa using hab),Finset.sum_singleton]
  have E := surplus_lt B hc w hw h69 hload hl
  rw [eqE] at E
  have D := double_count B w
  simp_rw [ht] at D
  rw [Finset.sum_const,nsmul_eq_mul] at D
  norm_num at D
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h69,D] at eqE
  have ha5r : (5:ℚ) ≤ (degree B a:ℚ) := by exact_mod_cast hsa
  have hb5r : (5:ℚ) ≤ (degree B b:ℚ) := by exact_mod_cast hsb
  have haN := mul_nonneg (show 0 ≤ (degree B a:ℚ)-5 by linarith) (hw a)
  have hbN := mul_nonneg (show 0 ≤ (degree B b:ℚ)-5 by linarith) (hw b)
  have h20 : 20 < l := by nlinarith
  have h18 : w a + w b < 18 := by nlinarith
  rcases L14Arithmetic.twoHighMinFive (degree B a) (degree B b) (w a) (w b)
      (hw a) (hw b) hsa hsb h9 E with ha | hb
  · have HE := E
    rw [ha] at HE
    norm_num at HE
    exact from_one_five B hc w hw h69 l hload hl h12 a b hab hpair ht h20 h9 h18 ha HE
  · have HE := E
    rw [hb] at HE
    norm_num at HE
    have he : highSet B = {b,a} := by rw [hpair,Finset.pair_comm]
    exact from_one_five B hc w hw h69 l hload hl h12 b a hab.symm he ht h20
      (by linarith) (by linarith) hb (by linarith)

#print axioms exclude_twelve_two
#print axioms from_one_five
#print axioms outside_deficit_upper
#print axioms two_five_closed
end L14TwoHigh
