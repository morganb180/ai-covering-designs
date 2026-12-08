import Incidences

open Finset BigOperators
namespace L14RankFree13
open L14Incidences

variable {X : Type} [Fintype X] [DecidableEq X]

variable (B : Fin 14 → Finset X) (w : X → ℚ) (l : ℚ)

/-- The tight thirteen-low, one-high branch is impossible without a rank-four
classification. Count low incidences outside the high's blocks to show the
high has degree at least seven. This leaves too little aggregate low deficit
for even one low-only block. -/
theorem exclude_13_1_rank_free
    (hc : covers B) (hw : ∀ x, 0 ≤ w x) (h69 : ∑ x, w x = 69)
    (ht : ∀ j, loads B w j = l) (hl : l < 21)
    (h13 : (lowSet B).card = 13) (h1 : (highSet B).card = 1) : False := by
  classical
  have hload : ∀ j, loads B w j ≤ l := fun j => (ht j).le
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
  have haH : a ∈ highSet B := by rw [ha]; simp
  have hge := deg_ge4 B hc w hw h69 hload hl
  have hdeg5 : 5 ≤ degree B a := by
    have H := hge a
    have H2 := (Finset.mem_filter.mp haH).2
    omega
  have hlow (x : X) (hx : x ∈ lowSet B) : w x < 5 :=
    low_cap B hc w hw h69 hload hl x (Finset.mem_filter.mp hx).2
  have hlowle : (∑ x ∈ lowSet B, w x) < 65 := by
    have hn : (lowSet B).Nonempty := Finset.card_pos.mp (by omega)
    have H := Finset.sum_lt_sum_of_nonempty hn (fun x hx => hlow x hx)
    rw [Finset.sum_const,nsmul_eq_mul,h13] at H
    norm_num at H
    exact H
  have hm := sum_partition B w
  rw [h69,ha,Finset.sum_singleton] at hm
  have ha4 : 4 < w a := by linarith
  have hs := sum_partition B (fun x => ((degree B x : ℚ)-4)*w x)
  have hz : (∑ x ∈ lowSet B, ((degree B x : ℚ)-4)*w x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]
  rw [ha,Finset.sum_singleton,hz,zero_add] at hs
  have hex := surplus_lt B hc w hw h69 hload hl
  rw [← hs] at hex
  have hsumEx : 14 * l = 276 + ((degree B a : ℚ)-4)*w a := by
    have H := double_count B w
    simp_rw [ht] at H
    rw [Finset.sum_const,nsmul_eq_mul] at H
    norm_num at H
    have HH : (∑ x, ((degree B x : ℚ)-4)*w x) = 14*l - 276 := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, H, ← Finset.mul_sum, h69]
      ring
    rw [HH] at hs
    linarith
  have hl20 : 20 < l := by
    have hdq : (5:ℚ) ≤ (degree B a : ℚ) := by exact_mod_cast hdeg5
    nlinarith [mul_nonneg (show 0 ≤ (degree B a : ℚ)-5 by linarith) (hw a)]
  have hsub (j : Fin 14) (hn : a ∉ B j) : B j ⊆ lowSet B := by
    intro x hx
    by_contra hno
    have hh : x ∈ highSet B := by simpa [lowSet,highSet] using hno
    rw [ha,Finset.mem_singleton] at hh
    exact hn (hh ▸ hx)
  have hp5 (j : Fin 14) (hn : a ∉ B j) : (5:ℚ) ≤ pic (lowSet B) B j := by
    have hsub := hsub j hn
    have H := Finset.sum_le_sum (s := B j) (fun x hx => (hlow x (hsub hx)).le)
    rw [Finset.sum_const, nsmul_eq_mul] at H
    change loads B w j ≤ _ at H
    rw [ht j] at H
    have Hc : (5:ℚ) ≤ ((B j).card : ℚ) := by
      by_contra! h
      have hh : (B j).card < 5 := by exact_mod_cast h
      have H4 : ((B j).card : ℚ) ≤ 4 := by exact_mod_cast (show (B j).card ≤ 4 by omega)
      linarith
    simpa [pic,Finset.inter_eq_right.mpr hsub] using Hc
  have hne : a ∉ lowSet B := by
    intro HH
    have HD := (Finset.mem_filter.mp HH).2
    omega
  have Hinside := high_meets_lows B hc (lowSet B) a hne
  rw [h13] at Hinside
  norm_num at Hinside
  have Houtside := Finset.sum_le_sum (s := univ.filter (fun j => a ∉ B j))
    (fun j hj => hp5 j (Finset.mem_filter.mp hj).2)
  rw [Finset.sum_const,nsmul_eq_mul] at Houtside
  have Hcard := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 14))) (fun j => a ∈ B j)
  change degree B a + (univ.filter (fun j => a ∉ B j)).card = _ at Hcard
  rw [Finset.card_univ,Fintype.card_fin] at Hcard
  have HcardQ : (degree B a:ℚ) + ((univ.filter (fun j => a ∉ B j)).card:ℚ) = 14 :=
    by exact_mod_cast Hcard
  have Hsum := Finset.sum_filter_add_sum_filter_not
    (s := (univ : Finset (Fin 14))) (fun j => a ∈ B j) (pic (lowSet B) B)
  have Hmoment := (low_moments B hc (lowSet B) 4 (fun x hx => (Finset.mem_filter.mp hx).2)).1
  norm_num [h13] at Hmoment
  rw [Hmoment] at Hsum
  have hdegq : (31:ℚ)/5 ≤ (degree B a : ℚ) := by linarith
  have hdeg7 : 7 ≤ degree B a := by
    by_contra hn
    have hh : (degree B a : ℚ) ≤ 6 := by exact_mod_cast (show degree B a ≤ 6 by omega)
    linarith
  have ha6 : w a < 6 := by
    have hh : (7:ℚ) ≤ (degree B a : ℚ) := by exact_mod_cast hdeg7
    nlinarith [mul_nonneg (show 0 ≤ (degree B a : ℚ)-7 by linarith) (hw a)]
  obtain ⟨j,hj⟩ : ∃ j, a ∉ B j := by
    by_contra! hh
    have H14 : degree B a = 14 := by simp [degree,hh]
    norm_num [H14] at hex
    linarith
  have H := low_and_deficit B w (fun x hx => (hlow x hx).le) j
  rw [Finset.inter_eq_right.mpr (hsub j hj), h13] at H
  change _ ≤ loads B w j at H
  rw [ht j] at H
  norm_num at H
  linarith [hp5 j hj]

#print axioms exclude_13_1_rank_free

end L14RankFree13
