import LinearSeed

open Finset BigOperators
namespace Exterior
open RepeatIncidence LinearSeed
variable {X J : Type*} [Fintype J] [DecidableEq J] [DecidableEq X]

/-- Count deficit on any set of labels once per incident low. Each low meets an
omitted label, so at most q of its q+1 incidences can be counted. -/
theorem aggregate_deficit (B : J → Finset X) (P : Finset X) (q : ℕ)
    (F : Finset J) (w : X → ℚ)
    (hcap : ∀ i ∈ P, w i ≤ lowUnit q)
    (hsize : ∀ i ∈ P, (row B i).card=q+1)
    (home : ∀ i ∈ P, ∃ j, j ∉ F ∧ i ∈ B j) :
    (∑ j ∈ F, ∑ i ∈ (P ∩ B j), (lowUnit q-w i)) ≤
      (q:ℚ)*(∑ i ∈ P, (lowUnit q-w i)) := by
  have h1 j : ∑ i ∈ P ∩ B j, (lowUnit q-w i) =
      ∑ i ∈ P, if i ∈ B j then lowUnit q-w i else 0 := by
    rw [←sum_filter, filter_mem_eq_inter]
  simp_rw [h1]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hs : F.filter (fun j => i∈B j) ⊂ row B i := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro j hj
      simp [row,(mem_filter.mp hj).2]
    · intro h
      obtain ⟨j,hj,hji⟩ := home i hi
      have hh : j ∈ row B i := by simp [row,hji]
      rw [←h] at hh
      exact hj (mem_filter.mp hh).1
  have hd : (F.filter (fun j => i∈B j)).card ≤ q := by
    have hu := card_lt_card hs
    rw [hsize i hi] at hu
    omega
  have hh : ((F.filter (fun j => i∈B j)).card:ℚ) ≤ q := by exact_mod_cast hd
  exact mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hcap i hi))

theorem tight_low_only_budget (B : J → Finset X) (P : Finset X) (q r : ℕ)
    (F : Finset J) (w : X → ℚ) (z : X) (hz : z ∉ P)
    (hcap : ∀ i ∈ P, w i ≤ lowUnit q)
    (hsize : ∀ i ∈ P, (row B i).card=q+1)
    (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (honly : ∀ j ∈ F, B j ⊆ P)
    (hcounts : ∀ j ∈ F, r ≤ (B j).card)
    (hl : ∀ j ∈ F, load B w j ≤ cap q)
    (hU : 0 ≤ lowUnit q) :
    (F.card:ℚ)*((r:ℚ)*lowUnit q-cap q) ≤
       (q:ℚ)*(∑ i ∈ P, (lowUnit q-w i)) := by
  have home i (hi : i ∈ P) : ∃ j, j ∉ F ∧ i ∈ B j := by
    obtain ⟨j,hji,hjz⟩ := hc i z
    exact ⟨j,fun hj => hz (honly j hj hjz),hji⟩
  have hh := aggregate_deficit B P q F w hcap hsize home
  have hlower : ∀ j ∈ F, (r:ℚ)*lowUnit q-cap q ≤
      ∑ i ∈ (P ∩ B j), (lowUnit q-w i) := by
    intro j hj
    rw [inter_eq_right.mpr (honly j hj),sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hr : (r:ℚ) ≤ (B j).card := by exact_mod_cast hcounts j hj
    have hr' := mul_le_mul_of_nonneg_right hr hU
    have hc' := hl j hj
    unfold load at hc'
    linarith only [hr',hc']
  have H := sum_le_sum (s:=F) hlower
  rw [sum_const,nsmul_eq_mul] at H
  exact H.trans hh

end Exterior
#print axioms Exterior.aggregate_deficit
#print axioms Exterior.tight_low_only_budget
