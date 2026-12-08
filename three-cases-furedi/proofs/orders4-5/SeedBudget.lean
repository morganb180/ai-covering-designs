import LinearSeed

open Finset BigOperators
namespace SeedBudget
open RepeatIncidence LinearSeed
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem load_sum (B : J → Finset X) (w : X → ℚ) :
    (∑ j, load B w j) = ∑ x, ((row B x).card : ℚ)*w x := by
  unfold load row
  have hs : ∀ j, ∑ x ∈ B j, w x = ∑ x, if x ∈ B j then w x else 0 := by
    intro j
    rw [sum_ite_mem,univ_inter]
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem low_mass (B : J → Finset X) (P : Finset X) (q : ℕ)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y)
    (hsmall : ∀ x ∈ P, (row B x).card = q+1)
    (hlarge : ∀ x ∉ P, q+2 ≤ (row B x).card)
    (hload : ∀ j, load B w j ≤ cap q)
    (hlabel : Fintype.card J ≤ q^2+q+2)
    (ht : target q ≤ ∑ y, w y) :
    (((q:ℚ)^2+2)*lowUnit q-(2*q-2)) ≤ ∑ i ∈ P, w i := by
  have hlabelR : (Fintype.card J:ℚ) ≤ (q:ℚ)^2+q+2 := by exact_mod_cast hlabel
  have hq0 : (0:ℚ) ≤ q := by positivity
  have hcap0 : 0 ≤ cap q := by dsimp [cap]; positivity
  have hU := sum_le_sum (s:=(univ:Finset J)) (fun j _ => hload j)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hU
  have hU' := hU.trans (mul_le_mul_of_nonneg_right hlabelR hcap0)
  rw [load_sum] at hU'
  have hd : ∀ x, ((q:ℚ)+2)*w x-(if x∈P then w x else 0) ≤ ((row B x).card:ℚ)*w x := by
    intro x
    by_cases h : x ∈ P
    · simp only [h,ite_true,hsmall x h,Nat.cast_add,Nat.cast_one]
      ring_nf
      exact le_rfl
    · simp only [h,ite_false,sub_zero]
      apply mul_le_mul_of_nonneg_right _ (hw x)
      exact_mod_cast hlarge x h
  have hl := sum_le_sum (s:=(univ:Finset X)) (fun x _ => hd x)
  rw [sum_sub_distrib, ← mul_sum,sum_ite_mem,univ_inter] at hl
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ (q:ℚ)+2 by linarith)
  have hr : ((q:ℚ)+2)*target q-((q:ℚ)^2+q+2)*cap q =
      (((q:ℚ)^2+2)*lowUnit q-(2*q-2)) := by
    simp only [target,cap,lowUnit]
    ring
  linarith only [hr, ht', hl, hU']

theorem deficit_budget (B : J → Finset X) (P : Finset X) (q : ℕ)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y)
    (hsmall : ∀ x ∈ P, (row B x).card = q+1)
    (hlarge : ∀ x ∉ P, q+2 ≤ (row B x).card)
    (hload : ∀ j, load B w j ≤ cap q)
    (hlabel : Fintype.card J ≤ q^2+q+2)
    (ht : target q ≤ ∑ y, w y) :
    (∑ i ∈ P, (lowUnit q-w i)) ≤ 2*q-2+((P.card:ℚ)-((q:ℚ)^2+2))*lowUnit q := by
  have h := low_mass B P q w hw hsmall hlarge hload hlabel ht
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [h]

end SeedBudget

#print axioms SeedBudget.low_mass
#print axioms SeedBudget.deficit_budget
