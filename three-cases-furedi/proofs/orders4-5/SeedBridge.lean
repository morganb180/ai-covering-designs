import SeedBudget
import SeedArithmetic

open Finset BigOperators
namespace SeedBridge
open RepeatIncidence LinearSeed

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def linear (B : J → Finset X) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (row B x ∩ row B y).card=1

theorem no_seed_deficit (B : J → Finset X) (P : Finset X) (q n : ℕ) (hq : 3 ≤ q)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y) (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (hsize : ∀ x ∈ P, (row B x).card = q+1)
    (hload : ∀ j, load B w j ≤ cap q)
    (hmass : target q ≤ ∑ y, w y)
    (hno : ¬ ∃ L ⊆ P, n ≤ L.card ∧ linear B L) :
    2*lowUnit q*((P.card:ℚ)-n+1) ≤ ((q:ℚ)+1)*(∑ i ∈ P, (lowUnit q-w i)) := by
  obtain ⟨C,hCP,hlinear,hbudget⟩ := linear_seed B P q hq w hw hc hsize hload hmass
  have hn : (P \ C).card < n := by
    by_contra! hh
    exact hno ⟨P \ C,sdiff_subset,hh,hlinear⟩
  have hcard := card_sdiff_add_card_eq_card hCP
  have hcN : P.card+1 ≤ n+C.card := by omega
  have hcR : (P.card:ℚ)+1 ≤ (n:ℚ)+C.card := by exact_mod_cast hcN
  have hqR : (3:ℚ) ≤ q := by exact_mod_cast hq
  have hU : 0 ≤ 2*lowUnit q := by dsimp [lowUnit]; linarith
  have hc' : (P.card:ℚ)-n+1 ≤ C.card := by linarith
  exact (mul_le_mul_of_nonneg_left hc' hU).trans hbudget

/-- Quantitative seed certificate directly from the global incidence budget.
This holds regardless of the maximum high-edge size. -/
theorem seed_of_budget (B : J → Finset X) (P : Finset X) (q n : ℕ) (hq : 3 ≤ q)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y) (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (hsize : ∀ x ∈ P, (row B x).card = q+1)
    (hlarge : ∀ x ∉ P, q+2 ≤ (row B x).card)
    (hload : ∀ j, load B w j ≤ cap q)
    (hlabel : Fintype.card J ≤ q^2+q+2)
    (hmass : target q ≤ ∑ y, w y)
    (hbudget : ((q:ℚ)+1)*(2*q-2+((P.card:ℚ)-((q:ℚ)^2+2))*lowUnit q) <
      2*lowUnit q*((P.card:ℚ)-n+1)) :
    ∃ L ⊆ P, n ≤ L.card ∧ linear B L := by
  by_contra hno
  have h := no_seed_deficit B P q n hq w hw hc hsize hload hmass hno
  have hd := SeedBudget.deficit_budget B P q w hw hsize hlarge hload hlabel hmass
  have hq0 : (0:ℚ) ≤ (q:ℚ)+1 := by positivity
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left hd hq0))) hbudget

end SeedBridge

#print axioms SeedBridge.no_seed_deficit
#print axioms SeedBridge.seed_of_budget
