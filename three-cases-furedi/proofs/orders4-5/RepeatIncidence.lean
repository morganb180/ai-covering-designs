import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset BigOperators
namespace RepeatIncidence
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def row (B : J → Finset X) (x : X) : Finset J := univ.filter (fun j => x ∈ B j)
def load (B : J → Finset X) (w : X → ℚ) (j : J) : ℚ := ∑ y ∈ B j, w y
def repeatNeighbors (B : J → Finset X) (P : Finset X) (x : X) : Finset X :=
  P.filter (fun y => y ≠ x ∧ 2 ≤ (row B x ∩ row B y).card)

theorem weighted_row (B : J → Finset X) (P : Finset X)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y)
    (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (x : X) (mx : ℚ) (hm : ∀ j, load B w j ≤ mx) :
    (∑ y, w y) + ((row B x).card-1 : ℚ) * w x +
      (∑ y ∈ repeatNeighbors B P x, w y) ≤ ((row B x).card : ℚ)*mx := by
  let S := row B x
  let A := repeatNeighbors B P x
  have hcount : ∑ j ∈ S, load B w j =
      ∑ y, w y * ((S.filter (fun j => y ∈ B j)).card : ℚ) := by
    unfold load
    have hh j : ∑ y ∈ B j, w y = ∑ y, if y ∈ B j then w y else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hh]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hterm : ∀ y, w y + (if y = x then ((S.card : ℚ)-1)*w x else 0) +
      (if y ∈ A then w y else 0) ≤
        w y * ((S.filter (fun j => y ∈ B j)).card : ℚ) := by
    intro y
    by_cases h : y = x
    · subst y
      have hn : x ∉ A := by simp [A, repeatNeighbors]
      have hF : S.filter (fun j => x ∈ B j) = S := by ext j; simp [S,row]
      simp only [hn, ite_false, hF, ite_true, add_zero]
      ring_nf
      exact le_rfl
    · obtain ⟨j,hx,hy⟩ := hc x y
      have hpos : (1:ℚ) ≤ ((S.filter (fun j => y ∈ B j)).card : ℚ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨j, by simp [S,row,hx,hy]⟩)
      simp only [h, ite_false, add_zero]
      by_cases ha : y ∈ A
      · have hb : (2:ℕ) ≤ (row B x ∩ row B y).card :=
          (Finset.mem_filter.mp ha).2.2
        have hF : S.filter (fun j => y ∈ B j) = row B x ∩ row B y := by
          ext i; simp [S,row]
        have h2 : (2:ℚ) ≤ ((S.filter (fun j => y ∈ B j)).card : ℚ) := by
          rw [hF]
          exact_mod_cast hb
        simp only [ha, ite_true]
        nlinarith [mul_le_mul_of_nonneg_left h2 (hw y)]
      · simp only [ha, ite_false, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left hpos (hw y)]
  have H := Finset.sum_le_sum (s := (univ : Finset X)) (fun y _ => hterm y)
  rw [← hcount, Finset.sum_add_distrib, Finset.sum_add_distrib] at H
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_mem, Finset.univ_inter] at H
  exact H.trans (by
    simpa [S, Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) (fun j _ => hm j)))

theorem local_deficit (B : J → Finset X) (P : Finset X) (q : ℕ)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y)
    (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (x : X) (hsize : (row B x).card = q+1)
    (hload : ∀ j, load B w j ≤ (q:ℚ)*(2*q+1))
    (hmass : (q:ℚ)^2*(2*q+1)+2*q ≤ ∑ y, w y) :
    ∑ y ∈ repeatNeighbors B P x, w y ≤ (q:ℚ)*(2*q-1-w x) := by
  have H := weighted_row B P w hw hc x _ hload
  simp only [hsize, Nat.cast_add, Nat.cast_one] at H
  nlinarith

end RepeatIncidence

#print axioms RepeatIncidence.weighted_row
#print axioms RepeatIncidence.local_deficit
