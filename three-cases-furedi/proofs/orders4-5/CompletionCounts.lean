import SeedBudget
import Mathlib.Tactic.Ring

open Finset BigOperators
namespace CompletionCounts
variable {P : Type*} [DecidableEq P]

def deg (F : Finset (Finset P)) (x : P) := (F.filter (x ∈ ·)).card

theorem sum_degree (V : Finset P) (F : Finset (Finset P))
    (hV : ∀ l ∈ F, l ⊆ V) (r : ℕ)
    (hs : ∀ l ∈ F, l.card = r) :
    (∑ x ∈ V, (deg F x : ℤ)) = (F.card : ℤ) * r := by
  have H : ∀ x, (deg F x : ℤ) = ∑ l ∈ F, if x ∈ l then (1:ℤ) else 0 := by
    intro x
    rw [← sum_filter]
    simp [deg]
  simp_rw [H]
  rw [sum_comm]
  calc
    _ = ∑ l ∈ F, (r : ℤ) := by
      apply sum_congr rfl
      intro l hl
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hV l hl)]
      simp [hs l hl]
    _ = _ := by simp [nsmul_eq_mul]

theorem sum_square (V : Finset P) (F : Finset (Finset P))
    (hV : ∀ l ∈ F, l ⊆ V) (q : ℕ)
    (hs : ∀ l ∈ F, l.card = q+1)
    (hi : ∀ l ∈ F, ∀ k ∈ F, l ≠ k → (l ∩ k).card = 1) :
    (∑ x ∈ V, (deg F x : ℤ)^2) = (F.card : ℤ) * (F.card + q) := by
  classical
  have H : ∀ x, (deg F x : ℤ) = ∑ l ∈ F, if x ∈ l then (1:ℤ) else 0 := by
    intro x
    rw [← sum_filter]
    simp [deg]
  have Hsq : ∀ x, (deg F x : ℤ)^2 =
      ∑ l ∈ F, ∑ k ∈ F, if x ∈ l ∩ k then (1:ℤ) else 0 := by
    intro x
    rw [H,pow_two,sum_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases hl : x ∈ l <;> by_cases hk : x ∈ k <;> simp [hl,hk]
  simp_rw [Hsq]
  rw [sum_comm]
  calc
    _ = ∑ l ∈ F, ∑ k ∈ F, ((l ∩ k).card : ℤ) := by
      apply sum_congr rfl
      intro l hl
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (inter_subset_left.trans (hV l hl))]
      simp
    _ = ∑ _l ∈ F, ((F.card : ℤ) + q) := by
      apply sum_congr rfl
      intro l hl
      calc
          _ = ∑ k ∈ F, (1 + if l = k then (q : ℤ) else 0) := by
            apply sum_congr rfl
            intro k hk
            by_cases h : l = k
            · subst k
              simp [hs l hl, add_comm]
            · simp [h, hi l hl k hk h]
          _ = (F.card : ℤ) + q := by
            rw [sum_add_distrib]
            simp [hl, eq_comm, nsmul_eq_mul]
    _ = _ := by simp

def miss (q : ℕ) (F : Finset (Finset P)) (x : P) : ℤ := (q : ℤ)+1-deg F x

theorem moments (V : Finset P) (F : Finset (Finset P))
    (q : ℕ) (hv : V.card = q*q+q+1)
    (hV : ∀ l ∈ F, l ⊆ V)
    (hs : ∀ l ∈ F, l.card = q+1)
    (hi : ∀ l ∈ F, ∀ k ∈ F, l ≠ k → (l ∩ k).card = 1) :
    let h : ℤ := (V.card : ℤ) - F.card
    (∑ x ∈ V, miss q F x) = ((q : ℤ)+1)*h ∧
    (∑ x ∈ V, miss q F x*(miss q F x-2)) = h*(h-q-2) := by
  dsimp
  have A := sum_degree V F hV (q+1) hs
  push_cast at A
  have B := sum_square V F hV q hs hi
  constructor
  · simp only [miss, sum_sub_distrib, sum_const, nsmul_eq_mul, A]
    ring
  · have H : ∀ x, miss q F x*(miss q F x-2) =
      ((q:ℤ)+1)*((q:ℤ)-1) - 2*(q:ℤ)*(deg F x:ℤ) + (deg F x:ℤ)^2 := by
      intro x
      unfold miss
      ring
    simp_rw [H, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, A, B]
    rw [hv]
    push_cast
    ring

theorem line_degree (F : Finset (Finset P)) (q : ℕ)
    (hs : ∀ l ∈ F, l.card = q+1)
    (hi : ∀ l ∈ F, ∀ k ∈ F, l ≠ k → (l ∩ k).card = 1)
    (l : Finset P) (hl : l ∈ F) :
    (∑ x ∈ l, (deg F x : ℤ)) = F.card + (q:ℤ) := by
  have H : ∀ x, (deg F x : ℤ) = ∑ k ∈ F, if x ∈ k then (1:ℤ) else 0 := by
    intro x
    rw [← sum_filter]
    simp [deg]
  simp_rw [H]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ F, (1 + if k = l then (q:ℤ) else 0) := by
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, filter_mem_eq_inter]
      by_cases h : l=k
      · subst k
        simp [hs l hl,add_comm]
      · simp [hi l hl k hk h,Ne.symm h]
    _ = _ := by
      rw [sum_add_distrib]
      simp [hl,nsmul_eq_mul]

theorem line_miss (V : Finset P) (F : Finset (Finset P))
    (q : ℕ) (hv : V.card = q*q+q+1)
    (hs : ∀ l ∈ F, l.card = q+1)
    (hi : ∀ l ∈ F, ∀ k ∈ F, l ≠ k → (l ∩ k).card = 1)
    (l : Finset P) (hl : l ∈ F) :
    (∑ x ∈ l, miss q F x) = (V.card : ℤ) - F.card := by
  have X := line_degree F q hs hi l hl
  simp [miss,sum_sub_distrib,X,hs l hl,hv]
  ring

end CompletionCounts
#print axioms CompletionCounts.moments
#print axioms CompletionCounts.line_miss
