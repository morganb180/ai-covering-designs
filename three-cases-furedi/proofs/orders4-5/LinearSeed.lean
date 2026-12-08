import RepeatCover
import RepeatIncidence

open Finset BigOperators
namespace LinearSeed
open RepeatIncidence
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def cap (q : ℕ) : ℚ := (q:ℚ)*(2*q+1)
def target (q : ℕ) : ℚ := (q:ℚ)*cap q+2*q
def lowUnit (q : ℕ) : ℚ := (2:ℚ)*q-1

def N (B : J → Finset X) (P : Finset X) (x : X) : Finset X :=
  if x ∈ P then repeatNeighbors B P x else ∅

theorem symm (B : J → Finset X) (P : Finset X) (u v : X) :
    RepeatCover.adj (N B P) u v ↔ RepeatCover.adj (N B P) v u := by
  by_cases hu : u ∈ P <;> by_cases hv : v ∈ P <;>
    simp [RepeatCover.adj, N, repeatNeighbors, hu, hv, ne_comm, inter_comm]

theorem loopless (B : J → Finset X) (P : Finset X) (u : X) :
    ¬ RepeatCover.adj (N B P) u u := by
  by_cases hu : u ∈ P <;> simp [RepeatCover.adj, N, repeatNeighbors, hu]

theorem local_bound (B : J → Finset X) (P : Finset X) (q : ℕ)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y)
    (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (hsize : ∀ x ∈ P, (row B x).card = q+1)
    (hload : ∀ j, load B w j ≤ cap q)
    (hmass : target q ≤ ∑ y, w y) (x : X) (hx : x ∈ P) :
    (∑ y ∈ repeatNeighbors B P x, w y) ≤ (q:ℚ)*(lowUnit q-w x) := by
  apply local_deficit B P q w hw hc x (hsize x hx) hload
  dsimp [target,cap] at hmass ⊢
  nlinarith

theorem low_cap (B : J → Finset X) (P : Finset X) (q : ℕ) (hq : 3 ≤ q)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y) (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (hsize : ∀ x ∈ P, (row B x).card = q+1)
    (hload : ∀ j, load B w j ≤ cap q)
    (hmass : target q ≤ ∑ y, w y) (x : X) (hx : x ∈ P) :
    w x ≤ lowUnit q := by
  have h := local_bound B P q w hw hc hsize hload hmass x hx
  have h0 : 0 ≤ ∑ y ∈ repeatNeighbors B P x, w y := sum_nonneg (fun y _ => hw y)
  have hqR : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  by_contra! hh
  have hn := mul_neg_of_pos_of_neg hqR (sub_neg.mpr hh)
  linarith

/-- Incidence assumptions alone produce a linear subfamily of lows after at most
the weighted deficit budget of deletions. There is no projective-plane input. -/
theorem linear_seed (B : J → Finset X) (P : Finset X) (q : ℕ) (hq : 3 ≤ q)
    (w : X → ℚ) (hw : ∀ y, 0 ≤ w y) (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (hsize : ∀ x ∈ P, (row B x).card = q+1)
    (hload : ∀ j, load B w j ≤ cap q)
    (hmass : target q ≤ ∑ y, w y) :
    ∃ C ⊆ P, (∀ x ∈ P \ C, ∀ y ∈ P \ C, x ≠ y →
      (row B x ∩ row B y).card = 1) ∧
      2*lowUnit q*(C.card:ℚ) ≤ ((q:ℚ)+1)*(∑ i ∈ P, (lowUnit q-w i)) := by
  classical
  have hqR : (3:ℚ) ≤ q := by exact_mod_cast hq
  have hU : 0 < lowUnit q := by dsimp [lowUnit]; linarith
  let x : X → ℚ := fun i => if i ∈ P then (lowUnit q - w i) / lowUnit q else 0
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    by_cases hi : i ∈ P
    · simp only [x, hi, ite_true]
      exact ⟨div_nonneg (sub_nonneg.mpr (low_cap B P q hq w hw hc hsize hload hmass i hi))
        hU.le, (div_le_iff₀ hU).2 (by linarith [hw i])⟩
    · simp [x,hi]
  have hloc : ∀ i ∈ P, (∑ j ∈ RepeatCover.neigh (N B P) P i, (1 - x j)) ≤ (q:ℚ)*x i := by
    intro i hi
    have hh : RepeatCover.neigh (N B P) P i = repeatNeighbors B P i := by
      simp only [RepeatCover.neigh,N,hi,ite_true]
      apply inter_eq_right.mpr
      intro j hj
      exact (mem_filter.mp hj).1
    have he : ∀ j ∈ repeatNeighbors B P i, 1-x j=w j/lowUnit q := by
      intro j hj
      simp only [x,(mem_filter.mp hj).1,ite_true,sub_div]
      rw [div_self (ne_of_gt hU)]
      ring
    rw [hh,sum_congr rfl he]
    simp_rw [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    simp only [x, hi, ite_true, ← mul_div_assoc]
    exact (div_le_div_iff₀ hU hU).2 (by
      have hh := local_bound B P q w hw hc hsize hload hmass i hi
      exact mul_le_mul_of_nonneg_right hh hU.le)
  obtain ⟨C,hC,hb⟩ := RepeatCover.weighted_cover (N B P) (symm B P) (loopless B P)
    (q:ℚ) hqR x hx P hloc
  refine ⟨C,hC.1, ?_, ?_⟩
  · intro i hi j hj hij
    have hiP := (mem_sdiff.mp hi).1
    have hjP := (mem_sdiff.mp hj).1
    have hlt : ¬ 2 ≤ (row B i ∩ row B j).card := by
      intro h
      have hadj : RepeatCover.adj (N B P) i j := by
        simpa [RepeatCover.adj,N,repeatNeighbors,hiP,hjP,ne_comm] using And.intro hij h
      exact (hC.2 i hiP j hjP hadj).elim (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
    obtain ⟨k,hki,hkj⟩ := hc i j
    have hp : 0 < (row B i ∩ row B j).card := card_pos.mpr ⟨k, by simp [row,hki,hkj]⟩
    omega
  · have hsum : ∑ i ∈ P, x i = (∑ i ∈ P, (lowUnit q-w i)) / lowUnit q := by
      simp only [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i hi
      simp [x,hi,div_eq_mul_inv]
    rw [hsum] at hb
    have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*lowUnit q by linarith)
    have hre : 2 * lowUnit q * (((q:ℚ)+1)/2 * ((∑ i ∈ P, (lowUnit q-w i)) / lowUnit q)) =
        ((q:ℚ)+1) * (∑ i ∈ P, (lowUnit q-w i)) := by
      have hh := div_mul_cancel₀ (∑ i ∈ P, (lowUnit q-w i)) (ne_of_gt hU)
      calc
        _ = ((q:ℚ)+1) * (((∑ i ∈ P, (lowUnit q-w i)) / lowUnit q)*lowUnit q) := by ring
        _ = _ := by rw [hh]
    exact h.trans_eq hre

end LinearSeed

#print axioms LinearSeed.linear_seed
