import ExactValues

open Finset BigOperators
namespace MatchingValues
open ExactValues RepeatIncidence
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Padding the label set is allowed: the added blocks are empty. -/
def pad {m n : ℕ} (B : Fin m → Finset X) (j : Fin n) : Finset X :=
  if h : j.val<m then B ⟨j.val,h⟩ else ∅

theorem pad_covers {m n : ℕ} (h : m≤n) (B : Fin m → Finset X)
    (hB : covers B) : covers (pad (n:=n) B) := by
  intro x y
  obtain ⟨j,hx,hy⟩ := hB x y
  refine ⟨⟨j.val,j.isLt.trans_le h⟩,?_,?_⟩
  · simpa [pad,j.isLt] using hx
  · simpa [pad,j.isLt] using hy

theorem bound_of_exact {n m : ℕ} (hm : m≤n) {r : ℚ} (hr : 0<r)
    (H : Exact n r) (B : Fin m → Finset X) (w : X → ℚ)
    (hB : covers B) (hw : ∀ x,0≤w x) (hc : ∀ j,load B w j≤1) :
    (∑ x,w x)≤1/r := by
  let t := ∑ x,w x
  let D := pad (n:=n) B
  by_cases ht : 0<t
  · let u : X → ℚ := fun x=> w x/t
    have hsum : (∑ x,u x)=1 := by
      simp_rw [u,div_eq_mul_inv]
      rw [←sum_mul,show (∑ x,w x)=t from rfl,←div_eq_mul_inv,div_self ht.ne']
    obtain ⟨j,hj⟩ := H.2 X D u (pad_covers hm B hB) (fun x => div_nonneg (hw x) ht.le) hsum
    have hcap : ∀ j,load D w j≤1 := by
      intro j
      by_cases h : j.val<m
      · simpa [D,pad,h,load] using hc ⟨j.val,h⟩
      · simp [D,pad,h,load]
    have hh : r≤1/t := by
      have he : load D u j=load D w j/t := by simp [load,u,div_eq_mul_inv,sum_mul]
      rw [he] at hj
      exact hj.trans (div_le_div_of_nonneg_right (hcap j) ht.le)
    exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using (le_div_iff₀ ht).mp hh)
  · exact (le_of_not_gt ht).trans (by positivity)

theorem order4 {m : ℕ} (hm : m≤22) (B : Fin m → Finset X) (w : X → ℚ)
    (hB : covers B) (hw : ∀ x,0≤w x) (hc : ∀ j,load B w j≤1) :
    (∑ x,w x)≤38/9 := by
  have H := bound_of_exact hm (by norm_num) exact_L22 B w hB hw hc
  norm_num at H ⊢
  exact H

theorem order5 {m : ℕ} (hm : m≤32) (B : Fin m → Finset X) (w : X → ℚ)
    (hB : covers B) (hw : ∀ x,0≤w x) (hc : ∀ j,load B w j≤1) :
    (∑ x,w x)≤57/11 := by
  have H := bound_of_exact hm (by norm_num) exact_L32 B w hB hw hc
  norm_num at H ⊢
  exact H

end MatchingValues
#print axioms MatchingValues.order4
#print axioms MatchingValues.order5
