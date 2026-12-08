import CompletionFit
import ActiveSeed

namespace CompletionPrice

/-- The finite affine-direction reductions imply validity of the split-plane
price for every positive support. This lemma verifies their scalar end only. -/
theorem split_price (q a s c : ℤ) (hq : 4≤q) (ha : 0≤a) (hc : 0≤c)
    (hcase :
      (a=2 ∧ s=0 ∧ q≤c) ∨
      (s=q ∧ 1≤a+c) ∨
      (1≤s ∧ q≤c) ∨
      (s=q-1 ∧ q-2≤c) ∨
      (s=q-2 ∧ q-1≤c)) :
    q*(2*q+1) ≤ q*a+2*q*s+(2*q-1)*c := by
  have hq' : 0≤q := by omega
  have h2q : 0≤2*q := by omega
  have hu : 0≤2*q-1 := by omega
  have ha' := mul_nonneg hq' ha
  have hh := mul_nonneg (show 0≤q-4 by omega) hq'
  rcases hcase with ⟨rfl,rfl,h⟩|⟨hS,h⟩|⟨h,g⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · have H := mul_le_mul_of_nonneg_left h hu
    nlinarith only [H]
  · subst s
    have H := mul_le_mul_of_nonneg_left h hq'
    have H' := mul_nonneg (show 0≤q-1 by omega) hc
    nlinarith only [H,H']
  · have H := mul_le_mul_of_nonneg_left h h2q
    have H' := mul_le_mul_of_nonneg_left g hu
    nlinarith only [H,H',ha']
  · have H := mul_le_mul_of_nonneg_left h hu
    nlinarith only [H,hh,ha']
  · have H := mul_le_mul_of_nonneg_left h hu
    nlinarith only [H,hh,ha']

end CompletionPrice
#print axioms CompletionPrice.split_price

open Finset BigOperators
namespace CompletionPrice
open RepeatIncidence
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem dual_mass (B : J → Finset X) (w : X → ℚ) (p : J → ℚ) (C K : ℚ)
    (hw : ∀ i, 0≤w i) (hp : ∀ j, 0≤p j)
    (hload : ∀ j, load B w j≤C)
    (hcover : ∀ i, K≤∑ j ∈ row B i,p j) :
    K*(∑ i,w i) ≤ C*(∑ j,p j) := by
  have h := sum_le_sum (s:=(univ : Finset X))
    (fun i _ => mul_le_mul_of_nonneg_left (hcover i) (hw i))
  simp_rw [mul_sum] at h
  rw [show (∑ i,w i*K)=K*(∑ i,w i) by rw [← sum_mul,mul_comm]] at h
  have he : ∀ i, (∑ j ∈ row B i, w i*p j)=
      ∑ j, if i ∈ B j then w i*p j else 0 := by
    intro i
    rw [← sum_filter]
    rfl
  simp_rw [he] at h
  rw [sum_comm] at h
  have hs : ∀ j, (∑ i, if i∈B j then w i*p j else 0) = load B w j*p j := by
    intro j
    rw [← sum_filter, filter_mem_eq_inter,univ_inter,load,sum_mul]
  simp_rw [hs] at h
  apply h.trans
  rw [mul_sum]
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hload j) (hp j))

end CompletionPrice
#print axioms CompletionPrice.dual_mass

namespace CompletionPrice
open Finset BigOperators RepeatIncidence LinearSeed ActiveSeed
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

/-- On any codimension-one set of labels, uniform pricing is too cheap:
an actual positive low support must use its missing label. This is used
both before and after swapping the original outsider and split point. -/
theorem outside_low (q : ℕ) (hq : 3≤q) (B : J → Finset X)
    (w : X → ℚ) (C : Config q B w)
    (hJ : Fintype.card J=q*q+q+2) (V : Finset J) (hV : V.card=q*q+q+1) :
    ∃ i : X, (row B i).card=q+1 ∧ ¬ row B i⊆V := by
  classical
  by_contra hn
  push Not at hn
  let p : J → ℚ := fun j => if j∈V then 1 else 0
  have hprice : ∀ j, 0≤p j := by intro j; by_cases h : j∈V <;> simp [p,h]
  have hsum : (∑ j, p j)=(V.card:ℚ) := by
    simp [p,←sum_filter,filter_mem_eq_inter]
  have hcover : ∀ i, (q:ℚ)+1 ≤ ∑ j ∈ row B i,p j := by
    intro i
    have H : (∑ j ∈ row B i,p j)=(((row B i)∩V).card:ℚ) := by
      simp [p,←sum_filter,filter_mem_eq_inter]
    rw [H]
    rw [← Nat.cast_one,←Nat.cast_add]
    apply Nat.cast_le.mpr
    have hc := min_row hq C i
    by_cases hs : (row B i).card=q+1
    · rw [inter_eq_left.mpr (hn i hs)]
      exact hc
    · have ha : (univ \ V).card=1 := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,hJ,hV]
        omega
      have hb := card_le_card (show ((row B i)\V)⊆(univ\V) from
        fun j hj => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩)
      have hd := card_sdiff_add_card_inter (row B i) V
      omega
  have h := dual_mass B w p (cap q) ((q:ℚ)+1)
    (fun i => (C.positives i).le) hprice C.capacity hcover
  have H := mul_le_mul_of_nonneg_left C.mass (show 0≤(q:ℚ)+1 by positivity)
  rw [hsum,hV] at h
  push_cast at h
  have E : ((q:ℚ)+1)*target q - cap q*((q:ℚ)*q+q+1)=(q:ℚ) := by
    dsimp [target,cap]
    ring
  have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  linarith only [h,H,E,qpos]

end CompletionPrice
#print axioms CompletionPrice.outside_low
