import HighUnion
import SeedBridge

open Finset BigOperators
namespace ActiveSeed
open RepeatIncidence LinearSeed

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

structure Config (q : ℕ) (B : J → Finset X) (w : X → ℚ) : Prop where
  positives : ∀ i, 0 < w i
  pairs : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j
  capacity : ∀ j, load B w j ≤ cap q
  mass : target q ≤ ∑ i, w i
  labels : Fintype.card J ≤ q^2+q+2
  active : Fintype.card X ≤ (univ.filter (fun j => load B w j = cap q)).card

def low (B : J → Finset X) (q : ℕ) : Finset X := univ.filter (fun i => (row B i).card=q+1)
def mins (B : J → Finset X) (q : ℕ) : Finset X := univ.filter (fun i => (row B i).card=q+2)
def overs (B : J → Finset X) (q : ℕ) : Finset X := univ.filter (fun i => q+3≤(row B i).card)
def tight (B : J → Finset X) (q : ℕ) (w : X → ℚ) : Finset J := univ.filter (fun j => load B w j=cap q)

theorem min_row {B : J → Finset X} {q : ℕ} {w : X → ℚ}
    (hq : 3 ≤ q) (C : Config q B w) (i : X) :
    q+1 ≤ (row B i).card := by
  have wt := weighted_row B ∅ w (fun i => (C.positives i).le) C.pairs i (cap q) C.capacity
  have h1 : 1 ≤ (row B i).card := by
    obtain ⟨j,hj,_⟩ := C.pairs i i
    exact card_pos.mpr ⟨j, by simp [row,hj]⟩
  have hr : (1:ℚ) ≤ (row B i).card := by exact_mod_cast h1
  have hq' : (3:ℚ) ≤ q := by exact_mod_cast hq
  by_contra! h
  have hh : ((row B i).card:ℚ) ≤ q := by exact_mod_cast (show (row B i).card≤q by omega)
  have hpos : 0 ≤ cap q := by dsimp [cap]; positivity
  have hu := mul_le_mul_of_nonneg_right hh hpos
  have hnon := mul_nonneg (sub_nonneg.mpr hr) (C.positives i).le
  have hm := C.mass
  simp only [repeatNeighbors,filter_empty,sum_empty,add_zero] at wt
  dsimp [target] at hm
  linarith

theorem part_sets {q : ℕ} {B : J → Finset X} {w : X → ℚ} (hq : 3≤q)
    (C : Config q B w) :
    (univ : Finset X) = low B q ∪ (mins B q ∪ overs B q) ∧
    Disjoint (low B q) (mins B q ∪ overs B q) ∧ Disjoint (mins B q) (overs B q) := by
  refine ⟨?_,?_,?_⟩
  · ext i
    have h := min_row hq C i
    simp only [low,mins,overs,mem_univ,mem_union,mem_filter,true_and,true_iff]
    omega
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [low,mins,overs,mem_univ,mem_union,mem_filter,true_and] at hi hj
    omega
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [mins,overs,mem_univ,mem_filter,true_and] at hi hj
    omega

theorem min_weight {q : ℕ} {B : J → Finset X} {w : X → ℚ}
    (C : Config q B w) (i : X) (hi : i ∈ mins B q) :
    w i ≤ (((q:ℚ)+2)*cap q-target q)/((q:ℚ)+1) := by
  have hdeg : (row B i).card=q+2 := (mem_filter.mp hi).2
  have wt := weighted_row B ∅ w (fun i => (C.positives i).le) C.pairs i (cap q) C.capacity
  have hm := C.mass
  simp only [repeatNeighbors,filter_empty,sum_empty,add_zero,hdeg,
    Nat.cast_add,Nat.cast_ofNat] at wt
  apply (le_div_iff₀ (by positivity : 0<(q:ℚ)+1)).mpr
  linarith

theorem budget_highs {q : ℕ} {B : J → Finset X} {w : X → ℚ}
    (hq : 3≤q) (C : Config q B w) :
    (∑ i ∈ mins B q,w i)+(∑ i ∈ overs B q,2*w i) ≤ 2*(q:ℚ)^2 := by
  let P := low B q
  let G := mins B q
  let O := overs B q
  obtain ⟨hp,hd1,hd2⟩ := part_sets hq C
  change (univ:Finset X) = P ∪ (G ∪ O) at hp
  change Disjoint P (G∪O) at hd1
  change Disjoint G O at hd2
  have hnm : ∀ i, ((q:ℚ)+1)*w i +
      (if i ∈ G then w i else 0) + (if i∈O then 2*w i else 0) ≤
      ((row B i).card:ℚ)*w i := by
    intro i
    have hi : i∈P ∨ i∈G ∨ i∈O := by
      have hh : i∈(univ:Finset X) := mem_univ i
      simpa only [hp,mem_union] using hh
    by_cases hg : i∈G
    · have hO : i∉O := Finset.disjoint_left.mp hd2 hg
      have hs : (row B i).card=q+2 := (mem_filter.mp hg).2
      simp only [hg,hO,ite_true,ite_false,add_zero,hs,Nat.cast_add,Nat.cast_ofNat]
      ring_nf
      exact le_rfl
    · by_cases ho : i∈O
      · have hs : ((q:ℚ)+3) ≤ (row B i).card := by
          exact_mod_cast (mem_filter.mp ho).2
        have h := mul_le_mul_of_nonneg_right hs (C.positives i).le
        simp only [hg,ho,ite_true,ite_false,add_zero]
        linarith
      · have h := min_row hq C i
        have hs : ((q:ℚ)+1) ≤ (row B i).card := by exact_mod_cast h
        simpa [hg,ho] using mul_le_mul_of_nonneg_right hs (C.positives i).le
  have hsum := sum_le_sum (s:=(univ:Finset X)) (fun i _ => hnm i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_ite_mem,sum_ite_mem,
    univ_inter,univ_inter,←SeedBudget.load_sum] at hsum
  have hloads := sum_le_sum (s:=(univ:Finset J)) (fun j _ => C.capacity j)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hloads
  have hNum : (Fintype.card J:ℚ) ≤ ((q:ℚ)^2+q+2) := by exact_mod_cast C.labels
  have hcap : 0 ≤ cap q := by dsimp [cap]; positivity
  have HH := hloads.trans (mul_le_mul_of_nonneg_right hNum hcap)
  have hmass := mul_le_mul_of_nonneg_left C.mass (show 0≤(q:ℚ)+1 by positivity)
  have hs : ((q:ℚ)^2+q+2)*cap q-((q:ℚ)+1)*target q=2*(q:ℚ)^2 := by
    dsimp [target,cap]; ring
  exact (show (∑ i ∈ G,w i)+(∑ i∈O,2*w i) ≤ 2*(q:ℚ)^2 by linarith only [hs,HH,hmass,hsum])


theorem summary {q : ℕ} {B : J → Finset X} {w : X → ℚ}
    (hq : 3≤q) (C : Config q B w) :
    let P := low B q
    let G := mins B q
    let O := overs B q
    let a := ∑ i ∈ G,w i
    let b := ∑ i ∈ O,w i
    let H := a+b
    let D := ∑ i ∈ P,(lowUnit q-w i)
    (P.card+G.card+O.card=Fintype.card X) ∧
    (P.card+G.card+O.card≤q^2+q+2) ∧
    (D=lowUnit q*(P.card:ℚ)-((∑ i,w i)-H)) ∧
    (D≤2*q-2+((P.card:ℚ)-((q:ℚ)^2+2))*lowUnit q) ∧
    (0≤b ∧ b≤2*(q:ℚ)^2-H) ∧
    (H-b≤(((q:ℚ)+2)*cap q-target q)/((q:ℚ)+1)*(G.card:ℚ)) := by
  dsimp only
  obtain ⟨hp,hd1,hd2⟩ := part_sets hq C
  have hMass : (∑ i,w i) =
      (∑ i∈low B q,w i)+(∑ i∈mins B q,w i)+(∑ i∈overs B q,w i) := by
    rw [hp,sum_union hd1,sum_union hd2]
    ring
  have hK : (low B q).card+(mins B q).card+(overs B q).card = Fintype.card X := by
    have hc := congrArg Finset.card hp
    rw [card_univ,card_union_of_disjoint hd1,card_union_of_disjoint hd2] at hc
    omega
  have ha : Fintype.card X ≤ Fintype.card J := C.active.trans (by
    simpa using card_le_card (filter_subset (fun j => load B w j=cap q) (univ:Finset J)))
  have hB := budget_highs hq C
  rw [←mul_sum] at hB
  have hG := sum_le_sum (s:=mins B q) (fun i hi => min_weight C i hi)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hG
  have hL : ∀ i ∈ low B q, (row B i).card=q+1 := fun _ hi => (mem_filter.mp hi).2
  have hH : ∀ i ∉ low B q, q+2≤(row B i).card := by
    intro i hi
    have ht := min_row hq C i
    have hn : ¬ (row B i).card=q+1 := fun h => hi (by simp [low,h])
    omega
  refine ⟨hK,?_,?_,SeedBudget.deficit_budget B (low B q) q w
    (fun i => (C.positives i).le) hL hH C.capacity C.labels C.mass, ?_,?_⟩
  · rw [hK]
    exact ha.trans C.labels
  · rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hMass]
    ring
  · refine ⟨sum_nonneg (fun i _ => (C.positives i).le),?_⟩
    linarith only [hB]
  · linarith only [hG]

theorem allmin_cost {q r : ℕ} {B : J → Finset X} {w : X → ℚ}
    (hq : 3≤q) (C : Config q B w) (hOver : (overs B q).card=0)
    (hmin : 0<(mins B q).card)
    (hOnly : ∀ j ∈ tight B q w, B j ⊆ low B q → r ≤ (B j).card)
    (hr : 0 ≤ (r:ℚ)*lowUnit q-cap q) :
    (((low B q).card:ℚ)+(mins B q).card-1-((q:ℚ)+1)*(mins B q).card)*
       ((r:ℚ)*lowUnit q-cap q) ≤ (q:ℚ)*(∑ i ∈ low B q,(lowUnit q-w i)) := by
  obtain ⟨hp,hd1,_⟩ := part_sets hq C
  have hO : overs B q=∅ := card_eq_zero.mp hOver
  rw [hO,union_empty] at hp hd1
  have hP : ∀ i, i∈low B q ∨ i∈mins B q := by
    intro i
    have hi : i∈(univ:Finset X) := mem_univ i
    simpa only [hp,mem_union] using hi
  have hC : (low B q).card+(mins B q).card ≤ (tight B q w).card := by
    have hh := congrArg Finset.card hp
    rw [card_univ,card_union_of_disjoint hd1] at hh
    exact hh.ge.trans C.active
  have hU : 0≤lowUnit q := by
    have hh : (3:ℚ)≤q := by exact_mod_cast hq
    dsimp [lowUnit]
    linarith
  exact HighUnion.all_min_exterior B (low B q) (mins B q) q r w (tight B q w)
    (fun i hi => low_cap B (low B q) q hq w (fun v => (C.positives v).le) C.pairs
      (fun v hv => (mem_filter.mp hv).2) C.capacity C.mass i hi)
    (fun i hi => (by exact (mem_filter.mp hi).2 : (row B i).card=q+1))
    (fun i hi => ((mem_filter.mp hi).2 : (row B i).card=q+2).le) C.pairs hP hd1
    (card_pos.mp hmin) hC C.capacity hOnly hU hr

end ActiveSeed
#print axioms ActiveSeed.min_row
#print axioms ActiveSeed.min_weight
#print axioms ActiveSeed.budget_highs
#print axioms ActiveSeed.summary
#print axioms ActiveSeed.allmin_cost
