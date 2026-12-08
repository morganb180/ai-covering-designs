import RepeatGraphScalar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

open Finset BigOperators
namespace RepeatCover
variable {V : Type*} [DecidableEq V]
variable (N : V → Finset V)

def adj (u v : V) : Prop := v ∈ N u
def neigh (S : Finset V) (u : V) : Finset V := S ∩ N u
def cover (S C : Finset V) : Prop :=
  C ⊆ S ∧ ∀ u ∈ S, ∀ v ∈ S, adj N u v → u ∈ C ∨ v ∈ C

section
variable (hsym : ∀ u v, adj N u v ↔ adj N v u)
variable (hnoloop : ∀ u, ¬ adj N u u)

private theorem neigh_mono {T S : Finset V} (h : T ⊆ S) (v : V) :
    neigh N T v ⊆ neigh N S v := by
  intro u hu
  exact mem_inter.mpr ⟨h (mem_inter.mp hu).1,(mem_inter.mp hu).2⟩

include hsym hnoloop in
private theorem indep_third (S : Finset V) (hmax : ∀ v ∈ S, (neigh N S v).card ≤ 2) :
    ∃ I ⊆ S, S.card ≤ 3*I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ adj N u v := by
  classical
  induction S using Finset.strongInduction with
  | H S IH =>
    by_cases hz : S = ∅
    · subst S; exact ⟨∅, by simp, by simp⟩
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hz
    let B := insert a (neigh N S a)
    let T := S \ B
    have hBn : B ⊆ S := by
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact ha
      · exact (mem_inter.mp hb).1
    have haB : a ∈ B := mem_insert_self _ _
    have haT : a ∉ T := by simp [T,haB]
    have hTS : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset, fun h => haT (h ▸ ha)⟩
    obtain ⟨I,hIT,hIcard,hInd⟩ := IH T hTS (fun v hv =>
      (card_le_card (neigh_mono N hTS.le v)).trans (hmax v (hTS.le hv)))
    have hBcard : B.card ≤ 3 := (card_insert_le _ _).trans (by have := hmax a ha; omega)
    have hsum : T.card+B.card=S.card := card_sdiff_add_card_eq_card hBn
    have haI : a ∉ I := fun h => haT (hIT h)
    refine ⟨insert a I, insert_subset ha (hIT.trans hTS.le), ?_, ?_⟩
    · rw [card_insert_of_notMem haI]; omega
    · intro u hu v hv
      rcases mem_insert.mp hu with rfl|hui
      · rcases mem_insert.mp hv with rfl|hv
        · exact hnoloop v
        · intro hadj
          exact (mem_sdiff.mp (hIT hv)).2
            (mem_insert_of_mem (mem_inter.mpr ⟨hTS.le (hIT hv),hadj⟩))
      · rcases mem_insert.mp hv with rfl|hv
        · intro hadj
          exact (mem_sdiff.mp (hIT hui)).2
            (mem_insert_of_mem (mem_inter.mpr ⟨hTS.le (hIT hui),(hsym u v).mp hadj⟩))
        · exact hInd u hui v hv

include hsym hnoloop in
private theorem core (q : ℚ) (hq : 3 ≤ q) (x : V → ℚ) (S : Finset V)
    (hdeg : ∀ v ∈ S, (neigh N S v).card = 2)
    (hloc : ∀ v ∈ S, (∑ u ∈ neigh N S v, (1-x u)) ≤ q*x v) :
    ∃ C, cover N S C ∧ (C.card : ℚ) ≤ ((q+1)/2)*(∑ v ∈ S, x v) := by
  classical
  obtain ⟨I,hI,hcards,hind⟩ := indep_third N hsym hnoloop S (fun v hv => (hdeg v hv).le)
  refine ⟨S \ I, ⟨sdiff_subset, ?_⟩, ?_⟩
  · intro u hu v hv huv
    by_cases h : u ∈ I
    · exact Or.inr (mem_sdiff.mpr ⟨hv,fun hvI => hind u h v hvI huv⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hu,h⟩)
  have hcard : (S \ I).card + I.card = S.card := card_sdiff_add_card_eq_card hI
  have hc : 3*((S \ I).card : ℚ) ≤ 2*(S.card:ℚ) := by
    exact_mod_cast (show 3*(S \ I).card ≤ 2*S.card by omega)
  have hsum := sum_le_sum (s:=S) hloc
  have hswap : (∑ v ∈ S, ∑ u ∈ neigh N S v, (1-x u)) =
      ∑ u ∈ S, ∑ v ∈ neigh N S u, (1-x u) := by
    simp_rw [neigh, ← filter_mem_eq_inter, sum_filter]
    rw [sum_comm]
    congr 1
    ext z
    apply sum_congr rfl
    intro w _
    have hh := hsym w z
    change z ∈ N w ↔ w ∈ N z at hh
    simp only [hh]
  rw [hswap] at hsum
  simp only [sum_const, nsmul_eq_mul] at hsum
  rw [sum_congr rfl (fun u hu => by rw [hdeg u hu]), ← mul_sum, ← mul_sum,
    sum_sub_distrib] at hsum
  simp at hsum
  have hh : (2*(S.card:ℚ)) ≤ (q+2)*(∑ u ∈ S,x u) := by nlinarith
  have hnon : 0 ≤ ∑ u ∈ S, x u := by
    by_contra! h
    have t := mul_neg_of_pos_of_neg (show 0 < q+2 by linarith) h
    have hc' : (0:ℚ) ≤ S.card := by positivity
    linarith
  nlinarith [mul_nonneg (show 0 ≤ q-1 by linarith) hnon]

private theorem one_neighbor_lower {q : ℚ} (x : V → ℚ) (hx : ∀ v, x v ≤ 1)
    {S : Finset V} {u v : V} (hv : v ∈ neigh N S u)
    (h : (∑ j ∈ neigh N S u, (1-x j)) ≤ q*x u) : 1-x v ≤ q*x u := by
  refine le_trans ?_ h
  exact single_le_sum (f:=fun j => 1-x j) (fun j _ => sub_nonneg.mpr (hx j)) hv

private theorem combine (q : ℚ) (x : V → ℚ) {S R A D : Finset V}
    (hRS : R ⊆ S) (hAR : A ⊆ R) (hD : cover N (S \ R) D)
    (hr : ∀ u ∈ S, ∀ v ∈ S, adj N u v → u ∈ R ∨ v ∈ R → u ∈ A ∨ v ∈ A)
    (ha : (A.card:ℚ) ≤ ((q+1)/2)*(∑ u ∈ R,x u))
    (hd : (D.card:ℚ) ≤ ((q+1)/2)*(∑ u ∈ S \ R,x u)) :
    ∃ C, cover N S C ∧ (C.card:ℚ) ≤ ((q+1)/2)*(∑ u ∈ S,x u) := by
  refine ⟨A ∪ D,⟨?_,?_⟩,?_⟩
  · exact union_subset (hAR.trans hRS) (hD.1.trans sdiff_subset)
  · intro u hu v hv hadj
    by_cases h : u ∈ R ∨ v ∈ R
    · exact (hr u hu v hv hadj h).imp (mem_union_left D) (mem_union_left D)
    · simp only [not_or] at h
      exact (hD.2 u (mem_sdiff.mpr ⟨hu,h.1⟩) v (mem_sdiff.mpr ⟨hv,h.2⟩) hadj).imp
        (mem_union_right A) (mem_union_right A)
  · have hc : ((A∪D).card:ℚ) ≤ (A.card:ℚ)+(D.card:ℚ) := by exact_mod_cast card_union_le A D
    have hs : (∑ u ∈ S \ R,x u)+(∑ u ∈ R,x u)=∑ u ∈ S,x u := sum_sdiff hRS
    nlinarith only [hc,ha,hd,congrArg (fun r : ℚ => ((q+1)/2)*r) hs]

include hsym hnoloop in
/-- End-to-end weighted graph theorem for arbitrary finite induced graphs.
The proof peels paid vertices, leaves and isolates, then treats the 2-regular core by counting. -/
theorem weighted_cover (q : ℚ) (hq : 3 ≤ q) (x : V → ℚ)
    (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (S : Finset V)
    (hloc : ∀ v ∈ S, (∑ u ∈ neigh N S v, (1-x u)) ≤ q*x v) :
    ∃ C, cover N S C ∧ (C.card:ℚ) ≤ ((q+1)/2)*(∑ v ∈ S,x v) := by
  classical
  have restrict {T U : Finset V} (hs : T ⊆ U)
      (hl : ∀ v ∈ U, (∑ u ∈ neigh N U v, (1-x u)) ≤ q*x v) :
      ∀ v ∈ T, (∑ u ∈ neigh N T v, (1-x u)) ≤ q*x v := by
    intro v hv
    exact (sum_le_sum_of_subset_of_nonneg (neigh_mono N hs v)
      (fun j _ _ => sub_nonneg.mpr (hx j).2)).trans (hl v (hs hv))
  have recurse {R S : Finset V} (hR : R ⊆ S) (hn : R.Nonempty) : S \ R ⊂ S := by
    have ⟨v,hv⟩ := hn
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    intro h
    have hh : v ∈ S \ R := h.symm ▸ hR hv
    exact (mem_sdiff.mp hh).2 hv
  induction S using Finset.strongInduction with
  | H S IH =>
    by_cases hex : ∃ a ∈ S, 2/(q+1) ≤ x a
    · obtain ⟨a,ha,hxa⟩ := hex
      let R : Finset V := {a}
      have hR : R ⊆ S := singleton_subset_iff.mpr ha
      have hh := recurse hR (singleton_nonempty a)
      obtain ⟨D,hD,hd⟩ := IH _ hh (restrict hh.le hloc)
      refine combine N q x hR (Subset.refl _) hD (fun u _ v _ _ h => h) ?_ hd
      simp only [R,card_singleton,Nat.cast_one,sum_singleton]
      have hp : (0:ℚ) < q+1 := by linarith
      have h' := (div_le_iff₀ hp).mp hxa
      nlinarith
    · have hsmall : ∀ a ∈ S, x a < 2/(q+1) := by
        intro a ha
        exact lt_of_not_ge (fun h => hex ⟨a,ha,h⟩)
      have hd2 : ∀ a ∈ S, (neigh N S a).card ≤ 2 := by
        intro a ha
        by_contra! h
        obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp h
        have hsub : ({u,v,w}:Finset V) ⊆ neigh N S a := by
          intro j hj
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with rfl|rfl|rfl <;> assumption
        have hs := sum_le_sum_of_subset_of_nonneg (f:=fun j => 1-x j) hsub
          (fun j _ _ => sub_nonneg.mpr (hx j).2)
        rw [sum_insert (by simp [huv,huw]),sum_insert (by simp [hvw]),sum_singleton] at hs
        exact RepeatGraphScalar.degree_at_most_two q (x a) (x u) (x v) (x w) hq
          (hsmall a ha) (hsmall u (mem_inter.mp hu).1) (hsmall v (mem_inter.mp hv).1)
          (hsmall w (mem_inter.mp hw).1) (by simpa [add_assoc] using hs.trans (hloc a ha))
      by_cases hz : ∃ a ∈ S, (neigh N S a).card = 0
      · obtain ⟨a,ha,haz⟩ := hz
        let R : Finset V := {a}
        have hR : R ⊆ S := singleton_subset_iff.mpr ha
        have hh := recurse hR (singleton_nonempty a)
        obtain ⟨D,hD,hd⟩ := IH _ hh (restrict hh.le hloc)
        refine combine N q x (A:=∅) hR (empty_subset _) hD ?_ ?_ hd
        · intro u hu v hv huv h
          exfalso
          have he : neigh N S a = ∅ := card_eq_zero.mp haz
          simp only [R,mem_singleton] at h
          rcases h with rfl|rfl
          · have hm : v ∈ neigh N S u := mem_inter.mpr ⟨hv,huv⟩
            rw [he] at hm; exact notMem_empty v hm
          · have hm : u ∈ neigh N S v := mem_inter.mpr ⟨hu,(hsym u v).mp huv⟩
            rw [he] at hm; exact notMem_empty u hm
        · simp only [card_empty,Nat.cast_zero,R,sum_singleton]
          exact mul_nonneg (by linarith) (hx a).1
      · by_cases ho : ∃ a ∈ S, (neigh N S a).card = 1
        · obtain ⟨a,ha,hao⟩ := ho
          obtain ⟨b,hb⟩ := card_eq_one.mp hao
          have hba : b ∈ neigh N S a := by simp [hb]
          have hbS := (mem_inter.mp hba).1
          have hab : adj N a b := (mem_inter.mp hba).2
          have hab' : adj N b a := (hsym a b).mp hab
          have habN : a ≠ b := fun h => hnoloop b (h ▸ hab)
          let R : Finset V := {a,b}
          have hR : R ⊆ S := insert_subset ha (singleton_subset_iff.mpr hbS)
          have hh := recurse hR ⟨a,mem_insert_self _ _⟩
          obtain ⟨D,hD,hd⟩ := IH _ hh (restrict hh.le hloc)
          refine combine N q x (A:={b}) hR ?_ hD ?_ ?_ hd
          · simp [R]
          · intro u hu v hv huv h
            simp only [R,mem_insert,mem_singleton] at h
            simp only [mem_singleton]
            rcases h with (rfl|rfl)|(rfl|rfl)
            · have hh' : v ∈ neigh N S u := mem_inter.mpr ⟨hv,huv⟩
              rw [hb] at hh'; exact Or.inr (mem_singleton.mp hh')
            · exact Or.inl rfl
            · have hh' : u ∈ neigh N S v := mem_inter.mpr ⟨hu,(hsym u v).mp huv⟩
              rw [hb] at hh'; exact Or.inl (mem_singleton.mp hh')
            · exact Or.inr rfl
          · simp only [card_singleton,Nat.cast_one,R,
              sum_insert (show a ∉ ({b}:Finset V) by simp [habN]),sum_singleton]
            exact RepeatGraphScalar.edge_pays q _ _
              (one_neighbor_lower N x (fun v => (hx v).2) hba (hloc a ha))
              (one_neighbor_lower N x (fun v => (hx v).2) (mem_inter.mpr ⟨ha,hab'⟩)
                (hloc b hbS))
        · exact core N hsym hnoloop q hq x S (fun v hv => by
            have hh₀ : (neigh N S v).card ≠ 0 := fun h => hz ⟨v,hv,h⟩
            have hh₁ : (neigh N S v).card ≠ 1 := fun h => ho ⟨v,hv,h⟩
            have := hd2 v hv
            omega) hloc

end

/-- The rounded consequence, stated without a floor typeclass: any integer
strictly above the rational budget strictly exceeds the cover size. -/
theorem weighted_integral_bound (N : V → Finset V)
    (hsym : ∀ u v, adj N u v ↔ adj N v u) (hnoloop : ∀ u, ¬ adj N u u)
    (q : ℚ) (hq : 3 ≤ q) (x : V → ℚ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (S : Finset V)
    (hloc : ∀ v ∈ S, (∑ u ∈ neigh N S v, (1-x u)) ≤ q*x v) :
    ∃ C, cover N S C ∧ ∀ n : ℕ, ((q+1)/2)*(∑ v ∈ S,x v) < n → C.card < n := by
  obtain ⟨C,hC,h⟩ := weighted_cover N hsym hnoloop q hq x hx S hloc
  refine ⟨C,hC,fun n hn => ?_⟩
  exact_mod_cast h.trans_lt hn

namespace Sharp

def single : Bool → Finset Bool := fun u => {!u}
def full : Finset Bool := {true,false}

theorem one_edge (q : ℚ) (hq : 3 ≤ q) :
    let x : Bool → ℚ := fun _ => 1/(q+1)
    (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
    (∀ v ∈ full, (∑ u ∈ neigh single full v, (1-x u)) ≤ q*x v) ∧
    (∑ u ∈ full,x u) = 2/(q+1) ∧
    (∀ C, cover single full C → 1 ≤ C.card) := by
  dsimp only
  have hp : (0:ℚ) < q+1 := by linarith
  have hn : q+1 ≠ 0 := ne_of_gt hp
  have he : q*(1/(q+1))=1-1/(q+1) := by
    have hh := div_mul_cancel₀ (1:ℚ) hn
    nlinarith
  refine ⟨fun v => ⟨by positivity,?_⟩, ?_, ?_,?_⟩
  · exact (div_le_iff₀ hp).2 (by linarith)
  · intro v _
    have hs : neigh single full v = {!v} := by cases v <;> decide
    rw [hs, sum_singleton, he]
  · have hb : true ∉ ({false}:Finset Bool) := by decide
    rw [full,sum_insert hb,sum_singleton]
    ring
  · intro C hC
    have hh := hC.2 true (by decide) false (by decide) (by simp [adj, single])
    exact card_pos.mpr (hh.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩))

end Sharp
end RepeatCover

#print axioms RepeatCover.weighted_cover
#print axioms RepeatCover.weighted_integral_bound
#print axioms RepeatCover.Sharp.one_edge
