import Mathlib.Combinatorics.Configuration
import Mathlib.Tactic.Linarith

open Finset BigOperators
namespace ReconstructionPlane
variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P]
variable (lines : L → Finset P)
def incidence : Membership P L := ⟨fun l p => p∈lines l⟩

theorem point_off_line (q : ℕ) (hq : 2≤q)
    (hp : Fintype.card P=q*q+q+1) (hs : ∀ l,(lines l).card=q+1) (l : L) :
    ∃ p : P, p∉lines l := by
  by_contra hn
  push Not at hn
  have H : (univ : Finset P)⊆lines l := fun x _ => hn x
  have K := card_le_card H
  rw [card_univ,hp,hs] at K
  nlinarith

theorem line_off_point (q : ℕ) (hq : 2≤q)
    (hl : Fintype.card L=q*q+q+1) (hp : Fintype.card P=q*q+q+1)
    (hs : ∀ l,(lines l).card=q+1)
    (hi : ∀ l k : L,l≠k → (lines l∩lines k).card=1) (p : P) :
    ∃ l : L, p∉lines l := by
  classical
  by_contra hn
  push Not at hn
  have HD : ((univ : Finset L) : Set L).PairwiseDisjoint (fun l => (lines l).erase p) := by
    intro l _ k _ hne
    change Disjoint ((lines l).erase p) ((lines k).erase p)
    rw [disjoint_left]
    intro x hxl hxk
    have H : {p,x}⊆lines l∩lines k := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_inter.mpr ⟨hn l,hn k⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hxl).2,(mem_erase.mp hxk).2⟩
    have C := card_le_card H
    simpa [hi l k hne,(mem_erase.mp hxl).1.symm] using C
  have HS : ∀ l : L, ((lines l).erase p).card=q := fun l => by rw [card_erase_of_mem (hn l),hs]; omega
  have K := card_le_card (show univ.biUnion (fun l : L => (lines l).erase p)⊆univ from subset_univ _)
  rw [card_biUnion HD] at K
  simp_rw [HS,sum_const,nsmul_eq_mul,card_univ,hl,hp] at K
  have Qp : 0<q*q+q+1 := by omega
  have Hmul := Nat.mul_le_mul_left (q*q+q+1) hq
  nlinarith only [K,Hmul,Qp]

noncomputable def hasPoints (q : ℕ) (hq : 2≤q)
    (hl : Fintype.card L=q*q+q+1) (hp : Fintype.card P=q*q+q+1)
    (hs : ∀ l,(lines l).card=q+1)
    (hi : ∀ l k : L,l≠k → (lines l∩lines k).card=1) :
    @Configuration.HasPoints P L (incidence lines) := by
  letI : Membership P L := incidence lines
  classical
  have E : ∀ (l k : L),l≠k → ∃ p, p∈lines l∩lines k := fun l k h =>
    card_pos.mp (by rw [hi l k h]; decide)
  refine { exists_point := point_off_line lines q hq hp hs
           exists_line := line_off_point lines q hq hl hp hs hi
           eq_or_eq := ?_
           mkPoint := fun {l k} h => Classical.choose (E l k h)
           mkPoint_ax := fun {l k} h => mem_inter.mp (Classical.choose_spec (E l k h)) }
  intro p x l k hpl hxl hpk hxk
  by_cases he : l=k
  · exact Or.inr he
  · left
    by_contra hn
    have H : {p,x}⊆lines l∩lines k := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_inter.mpr ⟨hpl,hpk⟩
      · exact mem_inter.mpr ⟨hxl,hxk⟩
    have C := card_le_card H
    simpa [hi l k he,hn] using C

theorem unique_join (q : ℕ) (hq : 2≤q)
    (hl : Fintype.card L=q*q+q+1) (hp : Fintype.card P=q*q+q+1)
    (hs : ∀ l,(lines l).card=q+1)
    (hi : ∀ l k : L,l≠k → (lines l∩lines k).card=1) {p x : P} (hne : p≠x) :
    ∃! l : L, p∈lines l ∧ x∈lines l := by
  letI : Membership P L := incidence lines
  letI : Configuration.HasPoints P L := hasPoints lines q hq hl hp hs hi
  letI : Configuration.HasLines P L := Configuration.HasPoints.hasLines (hp.trans hl.symm)
  let k : L := Configuration.HasLines.mkLine (L:=L) hne
  have H : p ∈ k ∧ x ∈ k := Configuration.HasLines.mkLine_ax (L:=L) hne
  refine ⟨k,?_,?_⟩
  · exact H
  · intro l hj
    exact (Configuration.Nondegenerate.eq_or_eq
      (show p∈l from hj.1) (show x∈l from hj.2) H.1 H.2).resolve_left hne

/-- A square, uniform, pairwise linear incidence system of these sizes
    satisfies Mathlib's full finite projective-plane axioms. -/
noncomputable def recoveredPlane (q : ℕ) (hq : 2≤q)
    (hl : Fintype.card L=q*q+q+1) (hp : Fintype.card P=q*q+q+1)
    (hs : ∀ l,(lines l).card=q+1)
    (hi : ∀ l k : L,l≠k → (lines l∩lines k).card=1) :
    @Configuration.ProjectivePlane P L (incidence lines) := by
  classical
  letI : Membership P L := incidence lines
  letI H : Configuration.HasPoints P L := hasPoints lines q hq hl hp hs hi
  letI K : Configuration.HasLines P L := Configuration.HasPoints.hasLines (hp.trans hl.symm)
  refine { H,K with exists_config := ?_ }
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card L by rw [hl]; omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(lines l).card by rw [hs]; omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<((lines l).erase b).card by rw [card_erase_of_mem hb,hs]; omega)
  have hc' := mem_erase.mp hc
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(((lines l).erase b).erase c).card by
    rw [card_erase_of_mem hc,card_erase_of_mem hb,hs]; omega)
  have hz' := mem_erase.mp hz
  have Hzb := mem_erase.mp hz'.2
  obtain ⟨a,hal⟩ := point_off_line lines q hq hp hs l
  have HAB : b≠a := by rintro rfl; exact hal hb
  obtain ⟨k,hk,hku⟩ := unique_join lines q hq hl hp hs hi HAB
  have kl : k≠l := by rintro rfl; exact hal hk.2
  have hck : c∉lines k := by
    intro hck
    have HD : ({c,b}:Finset P)⊆lines k∩lines l := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_inter.mpr ⟨hck,hc'.2⟩
      · exact mem_inter.mpr ⟨hk.1,hb⟩
    have C := card_le_card HD
    rw [hi k l kl] at C
    simpa [hc'.1] using C
  have hp1 : ∃ a : P,a∉lines l∪lines k := by
    by_contra hn
    push Not at hn
    have EH : (univ : Finset P) ⊆ lines l∪lines k := fun i _ => hn i
    have M := card_le_card EH
    have U := card_union_le (lines l) (lines k)
    rw [card_univ,hp] at M
    rw [hs,hs] at U
    nlinarith
  obtain ⟨p,hp⟩ := hp1
  have hpl : p∉lines l := fun h => hp (mem_union.mpr (Or.inl h))
  have hpk : p∉lines k := fun h => hp (mem_union.mpr (Or.inr h))
  have HPz : p≠z := by rintro rfl; exact hpl Hzb.2
  obtain ⟨v,hv,_⟩ := unique_join lines q hq hl ‹Fintype.card P=q*q+q+1› hs hi HPz
  have vl : v≠l := by rintro rfl; exact hpl hv.1
  have avoided : ∀ u∈lines l,u≠z → u∉lines v := by
    intro u hul huz huv
    have HD : ({u,z}:Finset P)⊆lines v∩lines l := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact mem_inter.mpr ⟨huv,hul⟩
      · exact mem_inter.mpr ⟨hv.2,Hzb.2⟩
    have C := card_le_card HD
    rw [hi v l vl] at C
    simpa [huz] using C
  exact ⟨p,b,c,v,l,k,hpl,hpk,avoided b hb Hzb.1.symm,hb,hk.1,
    avoided c hc'.2 hz'.1.symm,hc'.2,hck⟩

theorem recovered_order (q : ℕ) (hq : 2≤q)
    (hl : Fintype.card L=q*q+q+1) (hp : Fintype.card P=q*q+q+1)
    (hs : ∀ l,(lines l).card=q+1)
    (hi : ∀ l k : L,l≠k → (lines l∩lines k).card=1) :
    @Configuration.ProjectivePlane.order P L (incidence lines)
      (recoveredPlane lines q hq hl hp hs hi)=q := by
  letI : Membership P L := incidence lines
  letI : Configuration.ProjectivePlane P L := recoveredPlane lines q hq hl hp hs hi
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card L by rw [hl]; omega)
  have H := Configuration.ProjectivePlane.pointCount_eq P l
  change Nat.card {p : P // p∈lines l} = Configuration.ProjectivePlane.order P L + 1 at H
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at H
  exact Nat.add_right_cancel H.symm

#print axioms unique_join
#print axioms recoveredPlane
#print axioms recovered_order
end ReconstructionPlane
