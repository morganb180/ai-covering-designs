import LineHits

open Finset BigOperators
namespace PlaneHits
open CompletionCounts
variable {P : Type} [DecidableEq P]

structure Plane (V : Finset P) (q : ℕ) (G : Finset (Finset P)) : Prop where
  order : 2≤q
  points : V.card=q*q+q+1
  proper : Partial V q G
  full : G.card=V.card

theorem Plane.join {V : Finset P} {q : ℕ} {G : Finset (Finset P)}
    (C : Plane V q G) {x y : P} (hx : x∈V) (hy : y∈V) (hne : x≠y) :
    ∃! l : Finset P, l∈G ∧ x∈l ∧ y∈l := by
  let a : CompletionCounts.points V := ⟨x,hx⟩
  let b : CompletionCounts.points V := ⟨y,hy⟩
  have hn : a≠b := fun e => hne (congrArg Subtype.val e)
  obtain ⟨l,hl,huniq⟩ := ReconstructionPlane.unique_join
    (internalLine C.proper) q C.order (by simpa using C.full.trans C.points)
    (by simpa using C.points) (internal_size C.proper) (internal_inter C.proper) hn
  refine ⟨l.val,⟨l.property,(internal_mem C.proper l a).mp hl.1,(internal_mem C.proper l b).mp hl.2⟩,?_⟩
  intro k hk
  let k' : CompletionCounts.lines G := ⟨k,hk.1⟩
  exact congrArg Subtype.val (huniq k' ⟨(internal_mem C.proper k' a).mpr hk.2.1,
    (internal_mem C.proper k' b).mpr hk.2.2⟩)

theorem Plane.pencil_card {V : Finset P} {q : ℕ} {G : Finset (Finset P)}
    (C : Plane V q G) {x : P} (hx : x∈V) :
    (pencil G x).card=q+1 := by
  obtain ⟨hD,hn,hc⟩ := pencil_facts V q G C.proper x
  have eq : petals G x=V.erase x := by
    apply subset_antisymm
    · intro y hy
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hy),hD hy⟩
    · intro y hy
      obtain ⟨hne,hy'⟩ := mem_erase.mp hy
      obtain ⟨l,hl,_⟩ := C.join hx hy' (Ne.symm hne)
      exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨hl.1,hl.2.1⟩,mem_erase.mpr ⟨hne,hl.2.2⟩⟩
  rw [eq,card_erase_of_mem hx,C.points] at hc
  have H : deg G x*q=(q+1)*q := by rw [Nat.add_mul,one_mul]; omega
  exact Nat.eq_of_mul_eq_mul_right (by have := C.order; omega) H

theorem Plane.pencil_meet {V : Finset P} {q : ℕ} {G : Finset (Finset P)}
    (C : Plane V q G) {x y : P} (hx : x∈V) (hy : y∈V) (hne : x≠y) :
    (pencil G x ∩ pencil G y).Nonempty := by
  obtain ⟨l,hl,_⟩ := C.join hx hy hne
  exact ⟨l,mem_inter.mpr ⟨mem_filter.mpr ⟨hl.1,hl.2.1⟩,mem_filter.mpr ⟨hl.1,hl.2.2⟩⟩⟩

def hit (G : Finset (Finset P)) (S : Finset P) := S.biUnion (pencil G)

theorem mem_hit {G : Finset (Finset P)} {S l : Finset P} :
    l∈hit G S ↔ l∈G ∧ ∃ x∈S,x∈l := by
  unfold hit pencil
  simp only [mem_biUnion,mem_filter]
  grind

theorem Plane.small_hit {V : Finset P} {q : ℕ} {G : Finset (Finset P)}
    (C : Plane V q G) {S : Finset P} (hV : S⊆V) (hne : S.Nonempty) :
    (hit G S).card≤S.card*q+1 :=
  LineHits.point_bound (pencil G) q S hne (fun p hp => (C.pencil_card (hV hp)).le)
    (fun p hp z hz e => C.pencil_meet (hV hp) (hV hz) e)

theorem Plane.forced_collinear {V : Finset P} {q : ℕ} {G : Finset (Finset P)}
    (C : Plane V q G) {S : Finset P} (hV : S⊆V) (hS : 3≤S.card)
    (hlarge : 3*q+(S.card-3)*(q-1)<(hit G S).card) :
    ∃ l∈G,S⊆l := by
  by_contra hn
  push Not at hn
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<S.card)
  have hpos : 0<(S.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b,hb⟩ := card_pos.mp hpos
  obtain ⟨hab,hb⟩ := mem_erase.mp hb
  obtain ⟨l,hl,huniq⟩ := C.join (hV ha) (hV hb) (Ne.symm hab)
  obtain ⟨c,hc,hcl⟩ := not_subset.mp (hn l hl.1)
  have hz : (pencil G a∩pencil G b∩pencil G c).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨⟨hka,hkb⟩,hkc⟩ := (mem_inter.mp hk).imp mem_inter.mp id
    have e := huniq k ⟨(mem_filter.mp hka).1,(mem_filter.mp hka).2,(mem_filter.mp hkb).2⟩
    exact hcl (e ▸ (mem_filter.mp hkc).2)
  have H := LineHits.triple_bound (pencil G) q S (by have := C.order; omega)
    a b c ha hb hc (Ne.symm hab) (fun e => hcl (e ▸ hl.2.1)) (fun e => hcl (e ▸ hl.2.2))
    (fun p hp => (C.pencil_card (hV hp)).le) (fun p hp z hz e => C.pencil_meet (hV hp) (hV hz) e) hz
  exact (not_lt_of_ge H) hlarge

end PlaneHits
#print axioms PlaneHits.Plane.join
#print axioms PlaneHits.Plane.pencil_card
#print axioms PlaneHits.Plane.forced_collinear

namespace PlaneHits
open CompletionCounts
variable {P : Type} [DecidableEq P]

theorem Plane.off_line_hits {V : Finset P} {q : ℕ} {G : Finset (Finset P)}
    (C : Plane V q G) {S l : Finset P} (hl : l∈G) (hS : S⊆l)
    {p : P} (hp : p∈V) (hp' : p∉l) :
    S.card ≤ (hit G S ∩ pencil G p).card := by
  classical
  have H : ∀ x : {x // x∈S}, ∃! k : Finset P, k∈G ∧ p∈k ∧ x.val∈k :=
    fun x => C.join hp ((C.proper.1 l hl).1 (hS x.property)) (fun e => hp' (e ▸ hS x.property))
  let f : {x // x∈S} → Finset P := fun x => (H x).exists.choose
  have hf : ∀ x : {x // x∈S}, f x∈G ∧ p∈f x ∧ x.val∈f x := fun x => (H x).exists.choose_spec
  have Hinj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    by_contra h
    have Hk := hf a
    have Hk' := hf b
    have Hne : l≠f a := fun ee => hp' (ee ▸ Hk.2.1)
    have J := C.proper.2 l hl (f a) Hk.1 Hne
    have J' := intersection_pin J (hS a.property) Hk.2.2
    have hm : b.val∈l∩f a := mem_inter.mpr ⟨hS b.property,e ▸ Hk'.2.2⟩
    rw [J',mem_singleton] at hm
    exact h hm.symm
  have hs : S.attach.image f ⊆ hit G S ∩ pencil G p := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact mem_inter.mpr ⟨mem_hit.mpr ⟨(hf x).1,x.val,x.property,(hf x).2.2⟩,
      mem_filter.mpr ⟨(hf x).1,(hf x).2.1⟩⟩
  have K := card_le_card hs
  rw [card_image_of_injective _ Hinj,card_attach] at K
  exact K

theorem Plane.seed_bounds {V : Finset P} {q : ℕ} {G F : Finset (Finset P)}
    (C : Plane V q G) (hF : F⊆G) {S : Finset P} (hV : S⊆V) (hsize : S.card=q)
    (hq : 4≤q) (hl : ∀ l∈F, ∃ x∈S,x∈l)
    (hcount : q*q+3<F.card+q) :
    ∃ l∈G,S⊆l := by
  have hs : F⊆hit G S := fun l hm => mem_hit.mpr ⟨hF hm,hl l hm⟩
  have T := card_le_card hs
  apply C.forced_collinear hV (by omega)
  rw [hsize]
  have E : (q-3)*(q-1)+q+q+q+q=q*q+3 := by
    have A : q-3+3=q := by omega
    have B : q-1+1=q := by omega
    nlinarith
  omega

end PlaneHits
#print axioms PlaneHits.Plane.off_line_hits
#print axioms PlaneHits.Plane.seed_bounds
