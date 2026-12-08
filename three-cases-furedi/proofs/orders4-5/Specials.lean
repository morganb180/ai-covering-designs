import PlaneHits
import SplitPrice

open Finset BigOperators
namespace Specials
open CompletionCounts PlaneHits RepeatIncidence ActiveSeed

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

structure Seed (q : ℕ) (B : J → Finset X) (V : Finset J)
    (G F : Finset (Finset J)) : Prop where
  plane : Plane V q G
  sub : F⊆G
  actual : ∀ l∈F, ∃ i, row B i=l
  count : q*q≤F.card+1
  hit_count : q*q+3<F.card+q

theorem rows_meet (B : J → Finset X) (w : X → ℚ) (q : ℕ)
    (C : Config q B w) (i j : X) : ((row B i)∩(row B j)).Nonempty := by
  obtain ⟨t,hi,hj⟩ := C.pairs i j
  exact ⟨t,by simp [row,hi,hj]⟩

theorem Seed.meets {q : ℕ} {B : J → Finset X} {V : Finset J}
    {G F : Finset (Finset J)} (S : Seed q B V G F) {w : X → ℚ} (C : Config q B w)
    (i : X) {l : Finset J} (hl : l∈F) : ∃ x∈row B i,x∈l := by
  obtain ⟨j,e⟩ := S.actual l hl
  obtain ⟨x,h⟩ := rows_meet B w q C i j
  exact ⟨x,(mem_inter.mp h).1,e ▸ (mem_inter.mp h).2⟩

theorem outside_on_erase (q : ℕ) (hq : 3≤q) (B : J → Finset X) (w : X → ℚ)
    (C : Config q B w) (hJ : Fintype.card J=q*q+q+2) (z : J) :
    ∃ (i : X) (A : Finset J), z∉A ∧ A.card=q ∧ row B i=insert z A := by
  let W := (univ : Finset J).erase z
  have H : W.card=q*q+q+1 := by
    rw [show W=(univ:Finset J).erase z from rfl,card_erase_of_mem (mem_univ z),card_univ,hJ]
    omega
  obtain ⟨i,hi,hn⟩ := CompletionPrice.outside_low q hq B w C hJ W H
  obtain ⟨j,hjr,hjW⟩ := not_subset.mp hn
  have e : j=z := by
    by_contra h
    exact hjW (by simp [W,h])
  have hz : z∈row B i := e ▸ hjr
  exact ⟨i,(row B i).erase z,notMem_erase _ _,by rw [card_erase_of_mem hz,hi]; omega,
    (insert_erase hz).symm⟩

theorem special_rows {q : ℕ} (hq : 4≤q) {B : J → Finset X} {V : Finset J}
    {G F : Finset (Finset J)} (S : Seed q B V G F) {w : X → ℚ} (C : Config q B w)
    (hJ : Fintype.card J=q*q+q+2) :
    ∃ (z p : J) (A l : Finset J), V=(univ:Finset J).erase z ∧ p∈V ∧
      A.card=q ∧ p∉A ∧ l=insert p A ∧ l∈G ∧
      (∃ i,row B i=insert z A) ∧ (∃ i,row B i=l) ∧
      (∀ k∈F,k=l ∨ p∉k) := by
  have hV := S.plane.points
  have hlt : V.card < (univ : Finset J).card := by rw [card_univ,hJ,hV]; omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hvsub : V⊆ (univ:Finset J).erase z := by
    intro t ht
    exact mem_erase.mpr ⟨fun e => hz (e ▸ ht),mem_univ _⟩
  have hvz : V=(univ:Finset J).erase z := by
    apply eq_of_subset_of_card_le hvsub
    rw [card_erase_of_mem (mem_univ z),card_univ,hJ,hV]
    omega
  obtain ⟨i,A,hzA,hA,hi⟩ := outside_on_erase q (by omega) B w C hJ z
  have hAV : A⊆V := by
    rw [hvz]
    exact fun j hj => mem_erase.mpr ⟨fun e => hzA (e ▸ hj),mem_univ _⟩
  have hAF : ∀ k∈F,∃ x∈A,x∈k := by
    intro k hk
    obtain ⟨x,hx,hm⟩ := S.meets C i hk
    rw [hi] at hx
    rcases mem_insert.mp hx with rfl|hx
    · exact False.elim (hz ((S.plane.proper.1 k (S.sub hk)).1 hm))
    · exact ⟨x,hx,hm⟩
  obtain ⟨l,hl,hAl⟩ := S.plane.seed_bounds S.sub hAV hA hq hAF S.hit_count
  have hlV := (S.plane.proper.1 l hl).1
  have hlc := (S.plane.proper.1 l hl).2
  have hlt' : A.card<l.card := by omega
  obtain ⟨p,hpl,hpA⟩ := exists_mem_notMem_of_card_lt_card hlt'
  have hpV := hlV hpl
  have hpz : p≠z := fun e => hz (e ▸ hpV)
  have he : l=insert p A := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hpl hAl) (by rw [card_insert_of_notMem hpA]; omega)
  have hFp : ∀ k∈F,k=l ∨ p∉k := by
    intro k hk
    by_cases e : k=l
    · exact Or.inl e
    · right
      intro hpk
      obtain ⟨x,hxA,hxk⟩ := hAF k hk
      have J := intersection_pin (S.plane.proper.2 k (S.sub hk) l hl e) hpk hpl
      have H := mem_inter.mpr ⟨hxk,hAl hxA⟩
      rw [J,mem_singleton] at H
      exact hpA (H ▸ hxA)
  refine ⟨z,p,A,l,hvz,hpV,hA,hpA,he,hl,⟨i,hi⟩,?_,hFp⟩
  by_cases hF : l∈F
  · exact S.actual l hF
  have hnof : ∀ k∈F,p∉k := fun k hk => (hFp k hk).resolve_left (fun e => hF (e ▸ hk))
  obtain ⟨j,T,hpT,hT,hj⟩ := outside_on_erase q (by omega) B w C hJ p
  have hTF : ∀ k∈F,∃ x∈T.erase z,x∈k := by
    intro k hk
    obtain ⟨x,hx,hxk⟩ := S.meets C j hk
    rw [hj] at hx
    rcases mem_insert.mp hx with rfl|hx
    · exact False.elim (hnof k hk hxk)
    · exact ⟨x,mem_erase.mpr ⟨fun e => hz ((S.plane.proper.1 k (S.sub hk)).1 (e ▸ hxk)),hx⟩,hxk⟩
  have hTeV : T.erase z⊆V := by
    rw [hvz]
    exact fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
  have hzT : z∉T := by
    intro hz'
    have hc : (T.erase z).card=q-1 := by rw [card_erase_of_mem hz',hT]
    have hne : (T.erase z).Nonempty := card_pos.mp (by omega)
    have Hh := S.plane.small_hit hTeV hne
    rw [hc] at Hh
    have H := card_le_card (show F⊆hit G (T.erase z) from
      fun k hk => mem_hit.mpr ⟨S.sub hk,hTF k hk⟩)
    have J := S.count
    have E : (q-1)*q+q=q*q := by
      have e : q-1+1=q := by omega
      calc
        _=(q-1+1)*q := by ring
        _=_ := by rw [e]
    omega
  rw [erase_eq_of_notMem hzT] at hTF hTeV
  obtain ⟨k,hk,hTk⟩ := S.plane.seed_bounds S.sub hTeV hT hq hTF S.hit_count
  have hpk : p∈k := by
    by_contra hnp
    have Hc := S.plane.off_line_hits hk hTk hpV hnp
    have Hd := S.plane.small_hit hTeV (card_pos.mp (by omega))
    rw [hT] at Hc Hd
    have Hsub : F⊆hit G T \ pencil G p := by
      intro M hM
      exact mem_sdiff.mpr ⟨mem_hit.mpr ⟨S.sub hM,hTF M hM⟩,fun h => hnof M hM (mem_filter.mp h).2⟩
    have H := card_le_card Hsub
    have J := card_sdiff_add_card_inter (hit G T) (pencil G p)
    have K := S.count
    omega
  have eqk : k=l := by
    by_contra hn
    obtain ⟨x,hx⟩ := rows_meet B w q C j i
    rw [hj,hi] at hx
    obtain ⟨hxt,hxa⟩ := mem_inter.mp hx
    have hxT := (mem_insert.mp hxt).resolve_left (fun e => by
      have hxz : x≠z := fun e' => hpz (e.symm.trans e')
      exact hpA (e ▸ (mem_insert.mp hxa).resolve_left hxz))
    have hxA : x∈A := (mem_insert.mp hxa).resolve_left (fun e => hzT (e ▸ hxT))
    have hI := intersection_pin (S.plane.proper.2 k hk l hl hn) hpk hpl
    have hm := mem_inter.mpr ⟨hTk hxT,hAl hxA⟩
    rw [hI,mem_singleton] at hm
    exact hpA (hm ▸ hxA)
  have hTl : T⊆A := by
    intro x hx
    have hh : x∈l := eqk ▸ hTk hx
    rw [he] at hh
    exact (mem_insert.mp hh).resolve_left (fun e => hpT (e ▸ hx))
  have eqT : T=A := eq_of_subset_of_card_le hTl (by omega)
  exact ⟨j,hj.trans (by rw [eqT,he])⟩

end Specials
#print axioms Specials.outside_on_erase
#print axioms Specials.special_rows
