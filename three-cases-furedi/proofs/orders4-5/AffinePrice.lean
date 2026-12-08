import Specials

open Finset BigOperators
namespace AffinePrice
open CompletionCounts PlaneHits RepeatIncidence LinearSeed ActiveSeed Specials

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def direction (G : Finset (Finset J)) (l : Finset J) (d : J) := (pencil G d).erase l
def ordinary (G : Finset (Finset J)) (p : J) := G.filter (p∉·)

theorem direction_deficit {q : ℕ} {V l A : Finset J} {p : J} {G F : Finset (Finset J)}
    (P : Plane V q G) (hl : l∈G) (hAl : A⊆l) (hpl : p∈l) (hpA : p∉A)
    (hFE : ∀ k∈F,k=l ∨ p∉k) (hFG : F⊆G) (hFn : q*q≤F.card+1)
    (R : Finset J) (hR : ∀ k∈F,∃ x∈R,x∈k) :
    q*(A\R).card ≤ (R∩(V\l)).card*(A\R).card+2 := by
  classical
  let O := ordinary G p
  let T := A\R
  let C := R∩(V\l)
  have hpV := (P.proper.1 l hl).1 hpl
  have hO : O=G\pencil G p := by ext k; simp [O,ordinary,pencil,mem_sdiff]; tauto
  have hpG : pencil G p⊆G := fun k hk => (mem_filter.mp hk).1
  have hOc : O.card=q*q := by
    rw [hO,card_sdiff_of_subset hpG,P.pencil_card hpV,P.full,P.points]
    omega
  have hFO : F.erase l⊆O := by
    intro k hk
    obtain ⟨hd,hk⟩ := mem_erase.mp hk
    exact mem_filter.mpr ⟨hFG hk,(hFE k hk).resolve_left hd⟩
  have hO' : (O\F).card≤2 := by
    have H := card_le_card (show O\F⊆O\F.erase l from
      fun k hk => mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun h => (mem_sdiff.mp hk).2 (erase_subset _ _ h)⟩)
    rw [card_sdiff_of_subset hFO,hOc] at H
    have h : F.card≤(F.erase l).card+1 := by
      by_cases h : l∈F
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega
    omega
  have hd : ∀ d∈T, direction G l d ⊆ O := by
    intro d hd k hk
    obtain ⟨hne,hk'⟩ := mem_erase.mp hk
    have hx := mem_filter.mp hk'
    have hl' := hAl (mem_sdiff.mp hd).1
    refine mem_filter.mpr ⟨hx.1,?_⟩
    intro hp
    have H := intersection_pin (P.proper.2 k hx.1 l hl hne) hp hpl
    have hh := mem_inter.mpr ⟨hx.2,hl'⟩
    rw [H,mem_singleton] at hh
    exact hpA (hh ▸ (mem_sdiff.mp hd).1)
  have hdc : ∀ d∈T,(direction G l d).card=q := by
    intro d hd'
    have hdl := hAl (mem_sdiff.mp hd').1
    unfold direction
    have hmem : l∈pencil G d := mem_filter.mpr ⟨hl,hdl⟩
    rw [card_erase_of_mem hmem,P.pencil_card ((P.proper.1 l hl).1 hdl)]
    omega
  have hdis : (T:Set J).PairwiseDisjoint (fun d => direction G l d \ F) := by
    intro d hd' e he' hne
    change Disjoint (direction G l d \ F) (direction G l e \ F)
    rw [disjoint_left]
    intro k hk hj
    have hkd := mem_erase.mp (mem_sdiff.mp hk).1
    have hke := mem_erase.mp (mem_sdiff.mp hj).1
    have H := intersection_pin
      (P.proper.2 k (mem_filter.mp hkd.2).1 l hl hkd.1)
      (mem_filter.mp hkd.2).2 (hAl (mem_sdiff.mp hd').1)
    have hm := mem_inter.mpr ⟨(mem_filter.mp hke.2).2,hAl (mem_sdiff.mp he').1⟩
    rw [H,mem_singleton] at hm
    exact hne hm.symm
  have hmissing : (∑ d∈T,(direction G l d\F).card)≤2 := by
    have H : T.biUnion (fun d => direction G l d\F)⊆O\F := by
      intro k hk
      obtain ⟨d,ht,hm⟩ := mem_biUnion.mp hk
      exact mem_sdiff.mpr ⟨hd d ht (mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2⟩
    have K := (card_le_card H).trans hO'
    rwa [card_biUnion hdis] at K
  have hhit : ∀ d∈T,(direction G l d∩F).card≤C.card := by
    intro d hd'
    let M := direction G l d∩F
    have hC : M.biUnion (fun k => k∩C)⊆C := by
      intro x hx
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hk).2
    have hne : ∀ k∈M,(k∩C).Nonempty := by
      intro k hk
      obtain ⟨hkD,hkF⟩ := mem_inter.mp hk
      have e := mem_erase.mp hkD
      have kG := (mem_filter.mp e.2).1
      obtain ⟨x,hxR,hxk⟩ := hR k hkF
      have hxV := (P.proper.1 k kG).1 hxk
      have hxl : x∉l := by
        intro hxl
        have H := intersection_pin (P.proper.2 k kG l hl e.1) (mem_filter.mp e.2).2 (hAl (mem_sdiff.mp hd').1)
        have hh := mem_inter.mpr ⟨hxk,hxl⟩
        rw [H,mem_singleton] at hh
        exact (mem_sdiff.mp hd').2 (hh ▸ hxR)
      exact ⟨x,mem_inter.mpr ⟨hxk,mem_inter.mpr ⟨hxR,mem_sdiff.mpr ⟨hxV,hxl⟩⟩⟩⟩
    have HD : (M:Set (Finset J)).PairwiseDisjoint (fun k => k∩C) := by
      intro k hk m hm hne'
      change Disjoint (k∩C) (m∩C)
      rw [disjoint_left]
      intro x hx hx'
      have ek := mem_erase.mp (mem_inter.mp hk).1
      have em := mem_erase.mp (mem_inter.mp hm).1
      have H := intersection_pin (P.proper.2 k (mem_filter.mp ek.2).1 m (mem_filter.mp em.2).1 hne')
        (mem_filter.mp ek.2).2 (mem_filter.mp em.2).2
      have hv := mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp hx').1⟩
      rw [H,mem_singleton] at hv
      exact (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hx).2).2).2 (hv ▸ hAl (mem_sdiff.mp hd').1)
    have hc' := card_le_card hC
    rw [card_biUnion HD] at hc'
    have HM : M.card ≤ ∑ k∈M,(k∩C).card := by
      simpa using (sum_le_sum (s:=M) (f:=fun _ => 1) (g:=fun k => (k∩C).card) (fun k hk => card_pos.mpr (hne k hk))) 
    exact HM.trans hc'
  have hpoint : ∀ d∈T, q≤(direction G l d\F).card+C.card := by
    intro d hd'
    have H := card_sdiff_add_card_inter (direction G l d) F
    rw [hdc d hd'] at H
    have := hhit d hd'
    omega
  have H := sum_le_sum hpoint
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at H
  change q*T.card≤C.card*T.card+2
  calc
    _ = T.card*q := Nat.mul_comm _ _
    _ ≤ (∑ d∈T,(direction G l d\F).card)+T.card*C.card := H
    _ ≤ C.card*T.card+2 := by rw [Nat.mul_comm C.card T.card]; omega

end AffinePrice
#print axioms AffinePrice.direction_deficit

namespace AffinePrice
open CompletionCounts PlaneHits RepeatIncidence LinearSeed ActiveSeed Specials
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem price_from_deficit (q a s c : ℤ) (hq : 4≤q) (ha : 0≤a) (hs : 0≤s)
    (hc : 0≤c) (hsl : s≤q) (hsum : q+1≤a+s+c)
    (hzero : s=0 → a=2) (hD : q*(q-s)≤c*(q-s)+2) :
    q*(2*q+1) ≤ q*a+2*q*s+(2*q-1)*c := by
  apply CompletionPrice.split_price q a s c hq ha hc
  have HD : (q-c)*(q-s)≤2 := by nlinarith only [hD]
  by_cases h0 : s=0
  · left
    refine ⟨hzero h0,h0,?_⟩
    by_contra! h
    have H := mul_le_mul_of_nonneg_right (show 1≤q-c by omega) (show 0≤q-s by omega)
    rw [one_mul] at H
    omega
  right
  by_cases h1 : s=q
  · exact Or.inl ⟨h1,by omega⟩
  right
  by_cases h : q≤c
  · exact Or.inl ⟨by omega,h⟩
  right
  have HB : q-s≤2 := by
    have H := mul_le_mul_of_nonneg_right (show 1≤q-c by omega) (show 0≤q-s by omega)
    rw [one_mul] at H
    omega
  rcases (show s=q-1 ∨ s=q-2 by omega) with H|H
  · left
    refine ⟨H,?_⟩
    rw [show q-s=1 by omega,mul_one] at HD
    omega
  · right
    refine ⟨H,?_⟩
    rw [show q-s=2 by omega] at HD
    omega

def price (q : ℕ) (U A E : Finset J) (j : J) : ℚ :=
  (if j∈U then (q:ℚ) else 0)+(if j∈A then 2*(q:ℚ) else 0)+
    (if j∈E then 2*(q:ℚ)-1 else 0)

theorem price_sum (q : ℕ) (U A E R : Finset J) :
    (∑ j∈R, price q U A E j) =
      (q:ℚ)*((R∩U).card:ℚ)+2*(q:ℚ)*((R∩A).card:ℚ)+(2*(q:ℚ)-1)*((R∩E).card:ℚ) := by
  unfold price
  simp [sum_add_distrib,nsmul_eq_mul,mul_comm] <;> ring

theorem split_parts {z p : J} {A V l : Finset J}
    (hvz : V=(univ:Finset J).erase z) (hpV : p∈V)
    (he : l=insert p A) (hpA : p∉A) (hAl : A⊆V) :
    ∀ R : Finset J, (R∩{p,z}).card+(R∩A).card+(R∩(V\l)).card=R.card := by
  have hpz : p≠z := by simpa [hvz] using hpV
  have hzA : z∉A := by
    intro H
    have := hAl H
    simpa [hvz] using this
  intro R
  have d1 : Disjoint (R∩{p,z}) (R∩A) := by
    rw [disjoint_left]
    intro t ht ht'
    rcases mem_insert.mp (mem_inter.mp ht).2 with rfl|e
    · exact hpA (mem_inter.mp ht').2
    · rw [mem_singleton] at e
      exact hzA (e ▸ (mem_inter.mp ht').2)
  have d2 : Disjoint ((R∩{p,z})∪(R∩A)) (R∩(V\l)) := by
    rw [disjoint_left]
    intro t ht ht'
    have hv := mem_sdiff.mp (mem_inter.mp ht').2
    rcases mem_union.mp ht with h|h
    · rcases mem_insert.mp (mem_inter.mp h).2 with rfl|e
      · exact hv.2 (he.symm ▸ mem_insert_self _ _)
      · rw [mem_singleton] at e
        exact ((mem_erase.mp (hvz ▸ hv.1)).1 e)
    · exact hv.2 (he.symm ▸ mem_insert_of_mem ((mem_inter.mp h).2))
  have H : (R∩{p,z})∪(R∩A)∪(R∩(V\l))=R := by
    ext t
    simp only [mem_union,mem_inter,mem_insert,mem_singleton,mem_sdiff]
    constructor
    · rintro ((h|h)|h) <;> exact h.1
    · intro h
      by_cases hz : t=z
      · exact Or.inl (Or.inl ⟨h,Or.inr hz⟩)
      by_cases htp : t=p
      · exact Or.inl (Or.inl ⟨h,Or.inl htp⟩)
      by_cases ha : t∈A
      · exact Or.inl (Or.inr ⟨h,ha⟩)
      · right
        exact ⟨h,by simp [hvz,hz],by simp [he,htp,ha]⟩
  rw [←card_union_of_disjoint d1,←card_union_of_disjoint d2,H]

theorem bound_active {q : ℕ} (hq : 4≤q) {B : J → Finset X} {V : Finset J}
    {G F : Finset (Finset J)} (S : Seed q B V G F) {w : X → ℚ} (C : Config q B w)
    (hJ : Fintype.card J=q*q+q+2) : (∑ i,w i)≤target q := by
  obtain ⟨z,p,A,l,hvz,hpV,hA,hpA,he,hl,⟨i,hi⟩,⟨j,hj⟩,hF⟩ := special_rows hq S C hJ
  let U : Finset J := {p,z}
  let E := V\l
  have hpz : p≠z := by simpa [hvz] using hpV
  have hAl : A⊆l := he.symm ▸ subset_insert _ _
  have hAlV := hAl.trans (S.plane.proper.1 l hl).1
  have hE : E.card=q*q := by
    rw [show E=V\l from rfl,card_sdiff_of_subset (S.plane.proper.1 l hl).1,
      S.plane.points,(S.plane.proper.1 l hl).2]
    omega
  have hU : U.card=2 := by simp [U,hpz]
  have total : (∑ t,price q U A E t)=target q := by
    rw [price_sum,univ_inter,univ_inter,univ_inter,hE,hU,hA]
    push_cast
    unfold target cap
    ring
  have hcover : ∀ x, cap q≤∑ t∈row B x,price q U A E t := by
    intro x
    let R := row B x
    let a := (R∩U).card
    let s := (R∩A).card
    let c := (R∩E).card
    have hs : s≤q := (card_le_card inter_subset_right).trans_eq hA
    have ht : (A\R).card=q-s := by
      have X := card_sdiff_add_card_inter A R
      rw [inter_comm,hA] at X
      change (A\R).card+s=q at X
      omega
    have hd := direction_deficit S.plane hl hAl (he.symm ▸ mem_insert_self _ _) hpA
      hF S.sub S.count R (fun k hm => S.meets C x hm)
    rw [ht] at hd
    change q*(q-s)≤c*(q-s)+2 at hd
    have ha : s=0 → a=2 := by
      intro H
      have zR : z∈R := by
        obtain ⟨t,ht⟩ := rows_meet B w q C x i
        rw [hi] at ht
        rcases mem_insert.mp (mem_inter.mp ht).2 with rfl|ht'
        · exact (mem_inter.mp ht).1
        · have K : 0<s := card_pos.mpr ⟨t,mem_inter.mpr ⟨(mem_inter.mp ht).1,ht'⟩⟩
          omega
      have pR : p∈R := by
        obtain ⟨t,ht⟩ := rows_meet B w q C x j
        rw [hj,he] at ht
        rcases mem_insert.mp (mem_inter.mp ht).2 with rfl|ht'
        · exact (mem_inter.mp ht).1
        · have K : 0<s := card_pos.mpr ⟨t,mem_inter.mpr ⟨(mem_inter.mp ht).1,ht'⟩⟩
          omega
      change (R∩U).card=2
      rw [inter_eq_right.mpr (insert_subset pR (singleton_subset_iff.mpr zR)),hU]
    have HP := split_parts hvz hpV he hpA hAlV R
    change a+s+c=R.card at HP
    have capR := min_row (by omega) C x
    change q+1≤R.card at capR
    have hqZ : (4:ℤ)≤q := by exact_mod_cast hq
    have hsZ : (s:ℤ)≤q := by exact_mod_cast hs
    have hsum : (q:ℤ)+1 ≤ (a:ℤ)+s+c := by omega
    have haZ : (s:ℤ)=0 → (a:ℤ)=2 := by
      intro h
      exact_mod_cast ha (by exact_mod_cast h)
    have hdZ : (q:ℤ)*((q:ℤ)-s) ≤ (c:ℤ)*((q:ℤ)-s)+2 := by
      exact_mod_cast hd
    have H := price_from_deficit (q:ℤ) a s c hqZ (by omega) (by omega) (by omega) hsZ hsum haZ hdZ
    rw [price_sum]
    change cap q≤(q:ℚ)*a+2*(q:ℚ)*s+(2*(q:ℚ)-1)*c
    unfold cap
    exact_mod_cast H
  have hn : ∀ t, 0≤price q U A E t := by
    intro t
    have hqR : (4:ℚ)≤q := by exact_mod_cast hq
    unfold price
    split <;> split <;> split <;> linarith
  have H := CompletionPrice.dual_mass B w (price q U A E) (cap q) (cap q)
    (fun i => (C.positives i).le) hn C.capacity hcover
  rw [total] at H
  have qp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have ht : 0<cap q := by unfold cap; positivity
  exact le_of_mul_le_mul_left H ht

end AffinePrice
#print axioms AffinePrice.price_from_deficit
#print axioms AffinePrice.bound_active
