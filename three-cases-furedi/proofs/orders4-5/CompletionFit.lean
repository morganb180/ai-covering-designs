import CompletionStep
import ReconstructionPlane

open Finset BigOperators
namespace CompletionCounts
variable {P : Type*} [DecidableEq P]

def pencil (F : Finset (Finset P)) (x : P) := F.filter (x ∈ ·)
def petals (F : Finset (Finset P)) (x : P) := (pencil F x).biUnion (fun l => l.erase x)

theorem pencil_facts (W : Finset P) (q : ℕ) (F : Finset (Finset P))
    (hp : Partial W q F) (x : P) :
    petals F x ⊆ W ∧ x ∉ petals F x ∧ (petals F x).card = deg F x * q := by
  have hdj : (pencil F x : Set (Finset P)).PairwiseDisjoint (fun l => l.erase x) := by
    intro l hl k hk hne
    have hl' := mem_filter.mp (show l ∈ pencil F x from hl)
    have hk' := mem_filter.mp (show k ∈ pencil F x from hk)
    change Disjoint (l.erase x) (k.erase x)
    rw [disjoint_left]
    intro p hpl hpk
    have H := intersection_pin (hp.2 l hl'.1 k hk'.1 hne) hl'.2 hk'.2
    have H' := mem_inter.mpr ⟨(mem_erase.mp hpl).2,(mem_erase.mp hpk).2⟩
    rw [H,mem_singleton] at H'
    exact (mem_erase.mp hpl).1 H'
  refine ⟨?_,by simp [petals],?_⟩
  · intro p hm
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp hm
    exact (hp.1 l (mem_filter.mp hl).1).1 (mem_erase.mp h).2
  · rw [petals,card_biUnion hdj]
    trans ∑ _l ∈ pencil F x, q
    · apply sum_congr rfl
      intro l hl
      have h := mem_filter.mp (show l∈pencil F x from hl)
      rw [card_erase_of_mem h.2,(hp.1 l h.1).2]
      omega
    · simp [pencil,deg]

theorem full_pencil (W : Finset P) (q : ℕ) (F : Finset (Finset P))
    (hp : Partial W q F) (x : P) (hx : x∈W) (hd : deg F x=q+1) :
    ∃ V ⊆ W, V.card=q*q+q+1 ∧ Partial V q F := by
  let V := insert x (petals F x)
  obtain ⟨hW,hxD,hDc⟩ := pencil_facts W q F hp x
  have hVW : V ⊆ W := insert_subset hx hW
  have hVc : V.card=q*q+q+1 := by
    rw [show V=insert x (petals F x) from rfl,card_insert_of_notMem hxD,hDc,hd]
    ring
  refine ⟨V,hVW,hVc,?_,hp.2⟩
  intro l hl
  refine ⟨?_,(hp.1 l hl).2⟩
  by_cases hxl : x∈l
  · intro p hpl
    by_cases e : p=x
    · exact e ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨hl,hxl⟩,mem_erase.mpr ⟨e,hpl⟩⟩)
  · let A := pencil F x
    let D := A.biUnion (fun k => l∩k)
    have hs : D⊆l := fun p hm => by
      obtain ⟨k,hk,hm⟩ := mem_biUnion.mp hm
      exact (mem_inter.mp hm).1
    have hdisj : (A:Set (Finset P)).PairwiseDisjoint (fun k => l∩k) := by
      intro j hj k hk hn
      change Disjoint (l∩j) (l∩k)
      rw [disjoint_left]
      intro p hp' hp''
      have hj' := mem_filter.mp (show j∈A from hj)
      have hk' := mem_filter.mp (show k∈A from hk)
      have H := intersection_pin (hp.2 j hj'.1 k hk'.1 hn) hj'.2 hk'.2
      have Hm := mem_inter.mpr ⟨(mem_inter.mp hp').2,(mem_inter.mp hp'').2⟩
      rw [H,mem_singleton] at Hm
      exact hxl (Hm ▸ (mem_inter.mp hp').1)
    have hDc' : D.card=q+1 := by
      rw [show D=A.biUnion (fun k => l∩k) from rfl,card_biUnion hdisj]
      trans ∑ _k ∈ A, 1
      · apply sum_congr rfl
        intro k hk
        have h := mem_filter.mp (show k∈A from hk)
        exact hp.2 l hl k h.1 (fun e => hxl (e ▸ h.2))
      · rw [sum_const,nsmul_eq_mul,mul_one]
        exact hd
    have eq := eq_of_subset_of_card_le hs (by rw [hDc',(hp.1 l hl).2])
    intro p hpl
    obtain ⟨k,hk,hm⟩ := mem_biUnion.mp (show p∈D from eq.symm ▸ hpl)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,hk,mem_erase.mpr
      ⟨fun e => hxl (e ▸ hpl),(mem_inter.mp hm).2⟩⟩)

theorem fit_seed (W : Finset P) (q : ℕ) (hq : 2≤q) (F : Finset (Finset P))
    (hW : W.card=q*q+q+2) (hp : Partial W q F)
    (hm : F.card=q*q ∨ F.card+1=q*q) :
    ∃ V⊆W, V.card=q*q+q+1 ∧ Partial V q F := by
  classical
  by_cases hh : ∃ x∈W, deg F x=q+1
  · obtain ⟨x,hx,hd⟩ := hh
    exact full_pencil W q F hp x hx hd
  push Not at hh
  let U := F.biUnion id
  have hUW : U⊆W := by
    intro p h
    obtain ⟨l,hl,hpl⟩ := mem_biUnion.mp h
    exact (hp.1 l hl).1 hpl
  have hmax : ∀ x∈W, deg F x≤q := by
    intro x hx
    obtain ⟨hs,hn,hc⟩ := pencil_facts W q F hp x
    have hb := card_le_card (insert_subset hx hs)
    rw [card_insert_of_notMem hn,hc,hW] at hb
    by_contra! H
    have hmore : q+2 ≤ deg F x := by have := hh x hx; omega
    have X := Nat.mul_le_mul_right q hmore
    nlinarith
  have hsmall : ∀ p∈U, q-1 ≤ deg F p := by
    intro p hp'
    obtain ⟨l,hl,hpl⟩ := mem_biUnion.mp hp'
    have hline := line_degree F q (fun l hl => (hp.1 l hl).2) hp.2 l hl
    have hj : ∀ x∈l, (0:ℤ) ≤ (q:ℤ)-deg F x := by
      intro x hx
      have := hmax x ((hp.1 l hl).1 hx)
      omega
    have ha := single_le_sum (f:=fun x => (q:ℤ)-deg F x) hj hpl
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,(hp.1 l hl).2,hline] at ha
    push_cast at ha
    have T : (q:ℤ)-deg F p ≤ 1 := by
      rcases hm with hm|hm
      · have hb : (F.card:ℤ)=(q:ℤ)*q := by exact_mod_cast hm
        nlinarith only [ha,hb]
      · have hb : (F.card:ℤ)+1=(q:ℤ)*q := by exact_mod_cast hm
        nlinarith only [ha,hb]
    omega
  have hU : ∀ l∈F, l⊆U := fun l hl p hx => mem_biUnion.mpr ⟨l,hl,hx⟩
  have A := sum_degree U F hU (q+1) (fun l hl => (hp.1 l hl).2)
  have B := sum_square U F hU q (fun l hl => (hp.1 l hl).2) hp.2
  have E : ∀ x∈U, (q:ℤ)*((q:ℤ)-1) =
      (2*(q:ℤ)-1)*deg F x-(deg F x:ℤ)^2 := by
    intro x hx
    have H := hsmall x hx
    have J := hmax x (hUW hx)
    rcases (show deg F x=q-1 ∨ deg F x=q by omega) with h|h
    · have hh : (deg F x:ℤ)=(q:ℤ)-1 := by omega
      rw [hh]; ring
    · rw [h]; ring
  have T := sum_congr rfl E
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib,← mul_sum,A,B] at T
  push_cast at T
  have TI : (U.card:ℤ)*((q:ℤ)*((q:ℤ)-1)) =
      ((q:ℤ)*q+q)*((q:ℤ)*((q:ℤ)-1)) := by
    have M : (F.card:ℤ)=(q:ℤ)*q ∨ (F.card:ℤ)=(q:ℤ)*q-1 := by
      rcases hm with h|h
      · left; exact_mod_cast h
      · right; have h' : (F.card:ℤ)+1=(q:ℤ)*q := by exact_mod_cast h
        omega
    rcases M with h|h <;> rw [h] at T <;> (refine T.trans ?_; ring)
  have hUc : U.card=q*q+q := by
    have qpos : (0:ℤ)<q := by omega
    have qmpos : (0:ℤ)<(q:ℤ)-1 := by omega
    have h := mul_right_cancel₀ (ne_of_gt (mul_pos qpos qmpos)) TI
    exact_mod_cast h
  have hss : U.card<W.card := by omega
  obtain ⟨z,hzW,hzU⟩ := exists_mem_notMem_of_card_lt_card hss
  refine ⟨insert z U,insert_subset hzW hUW,?_,?_,hp.2⟩
  · rw [card_insert_of_notMem hzU,hUc]
  · exact fun l hl => ⟨(hU l hl).trans (subset_insert _ _),(hp.1 l hl).2⟩

end CompletionCounts
#print axioms CompletionCounts.fit_seed

namespace CompletionCounts
variable {P : Type*} [DecidableEq P]

theorem complete_seed (W : Finset P) (q : ℕ) (hq : 2≤q) (F : Finset (Finset P))
    (hW : W.card=q*q+q+2) (hp : Partial W q F)
    (hm : F.card=q*q ∨ (F.card+1=q*q ∧ (q+2)%2=1)) :
    ∃ V⊆W, V.card=q*q+q+1 ∧ ∃ G, F⊆G ∧ Partial V q G ∧ G.card=V.card := by
  obtain ⟨V,hV,hVc,hp'⟩ := fit_seed W q hq F hW hp (hm.imp id And.left)
  have hM : q*q-1 ≤ F.card ∧ F.card≤q*q := by
    rcases hm with h|⟨h,_⟩ <;> omega
  have hq4 : 4≤q*q := Nat.mul_le_mul hq hq
  obtain ⟨G,hfg,hg,hgc⟩ := complete_fixed V q hq hVc F hp'
      (card_pos.mp (by omega)) (by omega) (by rcases hm with h|⟨h,k⟩ <;> omega)
  exact ⟨V,hV,hVc,G,hfg,hg,hgc⟩

variable {P : Type} [DecidableEq P]

abbrev points {P : Type} [DecidableEq P] (V : Finset P) := {p // p ∈ V}
abbrev lines {P : Type} [DecidableEq P] (G : Finset (Finset P)) := {l // l ∈ G}

def internalLine {V : Finset P} {G : Finset (Finset P)} {q : ℕ}
    (hg : Partial V q G) (l : lines G) : Finset (points V) :=
  l.val.attach.map ⟨fun (p : {p : P // p ∈ l.val}) => ⟨p.val,(hg.1 l.val l.property).1 p.property⟩,
    fun a b H => Subtype.ext (congrArg (fun z : points V => z.val) H)⟩

theorem internal_size {V : Finset P} {G : Finset (Finset P)} {q : ℕ}
    (hg : Partial V q G) (l : lines G) : (internalLine hg l).card=q+1 := by
  simpa [internalLine] using (hg.1 l.val l.property).2

theorem internal_mem {V : Finset P} {G : Finset (Finset P)} {q : ℕ}
    (hg : Partial V q G) (l : lines G) (p : points V) :
    p∈internalLine hg l ↔ p.val∈l.val := by
  simp only [internalLine,mem_map,mem_attach,true_and]
  constructor
  · rintro ⟨a,h⟩
    have H : a.val=p.val := congrArg (fun z : points V => z.val) h
    exact H ▸ a.property
  · intro h
    exact ⟨⟨p.val,h⟩,Subtype.ext rfl⟩

theorem internal_inter {V : Finset P} {G : Finset (Finset P)} {q : ℕ}
    (hg : Partial V q G) (l k : lines G) (h : l≠k) :
    (internalLine hg l ∩ internalLine hg k).card=1 := by
  have H := hg.2 l.val l.property k.val k.property (fun e => h (Subtype.ext e))
  obtain ⟨p,hp⟩ := card_eq_one.mp H
  obtain ⟨hpl,hpk⟩ := mem_inter.mp (show p∈l.val∩k.val by simp [hp])
  let z : points V := ⟨p,(hg.1 l.val l.property).1 hpl⟩
  apply card_eq_one.mpr
  refine ⟨z,?_⟩
  ext x
  rw [mem_inter,internal_mem,internal_mem,mem_singleton]
  constructor
  · intro h'
    have H' := mem_inter.mpr h'
    rw [hp,mem_singleton] at H'
    exact Subtype.ext H'
  · rintro rfl
    exact ⟨hpl,hpk⟩

/-- The completed system satisfies the standard projective plane typeclass. -/
noncomputable def canonicalPlane {V : Finset P} {G : Finset (Finset P)} {q : ℕ}
    (hq : 2≤q) (hV : V.card=q*q+q+1) (hg : Partial V q G) (hc : G.card=V.card) :
    @Configuration.ProjectivePlane (points V) (lines G)
      (ReconstructionPlane.incidence (internalLine hg)) :=
  ReconstructionPlane.recoveredPlane (internalLine hg) q hq
    (by simpa using hc.trans hV) (by simpa using hV) (internal_size hg) (internal_inter hg)

end CompletionCounts
#print axioms CompletionCounts.complete_seed
#print axioms CompletionCounts.canonicalPlane
