import CompletionFit
open Finset BigOperators
namespace LineHits
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

/-- Count distinct lines after pre-paying for a base family of lines. -/
theorem union_budget (F : P → Finset L) (S : Finset P) (D : Finset L) (k : ℕ)
    (h : ∀ p∈S, ((F p)\D).card≤k) :
    (D ∪ S.biUnion F).card ≤ D.card+S.card*k := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hs := ih (fun x hx => h x (mem_insert_of_mem hx))
    have hp := h p (mem_insert_self _ _)
    have e : D ∪ (insert p S).biUnion F = (D ∪ S.biUnion F) ∪ (F p\D) := by
      ext x
      simp only [mem_union,mem_biUnion,mem_insert,mem_sdiff]
      constructor
      · rintro (hd|⟨y,(rfl|hy),hx⟩)
        · exact Or.inl (Or.inl hd)
        · by_cases hd : x∈D
          · exact Or.inl (Or.inl hd)
          · exact Or.inr ⟨hx,hd⟩
        · exact Or.inl (Or.inr ⟨y,hy,hx⟩)
      · rintro ((hd|⟨y,hy,hx⟩)|⟨hp',_⟩)
        · exact Or.inl hd
        · exact Or.inr ⟨y,Or.inr hy,hx⟩
        · exact Or.inr ⟨p,Or.inl rfl,hp'⟩
    rw [e,card_insert_of_notMem hn,Nat.add_mul,one_mul]
    exact (card_union_le _ _).trans (by omega)

theorem point_bound (F : P → Finset L) (q : ℕ) (S : Finset P)
    (hS : S.Nonempty) (hsize : ∀ p∈S,(F p).card≤q+1)
    (hmeet : ∀ p∈S,∀ z∈S,p≠z → (F p ∩ F z).Nonempty) :
    (S.biUnion F).card≤S.card*q+1 := by
  obtain ⟨z,hz⟩ := hS
  let R := S.erase z
  have hR : ∀ p∈R, ((F p)\F z).card≤q := by
    intro p hp
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    have hc := card_pos.mpr (hmeet p hm z hz hne)
    have hd := card_sdiff_add_card_inter (F p) (F z)
    have hh := hsize p hm
    omega
  have H := union_budget F R (F z) q hR
  have T : S.biUnion F = F z ∪ R.biUnion F := by
    rw [← biUnion_insert,insert_erase hz]
  rw [T]
  refine H.trans ?_
  have hs := hsize z hz
  have hr : R.card+1=S.card := by
    change (S.erase z).card+1=S.card
    rw [card_erase_of_mem hz]
    have := card_pos.mpr (show S.Nonempty from ⟨z,hz⟩)
    omega
  rw [←hr,Nat.add_mul,one_mul]
  omega

/-- A nonconcurrent triple of pencils spends three incidences at its base
and at least two more on each subsequent pencil. -/
theorem triple_bound (F : P → Finset L) (q : ℕ) (S : Finset P)
    (hq : 1≤q) (a b c : P) (ha : a∈S) (hb : b∈S) (hc : c∈S)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hsize : ∀ p∈S,(F p).card≤q+1)
    (hmeet : ∀ p∈S,∀ z∈S,p≠z → (F p ∩ F z).Nonempty)
    (htr : (F a ∩ F b ∩ F c).card=0) :
    (S.biUnion F).card≤3*q+(S.card-3)*(q-1) := by
  let D := F a ∪ F b ∪ F c
  let R := S \ {a,b,c}
  have Hbase : D.card≤3*q := by
    have h1 := card_pos.mpr (hmeet a ha b hb hab)
    obtain ⟨l,hl⟩ := hmeet a ha c hc hac
    obtain ⟨k,hk⟩ := hmeet b hb c hc hbc
    have he : l≠k := by
      intro e
      have ht : l∈F a ∩ F b ∩ F c :=
        mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hl).1,e ▸ (mem_inter.mp hk).1⟩,(mem_inter.mp hl).2⟩
      have H := card_pos.mpr ⟨l,ht⟩
      omega
    have HI : {l,k}⊆(F a ∪ F b) ∩ F c := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hl).1,(mem_inter.mp hl).2⟩
      · exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hk).1,(mem_inter.mp hk).2⟩
    have h2 := card_le_card HI
    simp [he] at h2
    have ha' := hsize a ha
    have hb' := hsize b hb
    have hc' := hsize c hc
    have H := card_inter_add_card_union (F a) (F b)
    have J := card_inter_add_card_union (F a ∪ F b) (F c)
    change (F a ∪ F b ∪ F c).card≤3*q
    omega
  have HR : ∀ p∈R, ((F p)\D).card≤q-1 := by
    intro p hp
    have h := (mem_sdiff.mp hp).1
    have hn := (mem_sdiff.mp hp).2
    simp only [mem_insert,mem_singleton,not_or] at hn
    obtain ⟨l,hl⟩ := hmeet p h a ha hn.1
    obtain ⟨k,hk⟩ := hmeet p h b hb hn.2.1
    obtain ⟨j,hj⟩ := hmeet p h c hc hn.2.2
    have X : (F p∩D).card≥2 := by
      have H : ∀ u∈F p∩D,∀ v∈F p∩D,u≠v → (F p∩D).card≥2 := by
        intro u hu v hv huv
        have hh := card_le_card (show {u,v}⊆F p∩D from insert_subset hu (singleton_subset_iff.mpr hv))
        simpa [huv] using hh
      have hL : l∈F p∩D := mem_inter.mpr ⟨(mem_inter.mp hl).1,mem_union_left _ (mem_union_left _ (mem_inter.mp hl).2)⟩
      have hK : k∈F p∩D := mem_inter.mpr ⟨(mem_inter.mp hk).1,mem_union_left _ (mem_union_right _ (mem_inter.mp hk).2)⟩
      have hJ : j∈F p∩D := mem_inter.mpr ⟨(mem_inter.mp hj).1,mem_union_right _ (mem_inter.mp hj).2⟩
      by_cases e : l=k
      · by_cases e' : l=j
        · have ht : l∈F a∩F b∩F c := mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hl).2,e ▸ (mem_inter.mp hk).2⟩,e' ▸ (mem_inter.mp hj).2⟩
          have H' := card_pos.mpr ⟨l,ht⟩
          omega
        · exact H l hL j hJ e'
      · exact H l hL k hK e
    have Hd := card_sdiff_add_card_inter (F p) D
    have Hp := hsize p h
    omega
  have H := union_budget F R D (q-1) HR
  have HS : S.biUnion F ⊆ D ∪ R.biUnion F := by
    intro l hl
    obtain ⟨p,hp,hl⟩ := mem_biUnion.mp hl
    by_cases Hm : p∈({a,b,c}:Finset P)
    · simp only [mem_insert,mem_singleton] at Hm
      rcases Hm with rfl|rfl|rfl
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hl))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hl))
      · exact mem_union_left _ (mem_union_right _ hl)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,Hm⟩,hl⟩)
  have hp : ({a,b,c}:Finset P)⊆S := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have Hcard : R.card=S.card-3 := by
    rw [show R=S\{a,b,c} from rfl,card_sdiff_of_subset hp]
    simp [hab,hac,hbc]
  exact ((card_le_card HS).trans H).trans
    (by simpa only [Hcard] using Nat.add_le_add_right Hbase (R.card * (q-1)))

end LineHits
#print axioms LineHits.union_budget
#print axioms LineHits.point_bound
#print axioms LineHits.triple_bound
