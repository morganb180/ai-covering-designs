import CompletionCounts
open Finset BigOperators
namespace CompletionCounts
variable {P : Type*} [DecidableEq P]

theorem intersection_pin {l k : Finset P} {x : P}
    (h : (l∩k).card=1) (hl : x∈l) (hk : x∈k) :
    l∩k = {x} := by
  apply eq_of_subset_of_card_le (show {x} ⊆ l∩k from singleton_subset_iff.mpr (mem_inter.mpr ⟨hl,hk⟩))
    (by simp [h]) |>.symm

def Partial (V : Finset P) (q : ℕ) (F : Finset (Finset P)) : Prop :=
  (∀ l ∈ F, l ⊆ V ∧ l.card=q+1) ∧
  (∀ l ∈ F, ∀ k ∈ F, l≠k → (l∩k).card=1)

theorem find_deficit (V : Finset P) (F : Finset (Finset P))
    (q : ℕ) (hv : V.card = q*q+q+1) (hp : Partial V q F)
    (hf : F.Nonempty)
    (hpos : 0 < (V.card : ℤ) - F.card)
    (hsmall : (V.card : ℤ) - F.card < (q:ℤ)+2 ∨
      ((V.card : ℤ) - F.card = (q:ℤ)+2 ∧ ((q:ℤ)+2)%2=1)) :
    ∃ x ∈ V, miss q F x = 1 := by
  by_contra hn
  push Not at hn
  have hnon : ∀ x ∈ V, 0 ≤ miss q F x * (miss q F x-2) := by
    intro x hx
    have H := hn x hx
    rcases (show miss q F x≤0 ∨ 2≤miss q F x by omega) with H|H
    · exact mul_nonneg_of_nonpos_of_nonpos H (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hm := (moments V F q hv (fun l hl => (hp.1 l hl).1) (fun l hl => (hp.1 l hl).2) hp.2).2
  have hsum := sum_nonneg hnon
  rcases hsmall with hs|⟨he,ho⟩
  · rw [hm] at hsum
    have H := mul_neg_of_pos_of_neg hpos (show (V.card:ℤ)-F.card-q-2<0 by omega)
    omega
  · have hs0 : (∑ x ∈ V, miss q F x * (miss q F x - 2)) = 0 := by rw [hm, he]; ring
    have hval : ∀ x ∈ V, miss q F x = 0 ∨ miss q F x = 2 := by
      intro x hx
      have e := (sum_eq_zero_iff_of_nonneg hnon).mp hs0 x hx
      rcases mul_eq_zero.mp e with e|e
      · exact Or.inl e
      · right; omega
    obtain ⟨l, hl⟩ := hf
    have hsum' := line_miss V F q hv (fun l hl => (hp.1 l hl).2) hp.2 l hl
    have hterm : ∀ x ∈ l, miss q F x = 2*(if miss q F x=2 then 1 else 0) := by
      intro x hx
      rcases hval x ((hp.1 l hl).1 hx) with h|h <;> simp [h]
    rw [sum_congr rfl hterm,← mul_sum,he] at hsum'
    omega

theorem insert_deficit (V : Finset P) (F : Finset (Finset P))
    (q : ℕ) (hq : 2≤q) (hv : V.card = q*q+q+1) (hp : Partial V q F)
    (x : P) (hx : x ∈ V) (hd : miss q F x = 1) :
    ∃ N, N ∉ F ∧ Partial V q (insert N F) := by
  classical
  let A := F.filter (x ∈ ·)
  let D := A.biUnion (fun l => l.erase x)
  let N := V \ D
  have ha : ∀ l ∈ A, l ∈ F ∧ x ∈ l := fun l hl => mem_filter.mp hl
  have hac : A.card=q := by
    have H : (A.card:ℤ) = q := by
      change (deg F x:ℤ) = q
      unfold miss at hd
      omega
    exact_mod_cast H
  have hD : D ⊆ V := by
    intro p hp'
    obtain ⟨l,hl,hp'⟩ := mem_biUnion.mp hp'
    exact (hp.1 l (ha l hl).1).1 (mem_erase.mp hp').2
  have hxD : x ∉ D := by simp [D]
  have hdj : (A:Set (Finset P)).PairwiseDisjoint (fun l => l.erase x) := by
    intro l hl k hk hne
    change Disjoint (l.erase x) (k.erase x)
    rw [disjoint_left]
    intro p hpl hpk
    have H := intersection_pin (hp.2 l (ha l hl).1 k (ha k hk).1 hne)
      (ha l hl).2 (ha k hk).2
    have H' := mem_inter.mpr ⟨(mem_erase.mp hpl).2,(mem_erase.mp hpk).2⟩
    rw [H,mem_singleton] at H'
    exact (mem_erase.mp hpl).1 H'
  have hDc : D.card=q*q := by
    rw [show D=A.biUnion (fun l => l.erase x) from rfl,card_biUnion hdj]
    trans ∑ _l ∈ A, q
    · apply sum_congr rfl
      intro l hl
      rw [card_erase_of_mem (ha l hl).2,(hp.1 l (ha l hl).1).2]
      omega
    · simp [hac]
  have hNc : N.card=q+1 := by rw [card_sdiff_of_subset hD,hv,hDc]; omega
  have hnV : N⊆V := sdiff_subset
  have hnmeet : ∀ k ∈ F, (k∩N).card=1 := by
    intro k hk
    have hinside : (k∩D).card=q := by
      by_cases h : x∈k
      · have hkA : k∈A := mem_filter.mpr ⟨hk,h⟩
        have R : k∩D = k.erase x := by
          ext p
          simp only [mem_inter,mem_erase]
          constructor
          · exact fun hp' => ⟨fun e => hxD (e ▸ hp'.2),hp'.1⟩
          · exact fun hp' => ⟨hp'.2,mem_biUnion.mpr ⟨k,hkA,mem_erase.mpr hp'⟩⟩
        rw [R,card_erase_of_mem h,(hp.1 k hk).2]
        omega
      · have R : k∩D = A.biUnion (fun l => k∩l) := by
          ext p
          simp only [mem_inter,mem_biUnion,mem_erase,D]
          constructor
          · rintro ⟨hpk,l,hl,_,hpl⟩
            exact ⟨l,hl,hpk,hpl⟩
          · rintro ⟨l,hl,hpk,hpl⟩
            exact ⟨hpk,l,hl,fun e => h (e ▸ hpk),hpl⟩
        have HD : (A:Set (Finset P)).PairwiseDisjoint (fun l => k∩l) := by
          intro l hl j hj hne
          change Disjoint (k∩l) (k∩j)
          rw [disjoint_left]
          intro p hp' hp''
          have He := intersection_pin (hp.2 l (ha l hl).1 j (ha j hj).1 hne) (ha l hl).2 (ha j hj).2
          have Hm := mem_inter.mpr ⟨(mem_inter.mp hp').2,(mem_inter.mp hp'').2⟩
          rw [He,mem_singleton] at Hm
          exact h (Hm ▸ (mem_inter.mp hp').1)
        rw [R,card_biUnion HD]
        trans ∑ _l ∈ A, 1
        · apply sum_congr rfl
          intro l hl
          exact hp.2 k hk l (ha l hl).1 (fun e => h (e ▸ (ha l hl).2))
        · simp [hac]
    have R : k ∩ N = k \ (k∩D) := by
      ext p
      simp only [N,mem_inter,mem_sdiff]
      have H : p ∈ k → p ∈ V := fun h => (hp.1 k hk).1 h
      tauto
    rw [R,card_sdiff_of_subset inter_subset_left,(hp.1 k hk).2,hinside]
    omega
  have hn : N∉F := by
    intro H
    have H' := hnmeet N H
    rw [inter_self,hNc] at H'
    omega
  refine ⟨N,hn,?_,?_⟩
  · intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · exact ⟨hnV,hNc⟩
    · exact hp.1 l hl
  · intro l hl k hk hne
    rcases mem_insert.mp hl with he|hl
    · subst l
      rw [inter_comm]
      exact hnmeet k ((mem_insert.mp hk).resolve_left (Ne.symm hne))
    · rcases mem_insert.mp hk with rfl|hk
      · exact hnmeet l hl
      · exact hp.2 l hl k hk hne
end CompletionCounts
#print axioms CompletionCounts.find_deficit
#print axioms CompletionCounts.insert_deficit

namespace CompletionCounts
variable {P : Type*} [DecidableEq P]

/-- Completion on fixed labels, at a deficit strictly less than q+2,
or also at the boundary q+2 when that boundary is odd. -/
theorem complete_fixed (V : Finset P) (q : ℕ) (hq : 2 ≤ q)
    (hv : V.card = q*q+q+1) (F : Finset (Finset P)) (hp : Partial V q F)
    (hf : F.Nonempty) (hm : F.card ≤ V.card)
    (hb : V.card-F.card < q+2 ∨ (V.card-F.card = q+2 ∧ (q+2)%2=1)) :
    ∃ G, F⊆G ∧ Partial V q G ∧ G.card=V.card := by
  classical
  generalize e : V.card-F.card = m at hb
  induction m using Nat.strong_induction_on generalizing F with
  | ind m ih =>
    by_cases h0 : m=0
    · exact ⟨F,Subset.rfl,hp,by omega⟩
    · have he : (V.card:ℤ)-F.card = m := by omega
      have hs : (V.card:ℤ)-F.card < (q:ℤ)+2 ∨
          ((V.card:ℤ)-F.card = (q:ℤ)+2 ∧ ((q:ℤ)+2)%2=1) := by
        rcases hb with h|⟨h,h'⟩
        · left; omega
        · right; exact ⟨by omega,by omega⟩
      obtain ⟨x,hx,hd⟩ := find_deficit V F q hv hp hf (by omega) hs
      obtain ⟨N,hn,hi⟩ := insert_deficit V F q hq hv hp x hx hd
      have Hc : (insert N F).card = F.card+1 := card_insert_of_notMem hn
      have Hm : V.card-(insert N F).card=m-1 := by omega
      obtain ⟨G,hG,hG',hGc⟩ :=
        ih (m-1) (by omega) (insert N F) hi (⟨N, mem_insert_self _ _⟩) (by omega)
          Hm (Or.inl (by omega))
      exact ⟨G,(subset_insert _ _).trans hG,hG',hGc⟩
end CompletionCounts
#print axioms CompletionCounts.complete_fixed
