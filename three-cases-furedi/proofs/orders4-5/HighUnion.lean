import Exterior

open Finset BigOperators
namespace HighUnion
open RepeatIncidence LinearSeed
variable {X J : Type*} [Fintype J] [DecidableEq J] [DecidableEq X]

def used (B : J → Finset X) (G : Finset X) : Finset J := G.biUnion (row B)

theorem union_card (B : J → Finset X) (G : Finset X) (r : ℕ)
    (hsize : ∀ i ∈ G, (row B i).card ≤ r+1)
    (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j) :
    (used B G).card ≤ 1+r*G.card := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [used]
  | @insert i G hi IH =>
    have h := IH (fun x hx => hsize x (mem_insert_of_mem hx))
    have hi' := hsize i (mem_insert_self _ _)
    rw [used, biUnion_insert, card_insert_of_notMem hi]
    by_cases hz : G=∅
    · subst G
      simpa [Nat.add_comm] using hi'
    · obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp hz
      obtain ⟨j,hji,hjy⟩ := hc i y
      have fj : j ∈ G.biUnion (row B) := mem_biUnion.mpr ⟨y,hy,by simp [row,hjy]⟩
      have hm : 1 ≤ (row B i ∩ G.biUnion (row B)).card :=
        card_pos.mpr ⟨j, mem_inter.mpr ⟨by simp [row,hji],fj⟩⟩
      have hb := card_union_add_card_inter (row B i) (G.biUnion (row B))
      dsimp [used] at h
      rw [Nat.mul_succ]
      omega

theorem all_min_exterior (B : J → Finset X) (P G : Finset X) (q r : ℕ)
    (w : X → ℚ) (T : Finset J)
    (hcap : ∀ i ∈ P, w i ≤ lowUnit q)
    (hsize : ∀ i ∈ P, (row B i).card=q+1)
    (hmsize : ∀ i ∈ G, (row B i).card≤q+2)
    (hc : ∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j)
    (hpart : ∀ i, i∈P ∨ i∈G) (hdis : Disjoint P G) (hn : G.Nonempty)
    (hact : P.card+G.card ≤ T.card)
    (hl : ∀ j, load B w j ≤ cap q)
    (hp : ∀ j ∈ T, B j ⊆ P → r ≤ (B j).card)
    (hU : 0 ≤ lowUnit q)
    (hr : 0 ≤ (r:ℚ)*lowUnit q-cap q) :
    (((P.card:ℚ)+(G.card:ℚ)-1-((q:ℚ)+1)*(G.card:ℚ))*
      ((r:ℚ)*lowUnit q-cap q)) ≤
      (q:ℚ)*(∑ i ∈ P, (lowUnit q-w i)) := by
  let F := T \ used B G
  have hone j (hj : j∈F) : B j⊆P := by
    intro i hi
    rcases hpart i with hh|hh
    · exact hh
    · have h := (mem_sdiff.mp hj).2
      exact False.elim (h (mem_biUnion.mpr ⟨i,hh,by simp [row,hi]⟩))
  obtain ⟨z,hz⟩ := hn
  have hz' : z ∉ P := fun h => (Finset.disjoint_left.mp hdis) h hz
  have h := Exterior.tight_low_only_budget B P q r F w z hz' hcap hsize hc hone
     (fun j hj => hp j (mem_sdiff.mp hj).1 (hone j hj)) (fun j _ => hl j) hU
  have hG := union_card B G (q+1) hmsize hc
  have hh : T.card ≤ F.card + (used B G).card := by
    have hc' := card_sdiff_add_card_eq_card (s:=T ∩ used B G) (t:=T) inter_subset_left
    have hF : T \ (T ∩ used B G) = F := by ext j; simp [F, and_assoc]
    rw [hF] at hc'
    have hj : (T ∩ used B G).card ≤ (used B G).card := card_le_card inter_subset_right
    omega
  have hnat : P.card+G.card ≤ F.card+1+(q+1)*G.card := by omega
  have hR : (P.card:ℚ)+G.card ≤ (F.card:ℚ)+1+((q:ℚ)+1)*G.card := by exact_mod_cast hnat
  have hR' : (P.card:ℚ)+G.card-1-((q:ℚ)+1)*G.card ≤ F.card := by linarith
  exact (mul_le_mul_of_nonneg_right hR' hr).trans h

end HighUnion

#print axioms HighUnion.union_card
#print axioms HighUnion.all_min_exterior
