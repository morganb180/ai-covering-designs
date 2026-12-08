import CompletionFit
import OrderFive

open Finset BigOperators
namespace CompletionBridge
open CompletionCounts RepeatIncidence LinearSeed SeedBridge ActiveSeed

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem seed_plane (q n : ℕ) (hq : 2≤q)
    (hn : n=q*q ∨ (n+1=q*q ∧ (q+2)%2=1))
    (B : J → Finset X) (hJ : Fintype.card J=q*q+q+2)
    (S : Finset X) (hS : S ⊆ low B q) (hcard : n ≤ S.card)
    (hlinear : linear B S) :
    ∃ (V : Finset J) (G : Finset (Finset J)) (L : Finset X),
      V.card=q*q+q+1 ∧ Partial V q G ∧ G.card=V.card ∧
      L⊆S ∧ L.card=n ∧ ∀ x∈L, row B x∈G := by
  obtain ⟨L,hLS,hLc⟩ := exists_subset_card_eq hcard
  let F := L.image (row B)
  have hlow : ∀ x∈L, (row B x).card=q+1 := fun x hx => (mem_filter.mp (hS (hLS hx))).2
  have h_inj : Set.InjOn (row B) (L : Set X) := by
    intro x hx y hy hxy
    by_contra h
    have U := hlinear x (hLS hx) y (hLS hy) h
    rw [← hxy,inter_self,hlow x hx] at U
    omega
  have hF : F.card=n := (card_image_of_injOn h_inj).trans hLc
  have hpart : Partial univ q F := by
    constructor
    · intro l hl
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      exact ⟨subset_univ _,hlow x hx⟩
    · intro l hl k hk hne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
      exact hlinear x (hLS hx) y (hLS hy) (fun e => hne (congrArg (row B) e))
  have hW : (univ : Finset J).card=q*q+q+2 := by simpa using hJ
  obtain ⟨V,_,hv,G,hfg,hg,hgc⟩ :=
    complete_seed univ q hq F hW hpart (by rwa [hF])
  exact ⟨V,G,L,hv,hg,hgc,hLS,hLc,fun x hx => hfg (mem_image_of_mem _ hx)⟩

theorem order4_completed (B : J → Finset X) (w : X → ℚ)
    (C : Config 4 B w) (hJ : Fintype.card J=22) :
    ∃ (V : Finset J) (G : Finset (Finset J)) (L : Finset X),
      V.card=21 ∧ Partial V 4 G ∧ G.card=21 ∧
      L⊆low B 4 ∧ L.card=16 ∧ ∀ x∈L, row B x∈G := by
  obtain ⟨S,hS,hSc,hs⟩ := AnchorBridge.order4_linear_seed B w C hJ
  obtain ⟨V,G,L,hV,hG,hGc,hL,hLc,hM⟩ :=
    seed_plane 4 16 (by decide) (by decide) B hJ S hS hSc hs
  exact ⟨V,G,L,hV,hG,hGc.trans hV,hL.trans hS,hLc,hM⟩

theorem order5_completed (B : J → Finset X) (w : X → ℚ)
    (C : Config 5 B w) (hJ : Fintype.card J=32) :
    ∃ (V : Finset J) (G : Finset (Finset J)) (L : Finset X),
      V.card=31 ∧ Partial V 5 G ∧ G.card=31 ∧
      L⊆low B 5 ∧ L.card=24 ∧ ∀ x∈L, row B x∈G := by
  obtain ⟨S,hS,hSc,hs⟩ := OrderFive.order5_linear_seed B w C hJ
  obtain ⟨V,G,L,hV,hG,hGc,hL,hLc,hM⟩ :=
    seed_plane 5 24 (by decide) (by decide) B hJ S hS hSc hs
  exact ⟨V,G,L,hV,hG,hGc.trans hV,hL.trans hS,hLc,hM⟩

end CompletionBridge
#print axioms CompletionBridge.order4_completed
#print axioms CompletionBridge.order5_completed
