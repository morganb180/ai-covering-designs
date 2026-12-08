import ActivePreprocess
import AffinePrice
import CompletionBridge

open Finset BigOperators
namespace ClosedBounds
open CompletionCounts PlaneHits RepeatIncidence LinearSeed SeedBridge ActiveSeed Specials

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem seed_of_linear (q n : ℕ) (hq : 4≤q)
    (hn : n=q*q ∨ (n+1=q*q ∧ (q+2)%2=1)) (hcount : q*q+3<n+q)
    (B : J → Finset X) (hJ : Fintype.card J=q*q+q+2)
    (L : Finset X) (hL : L⊆low B q) (hcard : n≤L.card) (hlinear : linear B L) :
    ∃ (V : Finset J) (G F : Finset (Finset J)), Seed q B V G F := by
  obtain ⟨K,hKL,hK⟩ := exists_subset_card_eq hcard
  let F := K.image (row B)
  have hlow : ∀ x∈K,(row B x).card=q+1 := fun x hx => (mem_filter.mp (hL (hKL hx))).2
  have hI : Set.InjOn (row B) (K:Set X) := by
    intro x hx y hy h
    by_contra hne
    have H := hlinear x (hKL hx) y (hKL hy) hne
    rw [←h,inter_self,hlow x hx] at H
    omega
  have hF : F.card=n := (card_image_of_injOn hI).trans hK
  have hP : Partial univ q F := by
    constructor
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
      exact ⟨subset_univ _,hlow i hi⟩
    · intro l hl k hk hne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
      exact hlinear x (hKL hx) y (hKL hy) (fun H => hne (congrArg (row B) H))
  have hW : (univ:Finset J).card=q*q+q+2 := by simp [hJ]
  obtain ⟨V,_,hV,G,hFG,hG,hGc⟩ :=
    complete_seed univ q (by omega) F hW hP (by rwa [hF])
  refine ⟨V,G,F,⟨by omega,hV,hG,hGc⟩,hFG,?_,?_,by rwa [hF]⟩
  · intro l hl
    obtain ⟨i,_,his⟩ := mem_image.mp hl
    exact ⟨i,his⟩
  · rw [hF]
    rcases hn with H|⟨H,_⟩ <;> omega

theorem order4_active_bound (B : J → Finset X) (w : X → ℚ)
    (C : Config 4 B w) (hJ : Fintype.card J=22) :
    (∑ i,w i)≤152 := by
  obtain ⟨S,hS,hc,hl⟩ := AnchorBridge.order4_linear_seed B w C hJ
  obtain ⟨V,G,F,HF⟩ := seed_of_linear 4 16 (by decide) (by decide) (by decide) B hJ S hS hc hl
  have H := AffinePrice.bound_active (by decide) HF C hJ
  norm_num [target,cap] at H
  exact H

theorem order5_active_bound (B : J → Finset X) (w : X → ℚ)
    (C : Config 5 B w) (hJ : Fintype.card J=32) :
    (∑ i,w i)≤285 := by
  obtain ⟨S,hS,hc,hl⟩ := OrderFive.order5_linear_seed B w C hJ
  obtain ⟨V,G,F,HF⟩ := seed_of_linear 5 24 (by decide) (by decide) (by decide) B hJ S hS hc hl
  have H := AffinePrice.bound_active (by decide) HF C hJ
  norm_num [target,cap] at H
  exact H

theorem universal_mass (q m : ℕ) (hm : m≤q^2+q+2)
    (B : Fin m → Finset X) (w : X → ℚ)
    (hp : ∀ x y, ∃ j,x∈B j ∧ y∈B j)
    (hw : ∀ i, 0≤w i) (hc : ∀ j,load B w j≤cap q)
    (hactive : ∀ (Y : Type) [Fintype Y] [DecidableEq Y], ∀ (D : Fin m → Finset Y) (v : Y → ℚ),
      Config q D v → (∑ i,v i)≤target q) :
    (∑ i,w i)≤target q := by
  by_contra! H
  exact ActivePreprocess.to_config q m hm B w hp hw hc H.le
    (fun Y _ _ D v C hmass => (not_lt_of_ge (hactive Y D v C)) (H.trans_le hmass))

theorem order4_mass (B : Fin 22 → Finset X) (w : X → ℚ)
    (hp : ∀ x y,∃ j,x∈B j ∧ y∈B j)
    (hw : ∀ i,0≤w i) (hc : ∀ j,load B w j≤36) :
    (∑ i,w i)≤152 := by
  have ch : cap 4=36 := by norm_num [cap]
  have th : target 4=152 := by norm_num [target,cap]
  have hh := universal_mass 4 22 (by decide) B w hp hw (by rwa [ch])
    (fun Y _ _ D v C => th.symm ▸ order4_active_bound D v C (by simp))
  rwa [th] at hh

theorem order5_mass (B : Fin 32 → Finset X) (w : X → ℚ)
    (hp : ∀ x y,∃ j,x∈B j ∧ y∈B j)
    (hw : ∀ i,0≤w i) (hc : ∀ j,load B w j≤55) :
    (∑ i,w i)≤285 := by
  have ch : cap 5=55 := by norm_num [cap]
  have th : target 5=285 := by norm_num [target,cap]
  have hh := universal_mass 5 32 (by decide) B w hp hw (by rwa [ch])
    (fun Y _ _ D v C => th.symm ▸ order5_active_bound D v C (by simp))
  rwa [th] at hh

/-- A uniform cap on arbitrary nonnegative rational weights implies
a lower bound on the maximum load for normalized pair-cover weights. -/
theorem normalize {m : ℕ} (hm : 0<m) (c t : ℚ) (hc : 0<c) (ht : 0<t)
    (B : Fin m → Finset X) (w : X → ℚ) (hw : ∀ i,0≤w i) (h1 : ∑ i,w i=1)
    (hcover : ∀ x y,∃ j,x∈B j ∧ y∈B j)
    (hbound : ∀ u : X→ℚ, (∀ i,0≤u i) → (∀ j,load B u j≤c) → ∑ i,u i≤t) :
    ∃ j,c/t≤load B w j := by
  classical
  let S := (univ : Finset (Fin m)).image (load B w)
  have hn : S.Nonempty := ⟨load B w ⟨0,hm⟩,mem_image_of_mem _ (mem_univ _)⟩
  let M := S.max' hn
  obtain ⟨j,_,hj⟩ := mem_image.mp (max'_mem S hn)
  have hM : ∀ k,load B w k≤M := fun k => le_max' S _ (mem_image_of_mem _ (mem_univ _))
  have hp : 0<M := by
    obtain ⟨i,_,hi⟩ : ∃ i∈(univ:Finset X),0<w i := by
      by_contra H
      push Not at H
      have H' := sum_nonpos H
      linarith
    obtain ⟨j,hj,_⟩ := hcover i i
    exact hi.trans_le ((single_le_sum (fun i _ => hw i) hj).trans (hM j))
  let u : X→ℚ := fun x => c/M*w x
  have hp' : 0≤c/M := (div_pos hc hp).le
  have h0 : ∀ x,0≤u x := fun x => mul_nonneg hp' (hw x)
  have hl : ∀ k,load B u k≤c := by
    intro k
    change (∑ x∈B k,c/M*w x)≤c
    rw [←mul_sum]
    have HH := mul_le_mul_of_nonneg_left (hM k) hp'
    have H : c/M*M=c := div_mul_cancel₀ _ hp.ne'
    simpa only [H,load] using HH
  have H := hbound u h0 hl
  change (∑ x,c/M*w x)≤t at H
  rw [←mul_sum,h1,mul_one] at H
  exact ⟨j,hj.symm ▸ (div_le_iff₀ ht).mpr (by simpa [mul_comm] using (div_le_iff₀ hp).mp H)⟩

theorem L22_lower (B : Fin 22 → Finset X) (w : X → ℚ) (hw : ∀ x,0≤w x)
    (h1 : ∑ x,w x=1) (hp : ∀ x y,∃ j,x∈B j ∧ y∈B j) :
    ∃ j,(9:ℚ)/38≤load B w j := by
  have H := normalize (by decide : 0<22) 36 152 (by norm_num) (by norm_num)
    B w hw h1 hp (fun u hu hc => order4_mass B u hp hu hc)
  convert H using 3 <;> norm_num

theorem L32_lower (B : Fin 32 → Finset X) (w : X → ℚ) (hw : ∀ x,0≤w x)
    (h1 : ∑ x,w x=1) (hp : ∀ x y,∃ j,x∈B j ∧ y∈B j) :
    ∃ j,(11:ℚ)/57≤load B w j := by
  have H := normalize (by decide : 0<32) 55 285 (by norm_num) (by norm_num)
    B w hw h1 hp (fun u hu hc => order5_mass B u hp hu hc)
  convert H using 3 <;> norm_num

end ClosedBounds
#print axioms ClosedBounds.order4_mass
#print axioms ClosedBounds.order5_mass
#print axioms ClosedBounds.L22_lower
#print axioms ClosedBounds.L32_lower
