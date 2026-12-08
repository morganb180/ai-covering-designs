import Incidences

open Finset BigOperators
open L14Incidences (degree covers loads row_bound_actual pic)
namespace ReconstructionIncidence

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def repeatColumns (B : J → Finset X) (j0 : J) : Finset J :=
  univ.filter (fun j => j ≠ j0 ∧ 2 ≤ (B j ∩ B j0).card)

def mass (w : X → ℚ) (P : Finset X) : ℚ := ∑ x ∈ P, w x

/-- An exterior low type must enter a repeat column of a crowded block. -/
theorem exterior_in_repeat (B : J → Finset X) (hcov : covers B)
    (j0 : J) (x : X) (hx : x ∉ B j0) (hsmall : degree B x < (B j0).card) :
    ∃ j ∈ repeatColumns B j0, x ∈ B j := by
  classical
  by_contra hn
  push Not at hn
  let v : X → ℚ := fun y => if y ∈ B j0 then 1 else 0
  have hv : ∀ y, 0 ≤ v y := by intro y; unfold v; split <;> norm_num
  have hv0 : v x = 0 := by simp [v,hx]
  have htotal : ∑ y, v y = ((B j0).card : ℚ) := by
    simp [v,Finset.sum_ite_mem]
  have hvload : ∀ j, loads B v j = ((B j ∩ B j0).card : ℚ) := by
    intro j
    simp [loads,v,Finset.sum_ite_mem]
  have H := row_bound_actual B hcov v hv x
  simp only [htotal,hv0,mul_zero,add_zero,hvload] at H
  have U := Finset.sum_le_sum (s := univ.filter (fun j => x ∈ B j))
    (f := fun j => ((B j ∩ B j0).card : ℚ)) (g := fun _ => 1) (by
      intro j hj
      have hxb := (Finset.mem_filter.mp hj).2
      have hjne : j ≠ j0 := by intro he; exact hx (he ▸ hxb)
      have hh : ¬ 2 ≤ (B j ∩ B j0).card := by
        intro h2
        have hjR : j ∈ repeatColumns B j0 := by simp [repeatColumns,hjne,h2]
        exact hn j hjR hxb
      exact_mod_cast (show (B j ∩ B j0).card ≤ 1 by omega))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at U
  change _ ≤ (degree B x:ℚ) at U
  have H' : (degree B x:ℚ) < ((B j0).card:ℚ) := by exact_mod_cast hsmall
  linarith

/-- If every exterior type in P enters a repeat, the repeat columns account
for at least the exterior mass. This is coverage, not a disjointness claim. -/
theorem exterior_mass_bound (B : J → Finset X) (hc : covers B) (j0 : J)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (P : Finset X)
    (hdeg : ∀ x ∈ P, degree B x < (B j0).card) :
    mass w (P \ B j0) ≤
      ∑ j ∈ repeatColumns B j0, mass w ((P \ B j0) ∩ B j) := by
  classical
  have H : ∀ j ∈ repeatColumns B j0,
      mass w ((P \ B j0) ∩ B j) = ∑ x ∈ P \ B j0, if x ∈ B j then w x else 0 := by
    intro j _
    simp [mass,Finset.sum_ite_mem]
  rw [Finset.sum_congr rfl H,Finset.sum_comm]
  unfold mass
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨j,hj,hxj⟩ := exterior_in_repeat B hc j0 x
    (Finset.mem_sdiff.mp hx).2 (hdeg x (Finset.mem_sdiff.mp hx).1)
  have E := Finset.single_le_sum (s := repeatColumns B j0)
    (f := fun j => if x ∈ B j then w x else 0)
    (fun j _ => by split <;> first | exact hw x | norm_num) hj
  simpa [hxj] using E

/-- Exact expansion of the row load in terms of repeated common incidences. -/
def common (B : J → Finset X) (x y : X) : ℕ :=
  (univ.filter (fun j => x ∈ B j ∧ y ∈ B j)).card

theorem common_pos (B : J → Finset X) (hc : covers B) (x y : X) :
    1 ≤ common B x y := by
  obtain ⟨j,hx,hy⟩ := hc x y
  exact Finset.card_pos.mpr ⟨j,by simp [hx,hy]⟩

theorem row_identity (B : J → Finset X) (w : X → ℚ) (x : X) :
    ∑ j ∈ univ.filter (fun j => x ∈ B j), loads B w j =
      ∑ y, (common B x y : ℚ)*w y := by
  unfold loads
  have H : ∀ j ∈ univ.filter (fun j => x ∈ B j),
      (∑ y ∈ B j,w y) = ∑ y, if y ∈ B j then w y else 0 := by
    intro j _
    simp [Finset.sum_ite_mem]
  rw [Finset.sum_congr rfl H,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have h : ((univ.filter (fun j => x ∈ B j)).filter (fun j => y ∈ B j)).card = common B x y := by
    simp [common,Finset.filter_filter,and_comm]
  rw [h]

theorem row_repeat_identity (B : J → Finset X) (w : X → ℚ) (x : X) :
    (∑ y ∈ univ.erase x, ((common B x y : ℚ)-1)*w y) =
      (∑ j ∈ univ.filter (fun j => x ∈ B j), loads B w j) -
      (∑ y, w y) - ((degree B x:ℚ)-1)*w x := by
  rw [row_identity]
  have H := Finset.sum_erase_add (s := (univ:Finset X))
    (f := fun y => ((common B x y : ℚ)-1)*w y) (Finset.mem_univ x)
  have ho : common B x x = degree B x := by simp [common,degree]
  rw [ho] at H
  simp_rw [sub_mul,one_mul,Finset.sum_sub_distrib] at H ⊢
  linarith

def charge (B : J → Finset X) (w : X → ℚ) (P : Finset X) (j : J) : ℚ :=
  ∑ x ∈ P, ∑ y ∈ P.erase x, if x ∈ B j ∧ y ∈ B j then w y else 0

theorem charge_eq (B : J → Finset X) (w : X → ℚ) (P : Finset X) (j : J) :
    charge B w P j = (((P ∩ B j).card : ℚ)-1)*mass w (P ∩ B j) := by
  classical
  let Q := P ∩ B j
  have H : ∀ x ∈ P, (∑ y ∈ P.erase x, if x ∈ B j ∧ y ∈ B j then w y else 0) =
      if x ∈ B j then ∑ y ∈ Q.erase x, w y else 0 := by
    intro x _
    by_cases h : x ∈ B j
    · simp [h,Finset.sum_ite_mem]
      congr 1
    · simp [h]
  unfold charge
  rw [Finset.sum_congr rfl H,Finset.sum_ite_mem]
  change (∑ x ∈ Q, ∑ y ∈ Q.erase x,w y) = _
  have HE : ∀ x∈ Q, (∑ y ∈ Q.erase x, w y) = mass w Q-w x := by
    intro x hx
    unfold mass
    rw [Finset.sum_erase_eq_sub (f := w) hx]
  rw [Finset.sum_congr rfl HE,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  change (Q.card:ℚ)*mass w Q-mass w Q = ((Q.card:ℚ)-1)*mass w Q
  ring

theorem charge_nonneg (B : J → Finset X) (w : X → ℚ)
    (hw : ∀ x, 0 ≤ w x) (P : Finset X) (j : J) :
    0 ≤ charge B w P j := by
  unfold charge
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split <;> first | exact hw y | norm_num

theorem charge_total (B : J → Finset X) (w : X → ℚ) (j0 : J) :
    (∑ j ∈ univ.erase j0, charge B w (B j0) j) =
    ∑ x ∈ B j0, ∑ y ∈ (B j0).erase x, ((common B x y:ℚ)-1)*w y := by
  classical
  unfold charge
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have HE : (((univ : Finset J).erase j0).filter (fun j => x∈B j ∧ y∈B j)) =
      (univ.filter (fun j => x∈B j ∧ y∈B j)).erase j0 := by
    ext j
    simp [and_assoc,and_left_comm]
  have HJ : j0 ∈ univ.filter (fun j => x∈B j ∧ y∈B j) := by
    simp [hx,(Finset.mem_erase.mp hy).2]
  rw [HE,Finset.card_erase_of_mem HJ]
  change (((common B x y-1 : ℕ):ℚ))*w y = ((common B x y:ℚ)-1)*w y
  rw [Nat.cast_sub (show 1 ≤ common B x y from Finset.card_pos.mpr ⟨j0,HJ⟩)]
  norm_num

/-- All repeated pairs anchored in a block are charged against real row slack. -/
theorem anchored_repeat_budget (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (j0 : J) (r : ℕ) (L N : ℚ)
    (hr : ∀ x∈B j0, degree B x=r) (hload : ∀ j, loads B w j ≤ L)
    (hN : ∑ x,w x=N) :
    (∑ j ∈ repeatColumns B j0, charge B w (B j0) j) ≤
      ((B j0).card:ℚ)*((r:ℚ)*L-N)-((r:ℚ)-1)*mass w (B j0) := by
  classical
  have HS : repeatColumns B j0 ⊆ univ.erase j0 := by
    intro j hj
    have H := (Finset.mem_filter.mp hj).2
    simpa using H.1
  apply (Finset.sum_le_sum_of_subset_of_nonneg HS
          (fun j _ _ => charge_nonneg B w hw (B j0) j)).trans
  rw [charge_total]
  have HT : ∀ x ∈ B j0,
      (∑ y ∈ (B j0).erase x, ((common B x y:ℚ)-1)*w y) ≤ ((r:ℚ)*L-N)-((r:ℚ)-1)*w x := by
    intro x hx
    have Hsub : (B j0).erase x ⊆ (univ : Finset X).erase x := by
      intro y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,Finset.mem_univ _⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun y _ _ => by
      have HP := common_pos B hc x y
      have hp : (1:ℚ) ≤ (common B x y : ℚ) := by exact_mod_cast HP
      exact mul_nonneg (sub_nonneg.mpr hp) (hw y))).trans
    rw [row_repeat_identity,hN,hr x hx]
    have H := Finset.sum_le_sum (s := univ.filter (fun j => x ∈ B j)) (fun j _ => hload j)
    rw [Finset.sum_const,nsmul_eq_mul] at H
    change _ ≤ (degree B x:ℚ)*L at H
    rw [hr x hx] at H
    linarith
  have HH := Finset.sum_le_sum (s := B j0) HT
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at HH
  exact HH

#print axioms anchored_repeat_budget
#print axioms charge_eq
#print axioms exterior_in_repeat
#print axioms exterior_mass_bound
#print axioms row_identity
#print axioms row_repeat_identity
end ReconstructionIncidence
