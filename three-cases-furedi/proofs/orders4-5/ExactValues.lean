import ClosedBounds
import Q5Witness

open Finset BigOperators
namespace ExactValues
open RepeatIncidence
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def covers {m : ℕ} {X : Type} (B : Fin m → Finset X) : Prop :=
  ∀ x y,∃ j,x∈B j∧y∈B j

/-- Attainment and a universal lower bound on normalized rational weights,
with no restriction on support count, support size, or incidence type. -/
def Exact (m : ℕ) (r : ℚ) : Prop :=
  (∃ (X : Type) (_ : Fintype X) (B : Fin m → Finset X) (w : X → ℚ),
    covers B ∧ (∀ x,0≤w x) ∧ (∑ x,w x)=1 ∧ ∀ j,load B w j=r) ∧
  (∀ (X : Type) [Fintype X] [DecidableEq X] (B : Fin m → Finset X) (w : X → ℚ),
    covers B → (∀ x,0≤w x) → (∑ x,w x)=1 → ∃ j,r≤load B w j)

def b4 (j : Fin 22) : Finset (Fin 22) :=
  univ.filter (fun i => Q4Witness.incident i j)

def b5 (j : Fin 32) : Finset (Fin 32) :=
  univ.filter (fun i => Q5Witness.incident i j)

def w5 (x : Fin 32) : ℚ := (Q5Witness.mult x:ℚ)/285

theorem exact_L22 : Exact 22 (9/38) := by
  refine ⟨⟨Fin 22,inferInstance,b4,Q4Witness.rationalWeight,?_,?_,?_,?_⟩,
    fun X _ _ B w hB hw hs => ClosedBounds.L22_lower B w hw hs hB⟩
  · intro x y
    obtain ⟨j,hx,hy⟩ := Q4Witness.witness_covers x y
    exact ⟨j,by simp [b4,hx],by simp [b4,hy]⟩
  · exact fun x => (Q4Witness.witness_rational_normalized.1 x).le
  · decide +kernel
  · decide +kernel

theorem exact_L32 : Exact 32 (11/57) := by
  refine ⟨⟨Fin 32,inferInstance,b5,w5,?_,?_,?_,?_⟩,
    fun X _ _ B w hB hw hs => ClosedBounds.L32_lower B w hw hs hB⟩
  · intro x y
    obtain ⟨j,hx,hy⟩ := Q5Witness.witness_covers x y
    exact ⟨j,by simp [b5,hx],by simp [b5,hy]⟩
  · intro x
    dsimp [w5]
    positivity
  · decide +kernel
  · decide +kernel

theorem integer_lower (m a b : ℕ) (hb : 0<b) (h : Exact m ((a:ℚ)/b))
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (B : Fin m → Finset X) (hB : covers B) :
    ∃ j, a*Fintype.card X ≤ b*(B j).card := by
  let v : ℚ := Fintype.card X
  have hv : 0<v := by unfold v; exact_mod_cast (Fintype.card_pos : 0<Fintype.card X)
  have hb' : (0:ℚ)<b := by exact_mod_cast hb
  have hs : (∑ _ : X, (1:ℚ)/v)=1 := by
    rw [sum_const,nsmul_eq_mul,card_univ]
    change v*(1/v)=1
    rw [mul_comm,div_mul_cancel₀ _ hv.ne']
  obtain ⟨j,hj⟩ := h.2 X B (fun _ => 1/v) hB (fun _ => by positivity) hs
  unfold load at hj
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one] at hj
  have H := (le_div_iff₀ hv).mp hj
  rw [div_mul_eq_mul_div] at H
  have K := (div_le_iff₀ hb').mp H
  rw [mul_comm ((B j).card:ℚ)] at K
  unfold v at K
  exact ⟨j,by exact_mod_cast K⟩

theorem integer_lower22 {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (B : Fin 22 → Finset X) (hB : covers B) :
    ∃ j, 9*Fintype.card X≤38*(B j).card :=
  integer_lower 22 9 38 (by decide) exact_L22 B hB

theorem integer_lower32 {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (B : Fin 32 → Finset X) (hB : covers B) :
    ∃ j, 11*Fintype.card X≤57*(B j).card :=
  integer_lower 32 11 57 (by decide) exact_L32 B hB

def expanded {m : ℕ} (B : Fin m → Finset (Fin m)) (f : Fin m → ℕ)
    (j : Fin m) : Finset (Sigma fun i => Fin (f i)) :=
  univ.filter (fun i => i.1∈B j)

theorem expanded_pair {m : ℕ} (B : Fin m → Finset (Fin m)) (f : Fin m → ℕ)
    (h : covers B) : covers (expanded B f) := by
  intro x y
  obtain ⟨j,hx,hy⟩ := h x.1 y.1
  exact ⟨j,by simp [expanded,hx],by simp [expanded,hy]⟩

theorem integer_witness22 :
    Fintype.card (Sigma fun i : Fin 22 => Fin (Q4Witness.mult i))=152 ∧
    covers (expanded b4 Q4Witness.mult) ∧
    ∀ j, (expanded b4 Q4Witness.mult j).card=36 := by
  refine ⟨?_,expanded_pair _ _ ?_,?_⟩
  · decide +kernel
  · intro x y
    obtain ⟨j,hx,hy⟩ := Q4Witness.witness_covers x y
    exact ⟨j,by simp [b4,hx],by simp [b4,hy]⟩
  · decide +kernel

theorem integer_witness32 :
    Fintype.card (Sigma fun i : Fin 32 => Fin (Q5Witness.mult i))=285 ∧
    covers (expanded b5 Q5Witness.mult) ∧
    ∀ j, (expanded b5 Q5Witness.mult j).card=55 := by
  refine ⟨?_,expanded_pair _ _ ?_,?_⟩
  · decide +kernel
  · intro x y
    obtain ⟨j,hx,hy⟩ := Q5Witness.witness_covers x y
    exact ⟨j,by simp [b5,hx],by simp [b5,hy]⟩
  · decide +kernel

end ExactValues
#print axioms ExactValues.exact_L22
#print axioms ExactValues.exact_L32
#print axioms ExactValues.integer_lower22
#print axioms ExactValues.integer_lower32
#print axioms ExactValues.integer_witness22
#print axioms ExactValues.integer_witness32
