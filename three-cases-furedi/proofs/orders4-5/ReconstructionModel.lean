import ReconstructionAnchor
import ReconstructionGeometry

open Finset BigOperators
open ReconstructionPair ReconstructionAnchor ReconstructionGeometry
open ReconstructionArithmetic ReconstructionIncidence ReconstructionSaturation
open L14Incidences (degree covers loads row_bound double_count)
namespace ReconstructionModel
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def lows (q : ℕ) (B : J → Finset X) : Finset X := univ.filter (fun x => degree B x=q+1)
@[simp] theorem mem_lows (q : ℕ) (B : J → Finset X) (x : X) :
    x∈lows q B ↔ degree B x=q+1 := by simp [lows]

theorem low_and_high_budgets (q : ℕ) (hq : 2≤q) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0<w x)
    (hJ : Fintype.card J=q*q+q+2)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ)) :
    (∀ x,q+1≤degree B x) ∧ (∀ x∈lows q B,w x≤lowCap (q:ℚ)) ∧
    totalMass (q:ℚ)-2*(q:ℚ)*(q:ℚ)≤mass w (lows q B) ∧
    q*q+2≤(lows q B).card := by
  let Q : ℚ := q
  let P := lows q B
  have two : 2≤Q := by unfold Q; exact_mod_cast hq
  have hpos : 0<blockCap Q := by unfold blockCap; positivity
  have hU : 0≤lowCap Q := by unfold lowCap; linarith
  have R : ∀ x, totalMass Q+((degree B x:ℚ)-1)*w x≤(degree B x:ℚ)*blockCap Q :=
    fun x => by simpa [Q,hN] using row_bound B hc w (fun z => (hw z).le) _ hload x
  have hdeg : ∀ x,q+1≤degree B x := by
    intro x
    by_contra hn
    have d : (degree B x:ℚ)≤Q := by unfold Q; exact_mod_cast (show degree B x≤q by omega)
    have d1 : (1:ℚ)≤(degree B x:ℚ) := by
      have D : 1≤degree B x := by simpa [common,degree] using common_pos B hc x x
      exact_mod_cast D
    have E : totalMass Q-Q*blockCap Q=2*Q := by ring
    linarith [R x,mul_le_mul_of_nonneg_right d hpos.le,
      mul_nonneg (sub_nonneg.mpr d1) (hw x).le]
  have hcap : ∀ x∈P,w x≤lowCap Q := by
    intro x hx
    have rr := low_row_cost q B w x ((mem_lows q B x).mp hx) hload hN
    have nn : 0≤rowCost B w x := sum_nonneg (fun z _ => term_nonneg B hc w (fun y => (hw y).le) x z)
    have q0 : 0<Q := by linarith
    have aux : 0≤Q*(lowCap Q-w x) := le_trans nn rr
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right aux q0)
  have HI : ∀ x, (Q+2)*w x-(if x∈P then w x else 0)≤(degree B x:ℚ)*w x := by
    intro x
    by_cases h : x∈P
    · have dd := (mem_lows q B x).mp h
      rw [if_pos h,dd]; push_cast; unfold Q; ring_nf; rfl
    · have dd : q+2≤degree B x := by
        have HR := fun hh : degree B x=q+1 => h ((mem_lows q B x).mpr hh)
        have ne : degree B x≠q+1 := HR
        have HD := hdeg x
        omega
      have DD : Q+2≤(degree B x:ℚ) := by unfold Q; exact_mod_cast dd
      simpa [h] using mul_le_mul_of_nonneg_right DD (hw x).le
  have H := sum_le_sum (s:=univ) (fun x _ => HI x)
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,univ_inter,double_count,hN] at H
  change (Q+2)*totalMass Q-mass w P ≤ _ at H
  have cap := sum_le_sum (s:=univ) (fun j _ => hload j)
  rw [sum_const,nsmul_eq_mul,card_univ,hJ] at cap
  push_cast at cap
  change _ ≤ (Q*Q+Q+2)*blockCap Q at cap
  have ID : (Q+2)*totalMass Q-(Q*Q+Q+2)*blockCap Q=totalMass Q-2*Q*Q := by ring
  have hPL : totalMass Q-2*Q*Q≤mass w P := by linarith
  refine ⟨hdeg,hcap,hPL,?_⟩
  have S := sum_le_sum (s:=P) hcap
  rw [sum_const,nsmul_eq_mul] at S
  change mass w P≤(P.card:ℚ)*lowCap Q at S
  by_contra hn
  change ¬ q*q+2≤P.card at hn
  have card : (P.card:ℚ)≤Q*Q+1 := by unfold Q; exact_mod_cast (show P.card≤q*q+1 by omega)
  have eq : totalMass Q-2*Q*Q=(Q*Q+1)*lowCap Q+1 := by ring
  linarith [mul_le_mul_of_nonneg_right card hU]

/-- First reconstruction stage from the actual finite-incidence model:
no low-count or tightness premise is used. -/
theorem anchored_special_geometry (q : ℕ) (hq : 2≤q) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0<w x) (hJ : Fintype.card J=q*q+q+2)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ))
    (j0 : J) (hA : (B j0).card=q+2) (hAP : B j0⊆lows q B) :
    q*q+2≤(lows q B).card ∧
    ∃ (a b : X) (p x : J), a≠b ∧ p≠x ∧ a∈B j0 ∧ b∈B j0 ∧
      w a=(q:ℚ) ∧ w b=(q:ℚ) ∧ common B a b=q ∧
      (∀ j∈repeatColumns B j0,B j0∩B j={a,b}) ∧
      p∉row B a∩row B b ∧ x∉row B a∩row B b ∧
      row B a=insert p (row B a∩row B b) ∧ row B b=insert x (row B a∩row B b) ∧
      ∀ z∈lows q B,z≠a → z≠b →
        (row B z∩(row B a∩row B b)).card=1 ∧ p∉row B z ∧ x∉row B z := by
  have hwn : ∀ x,0≤w x := fun x => (hw x).le
  obtain ⟨_,cap,lowM,lowC⟩ := low_and_high_budgets q hq B hc w hw hJ hload hN
  let P := lows q B
  have hP : ∀ x∈P,degree B x=q+1 := fun x hx => (mem_lows q B x).mp hx
  have ads : ∀ x∈B j0,degree B x=q+1 := fun x hx => hP x (hAP hx)
  have acap : ∀ x∈B j0,w x≤lowCap (q:ℚ) := fun x hx => cap x (hAP hx)
  have tight := crowded_anchor_tight q hq B hc w hwn P j0 hP hAP hA hload hN lowM
  obtain ⟨r,sat,_⟩ := anchored_geometry_saturation q hq B hc w hwn P j0 hP hAP hA tight cap hload hN lowM
  obtain ⟨a,b,hab,ha,hb,hm,rep,_⟩ := unique_repeating_pair q hq B hc w hw j0 ads hA tight acap hload hN r sat
  have cm := common_exact q B j0 hab ha hb r rep
  obtain ⟨wa,wb⟩ := saturated_pair_weights q hq B hc w hw hab cm (ads a ha) (ads b hb) hm hload hN
  obtain ⟨p,x,hpx,hp,hx,hpa,hxb⟩ := private_labels q B (ads a ha) (ads b hb) cm
  refine ⟨lowC,a,b,p,x,hab,hpx,ha,hb,wa,wb,cm,rep,hp,hx,hpa,hxb,?_⟩
  intro z hz hza hzb
  exact ordinary_unique_class q B hc w hw P hab hza hzb hz hP (ads a ha) (ads b hb) hA ha hb
    cm wa wb rep hp hx hpa hxb hload hN

#print axioms low_and_high_budgets
#print axioms anchored_special_geometry
end ReconstructionModel
