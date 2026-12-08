import ReconstructionModel
import ReconstructionClosure

open Finset BigOperators
open ReconstructionPair ReconstructionAnchor ReconstructionGeometry ReconstructionIncidence
open ReconstructionArithmetic ReconstructionSaturation ReconstructionModel ReconstructionClosure
open L14Incidences (degree covers loads double_count)
namespace ReconstructionClasses
set_option linter.unusedSectionVars false
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem mass_subset_eq_of_pos (w : X → ℚ) (hw : ∀ x,0<w x)
    {P H : Finset X} (h : P⊆H) (hm : mass w P=mass w H) : P=H := by
  ext x
  constructor
  · exact fun hz => h hz
  · intro hx
    by_contra hn
    have HS := mass_split w h
    have A := Finset.single_le_sum (s:=H \ P) (f:=w)
      (fun z _ => (hw z).le) (mem_sdiff.mpr ⟨hx,hn⟩)
    change w x≤mass w (H \ P) at A
    linarith [hw x]

theorem all_tight_after_saturation (q : ℕ) (B : J → Finset X) (w : X → ℚ)
    (hw : ∀ x,0<w x) (hJ : Fintype.card J=q*q+q+2)
    (hdeg : ∀ z,q+1≤degree B z)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ))
    (hN : ∑ z,w z=totalMass (q:ℚ))
    (hm : mass w (lows q B)=totalMass (q:ℚ)-2*(q:ℚ)*(q:ℚ)) :
    (∀ j,loads B w j=blockCap (q:ℚ)) ∧
    (∀ z,z∉lows q B → degree B z=q+2) ∧
    mass w (univ \ lows q B)=2*(q:ℚ)*(q:ℚ) := by
  let Q : ℚ := q
  let P := lows q B
  let H := (univ : Finset X) \ P
  have HM := mass_split w (subset_univ P)
  change mass w H+mass w P=∑ z,w z at HM
  change mass w P=totalMass Q-2*Q*Q at hm
  have hmH : mass w H=2*Q*Q := by linarith
  let f : X → ℚ := fun z => (if z∈P then Q+1 else Q+2)*w z
  have hf : ∀ z,f z≤(degree B z:ℚ)*w z := by
    intro z
    by_cases hz : z∈P
    · have dd := (mem_lows q B z).mp hz
      simp [f,hz,dd,Q]
    · have hne : degree B z≠q+1 := fun hh => hz ((mem_lows q B z).mpr hh)
      have hd := hdeg z
      have hh : q+2≤degree B z := by omega
      have ha : Q+2≤(degree B z:ℚ) := by unfold Q; exact_mod_cast hh
      simpa [f,hz] using mul_le_mul_of_nonneg_right ha (hw z).le
  have sf : (∑ z,f z)=(Q*Q+Q+2)*blockCap Q := by
    have Hfun : ∀ z,f z=(Q+2)*w z-(if z∈P then w z else 0) := by
      intro z
      by_cases hz : z∈P <;> simp [f,hz] <;> ring
    simp_rw [Hfun]
    rw [sum_sub_distrib,← mul_sum,sum_ite_mem,univ_inter,hN]
    change (Q+2)*totalMass Q-mass w P=_
    rw [hm]
    ring
  have lo := sum_le_sum (s:=univ) (fun z _ => hf z)
  have hi := sum_le_sum (s:=(univ : Finset J)) (fun j _ => hload j)
  have loadSum : (∑ j : J,blockCap Q)=(Q*Q+Q+2)*blockCap Q := by
    rw [sum_const,nsmul_eq_mul,card_univ,hJ]
    push_cast
    rfl
  change (∑ j,loads B w j)≤∑ j : J,blockCap Q at hi
  rw [loadSum] at hi
  rw [sf,double_count] at lo
  have eql : (∑ j,loads B w j)=∑ j : J,blockCap Q := by rw [loadSum]; linarith
  have eqd : (∑ z,f z)=∑ z,(degree B z:ℚ)*w z := by rw [sf,double_count]; linarith
  refine ⟨fun j => (sum_eq_sum_iff_of_le (fun j _ => hload j)).mp eql j (mem_univ _),?_,hmH⟩
  intro z hz
  have hh := (sum_eq_sum_iff_of_le (fun z _ => hf z)).mp eqd z (mem_univ _)
  have hzP : z∉P := hz
  simp [f,hzP] at hh
  have hi : Q+2=(degree B z:ℚ) := hh.resolve_right (hw z).ne'
  unfold Q at hi
  exact_mod_cast hi.symm

def ordinaryClass (B : J → Finset X) (a b : X) (j : J) : Finset X := B j \ {a,b}

/-- A private label whose only low is the given special contains the entire high family. -/
theorem private_contains_all_highs (q : ℕ) (B : J → Finset X) (w : X → ℚ)
    (hw : ∀ z,0<w z) (j : J) (a : X)
    (ha : B j∩lows q B={a}) (wA : w a=(q:ℚ))
    (ht : loads B w j=blockCap (q:ℚ))
    (hh : mass w (univ \ lows q B)=2*(q:ℚ)*(q:ℚ)) :
    (univ \ lows q B)⊆B j := by
  let P := lows q B
  let Q := B j \ P
  have H := mass_split w (show B j∩P⊆B j from inter_subset_left)
  have E : B j \ (B j∩P)=Q := by ext z; simp [Q]
  rw [E,ha] at H
  have Am : mass w ({a}:Finset X)=(q:ℚ) := by simp [mass,wA]
  rw [Am] at H
  change mass w Q+(q:ℚ)=loads B w j at H
  have hsub : Q⊆univ \ P := by intro z hz; simp [(mem_sdiff.mp hz).2]
  have F : blockCap (q:ℚ)-(q:ℚ)=2*(q:ℚ)*(q:ℚ) := by ring
  have eq : Q=univ \ P := mass_subset_eq_of_pos w hw hsub (by
    change mass w (univ \ P)=_ at hh
    linarith)
  intro z hz
  exact (mem_sdiff.mp (eq.symm ▸ hz)).1

theorem single_low_private (q : ℕ) (B : J → Finset X) {a b : X} {p : J}
    (ha : a∈lows q B) (hap : a∈B p) (hbp : b∉B p)
    (hord : ∀ z∈lows q B,z≠a → z≠b → p∉row B z) :
    B p∩lows q B={a} := by
  ext z
  simp only [mem_inter,mem_singleton]
  constructor
  · intro hz
    by_contra hn
    have hzb : z≠b := fun he => hbp (he ▸ hz.1)
    exact hord z hz.2 hn hzb ((mem_row B z p).mpr hz.1)
  · rintro rfl
    exact ⟨hap,ha⟩

/-- Geometric bridge from the actual anchored system to the ordinary
    parallel classes and residual exterior problem. -/
theorem anchored_class_geometry (q : ℕ) (hq : 2≤q) (B : J → Finset X) (hc : covers B)
    (w : X → ℚ) (hw : ∀ x,0<w x) (hJ : Fintype.card J=q*q+q+2)
    (hload : ∀ j,loads B w j≤blockCap (q:ℚ)) (hN : ∑ y,w y=totalMass (q:ℚ))
    (j0 : J) (hA : (B j0).card=q+2) (hAP : B j0⊆lows q B) :
    ∃ (a b : X) (p x : J), a≠b ∧ p≠x ∧ a∈lows q B ∧ b∈lows q B ∧
      w a=(q:ℚ) ∧ w b=(q:ℚ) ∧
      ((row B a∩row B b).card=q) ∧
      p∉row B a∩row B b ∧ x∉row B a∩row B b ∧
      row B a=insert p (row B a∩row B b) ∧ row B b=insert x (row B a∩row B b) ∧
      (∀ j,loads B w j=blockCap (q:ℚ)) ∧
      mass w (univ \ lows q B)=2*(q:ℚ)*(q:ℚ) ∧
      (∀ z,z∉lows q B →
        degree B z=q+2 ∧ p∈row B z ∧ x∈row B z ∧ Disjoint (row B z) (row B a∩row B b)) ∧
      (∀ z∈lows q B,z≠a → z≠b →
        (row B z∩(row B a∩row B b)).card=1 ∧ p∉row B z ∧ x∉row B z) ∧
      ∀ j∈row B a∩row B b, ordinaryClass B a b j⊆lows q B ∧
        mass w (ordinaryClass B a b j)=(q:ℚ)*lowCap (q:ℚ) ∧
        q≤(ordinaryClass B a b j).card := by
  have hwn : ∀ z,0≤w z := fun z => (hw z).le
  obtain ⟨hdeg,hcap,hLM,_⟩ := low_and_high_budgets q hq B hc w hw hJ hload hN
  let P := lows q B
  have dd : ∀ z∈P,degree B z=q+1 := fun z hz => (mem_lows q B z).mp hz
  have tight := crowded_anchor_tight q hq B hc w hwn P j0 dd hAP hA hload hN hLM
  obtain ⟨_,_,sat⟩ := anchored_geometry_saturation q hq B hc w hwn P j0 dd hAP hA tight hcap hload hN hLM
  obtain ⟨ht,hdH,hmH⟩ := all_tight_after_saturation q B w hw hJ hdeg hload hN sat
  obtain ⟨_,a,b,p,x,hab,hpx,ha,hb,wa,wb,cm,_,hp,hx,hpa,hxb,hord⟩ :=
    anchored_special_geometry q hq B hc w hw hJ hload hN j0 hA hAP
  let S := row B a∩row B b
  have SA : p∈row B a := by rw [hpa]; simp
  have SB : x∈row B b := by rw [hxb]; simp
  have NA : p∉row B b := by rw [hxb]; simp [hpx,hp]
  have NB : x∉row B a := by rw [hpa]; simp [hpx.symm,hx]
  have AP := hAP ha
  have BP := hAP hb
  have HPA := private_contains_all_highs q B w hw p a
    (single_low_private q B AP ((mem_row B a p).mp SA) (fun f => NA ((mem_row B b p).mpr f))
      (fun z hz hza hzb => (hord z hz hza hzb).2.1))
    wa (ht p) hmH
  have HPB := private_contains_all_highs q B w hw x b
    (single_low_private q B BP ((mem_row B b x).mp SB) (fun f => NB ((mem_row B a x).mpr f))
      (fun z hz hzb hza => (hord z hz hza hzb).2.2))
    wb (ht x) hmH
  have hh : ∀ z,z∉P → degree B z=q+2 ∧ p∈row B z ∧ x∈row B z ∧ Disjoint (row B z) S := by
    intro z hz
    have hz0 : z∈univ \ P := by simp [hz]
    have zP : z∈B p := HPA hz0
    have zX : z∈B x := HPB hz0
    refine ⟨hdH z hz,(mem_row B z p).mpr zP,(mem_row B z x).mpr zX,?_⟩
    rw [disjoint_left]
    intro j hzj hj
    have hza : z≠a := fun h => hz (h.symm ▸ AP)
    have hzb : z≠b := fun h => hz (h.symm ▸ BP)
    have h1 := no_third_repeat q B hc w hw hab hza hzb cm (dd a AP) wa wb hload hN
    have h2 := common_two B (show j≠p by rintro rfl; exact hp hj)
      ((mem_row B a p).mp SA) zP ((mem_row B a j).mp (mem_inter.mp hj).1)
      ((mem_row B z j).mp hzj)
    omega
  have SC : S.card=q := by rw [← common_as_inter]; exact cm
  refine ⟨a,b,p,x,hab,hpx,AP,BP,wa,wb,SC,hp,hx,hpa,hxb,ht,hmH,hh,hord,?_⟩
  intro j hj
  have h1 : a∈B j := (mem_row B a j).mp (mem_inter.mp hj).1
  have h2 : b∈B j := (mem_row B b j).mp (mem_inter.mp hj).2
  have hs : ({a,b}:Finset X)⊆B j := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have sub : ordinaryClass B a b j ⊆ P := by
    intro z hz
    by_contra hzP
    have A := (hh z hzP).2.2.2
    exact (disjoint_left.mp A) ((mem_row B z j).mpr (mem_sdiff.mp hz).1) hj
  have E := mass_split w hs
  have massPair : mass w ({a,b}:Finset X)=2*(q:ℚ) := by simp [mass,hab,wa,wb]; ring
  rw [massPair] at E
  change mass w (ordinaryClass B a b j)+2*(q:ℚ)=loads B w j at E
  have II : blockCap (q:ℚ)-2*(q:ℚ)=(q:ℚ)*lowCap (q:ℚ) := by ring
  have hm : mass w (ordinaryClass B a b j)=(q:ℚ)*lowCap (q:ℚ) := by linarith [ht j]
  have sz := sum_le_sum (s:=ordinaryClass B a b j) (fun z hz => hcap z (sub hz))
  rw [sum_const,nsmul_eq_mul] at sz
  change mass w (ordinaryClass B a b j)≤_ at sz
  rw [hm] at sz
  have hq' : (2:ℚ)≤(q:ℚ) := by exact_mod_cast hq
  have hu : 0<lowCap (q:ℚ) := by unfold lowCap; linarith
  have hcard := le_of_mul_le_mul_right sz hu
  exact ⟨sub,hm,by exact_mod_cast hcard⟩

#print axioms all_tight_after_saturation
#print axioms anchored_class_geometry
end ReconstructionClasses
