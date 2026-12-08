import ActiveSeed

open Finset BigOperators
namespace ActiveOrders
open RepeatIncidence LinearSeed SeedBridge ActiveSeed
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem min_lows {q : ℕ} {B : J → Finset X} {w : X → ℚ} (hq : 3≤q)
    (C : Config q B w) : q^2+2 ≤ (low B q).card := by
  let P := low B q
  have hp : ∀ i ∈ P, (row B i).card=q+1 := fun _ hi => (mem_filter.mp hi).2
  have hlarge : ∀ i ∉ P, q+2≤(row B i).card := by
    intro i hi
    have hh := min_row hq C i
    have hn : ¬ (row B i).card=q+1 := fun h => hi (by simp [P,low,h])
    omega
  have hcap : ∀ i∈P,w i≤lowUnit q := fun i hi => low_cap B P q hq w
    (fun i => (C.positives i).le) C.pairs hp C.capacity C.mass i hi
  have hsum := sum_le_sum (s:=P) hcap
  rw [sum_const,nsmul_eq_mul] at hsum
  have hm := SeedBudget.low_mass B P q w (fun i => (C.positives i).le)
    hp hlarge C.capacity C.labels C.mass
  by_contra! hn
  have hn' : P.card ≤ q^2+1 := by change (low B q).card ≤ q^2+1; omega
  have hN : (P.card:ℚ) ≤ (q:ℚ)^2+1 := by exact_mod_cast hn'
  have hqR : (3:ℚ) ≤ q := by exact_mod_cast hq
  have hU : 0 ≤ lowUnit q := by dsimp [lowUnit]; linarith
  have hB := mul_le_mul_of_nonneg_right hN hU
  have haux : (((q:ℚ)^2+2)*lowUnit q-(2*q-2))-(((q:ℚ)^2+1)*lowUnit q)=1 := by
    dsimp [lowUnit]; ring
  linarith only [haux,hm,hsum,hB]

/-- Once six-low anchors are separately handled, every active order-four
configuration at threshold has a seed of sixteen linear low edges. -/
theorem q4_seed {B : J → Finset X} {w : X → ℚ} (C : Config 4 B w)
    (hOnly : 18 < (low B 4).card → ∀ j ∈ tight B 4 w, B j ⊆ low B 4 → 7 ≤ (B j).card) :
    ∃ L ⊆ low B 4, 16 ≤ L.card ∧ linear B L := by
  let P := low B 4
  let G := mins B 4
  let O := overs B 4
  let H := (∑ i∈G,w i)+(∑ i∈O,w i)
  let B' := ∑ i∈O,w i
  let D := ∑ i∈P,(lowUnit 4-w i)
  by_contra hno
  have hsize : ∀ i∈P,(row B i).card=4+1 := fun _ hi => (mem_filter.mp hi).2
  have hr := no_seed_deficit B P 4 16 (by decide) w (fun i => (C.positives i).le)
    C.pairs hsize C.capacity C.mass hno
  change 2*lowUnit 4*((P.card:ℚ)-16+1)≤(4+1)*D at hr
  have hre : 14*((P.card:ℚ)-15)≤5*D := by norm_num [lowUnit] at hr ⊢; linarith
  obtain ⟨_,hcnt,hD,hbud,hB,hG⟩ := summary (by decide : 3≤4) C
  change P.card+G.card+O.card≤4^2+4+2 at hcnt
  change D=lowUnit 4*(P.card:ℚ)-((∑ i,w i)-H) at hD
  change 0≤B' ∧ B'≤2*(4:ℚ)^2-H at hB
  change H-B'≤((4+2)*cap 4-target 4)/(4+1)*(G.card:ℚ) at hG
  have ht := C.mass
  norm_num [lowUnit,cap,target] at hcnt hD hB hG ht
  apply SeedArithmetic.q4_close P.card G.card O.card (∑ i,w i) H B' D
    (min_lows (by decide) C) hcnt ht hD hre hB (by linarith only [hG])
  · intro h
    simp [B',card_eq_zero.mp h]
  · intro ho hg
    by_cases hP : 18 < P.card
    · have h := allmin_cost (by decide) C ho hg (hOnly hP) (by norm_num [cap,lowUnit])
      norm_num [cap,lowUnit] at h
      norm_num [P,G,D,mul_comm,lowUnit] at h ⊢
      exact h
    · have hP' : (P.card:ℚ)≤18 := by exact_mod_cast (show P.card≤18 by omega)
      change D≤2*4-2+((P.card:ℚ)-((4:ℚ)^2+2))*lowUnit 4 at hbud
      have hP'' : 18≤(P.card:ℚ) := by exact_mod_cast min_lows (by decide) C
      norm_num [lowUnit] at hbud
      exfalso
      linarith only [hre,hbud,hP',hP'']

end ActiveOrders

#print axioms ActiveOrders.min_lows
#print axioms ActiveOrders.q4_seed
