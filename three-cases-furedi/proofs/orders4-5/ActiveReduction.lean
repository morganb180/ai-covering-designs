import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! An active-set support reduction for finite rational covering weights.
We add one slack coordinate per row. The positive coordinates of a feasible
point, including its positive slacks, can be reduced to at most the row count
without decreasing the original mass. -/

open Finset BigOperators
namespace Step3Active

variable {Z : Type} [Fintype Z] {m : ℕ}

noncomputable def posCount (v : Z → ℚ) : ℕ := (univ.filter (fun z => 0 < v z)).card

private theorem extend_sum (v : Z → ℚ) (β : {z // 0 < v z} → ℚ) (a : Z → ℚ) :
    (∑ z, (if h : 0 < v z then β ⟨z,h⟩ else 0) * a z) =
    ∑ y : {z // 0 < v z}, β y * a y.val := by
  classical
  let d : Z → ℚ := fun z => if h : 0 < v z then β ⟨z,h⟩ else 0
  have hsum : (∑ y : {z // 0 < v z}, d y.val * a y.val) =
      ∑ z : Z with 0 < v z, d z * a z := by
    exact Finset.sum_subtype (p := fun z => 0 < v z) (univ.filter (fun z => 0 < v z))
      (by simp) (fun z => d z * a z) |>.symm
  calc
    (∑ z, (if h : 0 < v z then β ⟨z,h⟩ else 0) * a z) =
        ∑ z : Z with 0 < v z, d z * a z := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : 0 < v z <;> simp [d, hz]
    _ = ∑ y : {z // 0 < v z}, β y * a y.val := by
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro y _
      simp [d, y.property]

/-- A nonzero perturbation supported on the positive coordinates, preserving all row sums
and increasing (or preserving) the linear objective. -/
private theorem kernel_direction (a : Z → Fin m → ℚ)
    (apos : ∀ z, ∃ j, 0 < a z j) (ann : ∀ z j, 0 ≤ a z j)
    (c v : Z → ℚ) (hbig : m < posCount v) :
    ∃ d : Z → ℚ, (∀ z, ¬ 0 < v z → d z = 0) ∧ (∃ z, d z < 0) ∧
      (∀ j, ∑ z, d z * a z j = 0) ∧ 0 ≤ ∑ z, d z * c z := by
  classical
  let Y := {z : Z // 0 < v z}
  let e : Y → (Fin m → ℚ) := fun y => a y.val
  have hdep : ¬ LinearIndependent ℚ e := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at hc
    rw [Fintype.card_subtype] at hc
    exact (not_lt_of_ge hc) hbig
  obtain ⟨g, hg, y0, hy0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨β, hβobj, hβrel, hβne⟩ :
      ∃ β : Y → ℚ, (0 ≤ ∑ y, β y * c y.val) ∧ (∑ y, β y • e y = 0) ∧
        β y0 ≠ 0 := by
    by_cases hsg : 0 ≤ ∑ y, g y * c y.val
    · exact ⟨g, hsg, hg, hy0⟩
    · refine ⟨fun y => -g y, ?_, ?_, ?_⟩
      · simp only [neg_mul, Finset.sum_neg_distrib]; linarith
      · simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
      · simpa using hy0
  let d : Z → ℚ := fun z => if h : 0 < v z then β ⟨z,h⟩ else 0
  have hrow : ∀ j, ∑ z, d z * a z j = 0 := by
    intro j
    rw [show (∑ z, d z * a z j) = ∑ y : Y, β y * a y.val j from extend_sum v β _]
    have h := congrFun hβrel j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.zero_apply] using h
  have hdne : d y0.val ≠ 0 := by simpa [d, y0.property] using hβne
  refine ⟨d, fun z hz => by simp [d, hz], ?_, hrow, ?_⟩
  · by_contra! hno
    obtain ⟨j, hj⟩ := apos y0.val
    have hp : 0 < d y0.val * a y0.val j := mul_pos
      (lt_of_le_of_ne (hno y0.val) (Ne.symm hdne)) hj
    have hm : d y0.val * a y0.val j ≤ ∑ z, d z * a z j :=
      Finset.single_le_sum (fun z _ => mul_nonneg (hno z) (ann z j)) (Finset.mem_univ _)
    linarith [hrow j]
  · have h := extend_sum v β c
    exact h.symm ▸ hβobj

private theorem push_to_boundary (a : Z → Fin m → ℚ) (c v d : Z → ℚ)
    (hv : ∀ z, 0 ≤ v z) (hdzero : ∀ z, ¬ 0 < v z → d z = 0) (hdneg : ∃ z, d z < 0)
    (hdrow : ∀ j, ∑ z, d z * a z j = 0) (hdobj : 0 ≤ ∑ z, d z * c z) :
    ∃ u : Z → ℚ, (∀ z, 0 ≤ u z) ∧ (∀ j, ∑ z, u z * a z j = ∑ z, v z * a z j) ∧
      (∑ z, v z * c z) ≤ (∑ z, u z * c z) ∧ posCount u < posCount v := by
  classical
  let D := univ.filter (fun z => d z < 0)
  have hDn : D.Nonempty := by
    obtain ⟨z,hz⟩ := hdneg
    exact ⟨z, by simp [D,hz]⟩
  obtain ⟨z0,hz0,htmin⟩ := Finset.exists_min_image D (fun z => v z / (-d z)) hDn
  have hd0 : d z0 < 0 := (Finset.mem_filter.mp hz0).2
  have hv0 : 0 < v z0 := by
    by_contra hh
    have := hdzero z0 hh
    linarith
  let t := v z0 / (-d z0)
  have ht : 0 ≤ t := div_nonneg (hv z0) (by linarith)
  let u := fun z => v z + t * d z
  have hu : ∀ z, 0 ≤ u z := by
    intro z
    by_cases hz : d z < 0
    · have hle : t ≤ v z / (-d z) := htmin z (by simp [D,hz])
      have hden : 0 < -d z := by linarith
      rw [le_div_iff₀ hden] at hle
      simp only [u]; linarith
    · exact add_nonneg (hv z) (mul_nonneg ht (le_of_not_gt hz))
  have hboundary : u z0 = 0 := by
    have hh : v z0 / (-d z0) * d z0 = -v z0 := by
      field_simp [ne_of_lt hd0]
    simp [u,t,hh]
  have sum_shift (r : Z → ℚ) :
      ∑ z, u z * r z = (∑ z, v z * r z) + t * (∑ z, d z * r z) := by
    simp only [u, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  refine ⟨u,hu,?_,?_,?_⟩
  · intro j
    rw [sum_shift,hdrow j,mul_zero,add_zero]
  · rw [sum_shift]
    exact le_add_of_nonneg_right (mul_nonneg ht hdobj)
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      by_contra h
      have hh := hdzero z h
      simp [u, hh] at hz
      exact h hz
    · intro heq
      have hz0v : z0 ∈ univ.filter (fun z => 0 < v z) := by simp [hv0]
      rw [← heq] at hz0v
      simp [hboundary] at hz0v

/-- Among nonnegative solutions preserving the row values of `v`, one with
at most `m` positive coordinates has at least the objective value of `v`. -/
theorem thin_nonnegative_equalities (a : Z → Fin m → ℚ)
    (apos : ∀ z, ∃ j, 0 < a z j) (ann : ∀ z j, 0 ≤ a z j)
    (c v : Z → ℚ) (hv : ∀ z, 0 ≤ v z) :
    ∃ u : Z → ℚ, (∀ z, 0 ≤ u z) ∧
      (∀ j, ∑ z, u z * a z j = ∑ z, v z * a z j) ∧
      (∑ z, v z * c z) ≤ (∑ z, u z * c z) ∧ posCount u ≤ m := by
  classical
  let P (n : ℕ) := ∃ u : Z → ℚ, (∀ z, 0 ≤ u z) ∧
    (∀ j, ∑ z, u z * a z j = ∑ z, v z * a z j) ∧
    (∑ z, v z * c z) ≤ (∑ z, u z * c z) ∧ posCount u = n
  have hP : ∃ n, P n := ⟨posCount v, v, hv, fun _ => rfl, le_rfl, rfl⟩
  obtain ⟨u, hu, hrows, hobj, hc⟩ := Nat.find_spec hP
  refine ⟨u, hu, hrows, hobj, ?_⟩
  by_contra! hbig
  obtain ⟨d, hdz, hdn, hdr, hdo⟩ := kernel_direction a apos ann c u hbig
  obtain ⟨w, hw, hwr, hwo, hlt⟩ := push_to_boundary a c u d hu hdz hdn hdr hdo
  have hp : P (posCount w) :=
    ⟨w, hw, fun j => (hwr j).trans (hrows j), hobj.trans hwo, rfl⟩
  have hmin := Nat.find_min' hP hp
  omega

section Cover

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Number of block loads exactly equal to the fixed cap. -/
noncomputable def tightCount (B : Fin m → Finset X) (w : X → ℚ) (cap : ℚ) : ℕ :=
  (univ.filter (fun j => ∑ x ∈ B j, w x = cap)).card

/-- Slack coordinates turn inequality feasibility into an equality matrix.
After support reduction, positive point weights plus positive slacks number
at most `m`; therefore the number of positive point weights is at most the
number of saturated blocks. Normalization is intentionally not imposed:
the total point mass is preserved or increased at the original fixed cap. -/
theorem thin_to_active (B : Fin m → Finset X)
    (hcover : ∀ x : X, ∃ j, x ∈ B j)
    (w : X → ℚ) (cap : ℚ) (hw : ∀ x, 0 ≤ w x)
    (hload : ∀ j, ∑ x ∈ B j, w x ≤ cap) :
    ∃ u : X → ℚ, (∀ x, 0 ≤ u x) ∧ (∀ j, ∑ x ∈ B j, u x ≤ cap) ∧
      (∑ x, w x) ≤ (∑ x, u x) ∧ posCount u ≤ tightCount B u cap := by
  classical
  let a : X ⊕ Fin m → Fin m → ℚ := fun z j =>
    match z with
    | .inl x => if x ∈ B j then 1 else 0
    | .inr k => if k = j then 1 else 0
  let c : X ⊕ Fin m → ℚ := Sum.elim (fun _ => 1) (fun _ => 0)
  let v : X ⊕ Fin m → ℚ := Sum.elim w (fun j => cap - ∑ x ∈ B j, w x)
  have apos (z : X ⊕ Fin m) : ∃ j, 0 < a z j := by
    cases z with
    | inl x =>
      obtain ⟨j,hj⟩ := hcover x
      exact ⟨j, by simp [a,hj]⟩
    | inr j => exact ⟨j, by simp [a]⟩
  have ann (z : X ⊕ Fin m) (j : Fin m) : 0 ≤ a z j := by
    cases z <;> simp only [a] <;> split <;> simp
  have hv (z : X ⊕ Fin m) : 0 ≤ v z := by
    cases z with
    | inl x => exact hw x
    | inr j => exact sub_nonneg.mpr (hload j)
  have hsum (A : X ⊕ Fin m → ℚ) (j : Fin m) :
      ∑ z, A z * a z j = (∑ x ∈ B j, A (Sum.inl x)) + A (Sum.inr j) := by
    rw [Fintype.sum_sum_type]
    simp only [a,mul_ite,mul_one,mul_zero,Finset.sum_ite_mem,Finset.univ_inter,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hobj (A : X ⊕ Fin m → ℚ) : ∑ z, A z * c z = ∑ x, A (Sum.inl x) := by
    rw [Fintype.sum_sum_type]
    simp [c]
  obtain ⟨z,hz,hrows,hobjle,hc⟩ := thin_nonnegative_equalities a apos ann c v hv
  let u := fun x => z (Sum.inl x)
  have hslack (j : Fin m) : z (Sum.inr j) = cap - ∑ x ∈ B j, u x := by
    have hh := hrows j
    rw [hsum,hsum] at hh
    simp only [v, Sum.elim_inl, Sum.elim_inr] at hh
    linarith
  have hc' : posCount z = posCount u + posCount (fun j => z (Sum.inr j)) := by
    simp only [posCount, Finset.card_filter, Fintype.sum_sum_type, u]
  have hcn : posCount (fun j => z (Sum.inr j)) + tightCount B u cap = m := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin m))) (fun j => 0 < z (Sum.inr j))
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    have heq : (univ.filter (fun j => ∑ x ∈ B j, u x = cap)) =
        (univ.filter (fun j => ¬0 < z (Sum.inr j))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hslack]
      constructor
      · intro he
        simp [he]
      · intro hn
        linarith [hz (Sum.inr j), hslack j]
    simpa only [posCount, tightCount, heq] using hsplit
  refine ⟨u, fun x => hz (Sum.inl x), ?_, ?_, by omega⟩
  · intro j
    linarith [hz (Sum.inr j), hslack j]
  · rw [hobj,hobj] at hobjle
    exact hobjle

/-- Drop the zero weights after active-set reduction. The continuation
receives a finite set of strictly positive weights, still covering pairs,
with at least the original mass and `card ≤ tightCount`. -/
theorem thin_to_positive_active (B : Fin m → Finset X)
    (hcover : ∀ x y : X, ∃ j, x ∈ B j ∧ y ∈ B j)
    (w : X → ℚ) (cap : ℚ) (hw : ∀ x, 0 ≤ w x)
    (hload : ∀ j, ∑ x ∈ B j, w x ≤ cap) {G : Prop}
    (finish : ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
      ∀ (C : Fin m → Finset Y), (∀ x y : Y, ∃ j, x ∈ C j ∧ y ∈ C j) →
      ∀ (u : Y → ℚ), (∀ y, 0 < u y) → (∀ j, ∑ y ∈ C j, u y ≤ cap) →
      (∑ x, w x) ≤ (∑ y, u y) → Fintype.card Y ≤ tightCount C u cap → G) :
    G := by
  classical
  have hc : ∀ x : X, ∃ j, x ∈ B j := fun x => (hcover x x).imp (fun _ h => h.1)
  obtain ⟨v,hv,hvl,hobj,hcnt⟩ := thin_to_active B hc w cap hw hload
  let Y := {x : X // 0 < v x}
  let C : Fin m → Finset Y := fun j => (B j).subtype (fun x => 0 < v x)
  let u : Y → ℚ := fun y => v y.val
  have hzero (x : X) (hx : ¬0 < v x) : v x = 0 := le_antisymm (le_of_not_gt hx) (hv x)
  have filter_eq (S : Finset X) : (∑ x ∈ S with 0 < v x, v x) = ∑ x ∈ S, v x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : 0 < v x
    · simp [h]
    · simp [hzero x h]
  have hcovC (x y : Y) : ∃ j, x ∈ C j ∧ y ∈ C j := by
    obtain ⟨j,hx,hy⟩ := hcover x.val y.val
    exact ⟨j, Finset.mem_subtype.mpr hx, Finset.mem_subtype.mpr hy⟩
  have hsum : (∑ y : Y, u y) = ∑ x, v x := by
    have hh := Finset.sum_subtype (p := fun x => 0 < v x) (F := inferInstance)
      (univ.filter (fun x => 0 < v x)) (by simp) v
    exact hh.symm.trans (filter_eq univ)
  have hcl j : (∑ y ∈ C j, u y) = ∑ x ∈ B j, v x := by
    change (∑ y ∈ (B j).subtype (fun x => 0 < v x), v y.val) = ∑ x ∈ B j, v x
    rw [Finset.sum_subtype_eq_sum_filter, filter_eq]
  have hct : tightCount C u cap = tightCount B v cap := by
    simp only [tightCount, hcl]
  have hcy : Fintype.card Y = posCount v := Fintype.card_subtype _
  exact finish Y C hcovC u (fun y => y.property)
    (fun j => hcl j ▸ hvl j) (hsum ▸ hobj) ((hcy.trans_le hcnt).trans_eq hct.symm)

/-- The active reduction in the exact scaling used by the proposed
14-block lower bound: mass 69, cap below 21, at most fourteen positive types;
if there are fourteen types then all fourteen blocks attain the cap. -/
theorem reduce_normalized_14 (B : Fin 14 → Finset X)
    (hcover : ∀ x y : X, ∃ j, x ∈ B j ∧ y ∈ B j)
    (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (hload : ∀ j, ∑ x ∈ B j, w x < (7 : ℚ) / 23) {G : Prop}
    (finish : ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
      ∀ (C : Fin 14 → Finset Y), (∀ x y : Y, ∃ j, x ∈ C j ∧ y ∈ C j) →
      ∀ (u : Y → ℚ), (∀ y, 0 < u y) → (∑ y, u y) = 69 →
      ∀ cap : ℚ, cap < 21 → (∀ j, ∑ y ∈ C j, u y ≤ cap) →
      Fintype.card Y ≤ 14 →
      (Fintype.card Y = 14 → ∀ j, ∑ y ∈ C j, u y = cap) → G) :
    G := by
  classical
  obtain ⟨j0,_,hj0⟩ := Finset.exists_max_image (univ : Finset (Fin 14))
    (fun j => ∑ x ∈ B j, w x) ⟨0, Finset.mem_univ _⟩
  let c : ℚ := ∑ x ∈ B j0, w x
  have hc : c < (7 : ℚ) / 23 := hload j0
  have hc0 : 0 ≤ c := Finset.sum_nonneg (fun x _ => hw x)
  have hcmax : ∀ j, ∑ x ∈ B j, w x ≤ c :=
    fun j => hj0 j (Finset.mem_univ _)
  apply thin_to_positive_active B hcover w c hw hcmax
  intro Y _ _ C hcC u hu hcap hmass ht
  let mass : ℚ := ∑ y, u y
  have hm : 1 ≤ mass := h1 ▸ hmass
  have hm0 : 0 < mass := by linarith
  let a : ℚ := 69 / mass
  have ha0 : 0 < a := div_pos (by decide) hm0
  have ha69 : a ≤ 69 := by
    change 69 / mass ≤ 69
    rw [div_le_iff₀ hm0]
    linarith
  let U : Y → ℚ := fun y => a * u y
  have hU (j : Fin 14) : ∑ y ∈ C j, U y = a * (∑ y ∈ C j, u y) := by
    simp only [U, Finset.mul_sum]
  have hU69 : ∑ y, U y = 69 := by
    change (∑ y, a * u y) = 69
    rw [← Finset.mul_sum]
    change 69 / mass * mass = 69
    exact div_mul_cancel₀ _ (ne_of_gt hm0)
  have hlt : a * c < 21 := by
    calc
      a * c ≤ 69 * c := mul_le_mul_of_nonneg_right ha69 hc0
      _ < 21 := by linarith
  have ht14 : tightCount C u c ≤ 14 := by
    have hh := Finset.card_filter_le (univ : Finset (Fin 14))
      (fun j => ∑ y ∈ C j, u y = c)
    simpa [tightCount] using hh
  refine finish Y C hcC U (fun y => mul_pos ha0 (hu y)) hU69 (a*c) hlt
    (fun j => hU j ▸ mul_le_mul_of_nonneg_left (hcap j) (le_of_lt ha0))
    (ht.trans ht14) ?_
  intro hcard j
  have hfull : tightCount C u c = 14 := by omega
  have hfilter : (univ.filter (fun j => ∑ y ∈ C j, u y = c)) = univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin]
    change 14 ≤ tightCount C u c
    omega
  have hj : j ∈ (univ.filter (fun j => ∑ y ∈ C j, u y = c)) := by
    rw [hfilter]
    exact Finset.mem_univ _
  rw [hU, (Finset.mem_filter.mp hj).2]

end Cover

#print axioms thin_nonnegative_equalities
#print axioms thin_to_active
#print axioms thin_to_positive_active
#print axioms reduce_normalized_14

end Step3Active
