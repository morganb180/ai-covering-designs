import CoveringC73.General.Checker

/-!
# The per-point local system (F4) and an extended checker

For a block `i0`, split its points into three classes by excess `eps`:
`P0` (low, `eps = 0`), `P1` (`eps = 1`) and `P2` (`eps ≥ 2`, total excess `T2`).
For a point `y ∈ B i0`, (`row_bound`) gives `∑_{j ≠ i0, y ∈ B j} n_j + v ≤ k · deg y`, where
`n_j = |B i0 ∩ B j|`. Summing this over each class separately (instead of over all of `B i0`, as in
(F2)) gives the system `LocalFeasible4`. It also records `N`, the number of other blocks that meet `P0`.

A `Cert4` is a Lagrangian certificate for this system with an extra integer term `nu · [a ≥ 1]`. Its sum is
`nu · N`, so a family of certificates can split on the integer `N`. This is needed for `C(48,13,2)`.
-/

open Finset

namespace CoveringC73.Gen

/-- The per-point local system (F4), pooled within the three classes. -/
def LocalFeasible4 (b k v r0 A m1 m2 T2 N : ℕ) : Prop :=
  ∃ (S : Finset (Fin b)) (a c1 c2 : Fin b → ℕ), S.card + 1 = b ∧
    (∀ j ∈ S, a j ≤ A ∧ c1 j ≤ m1 ∧ c2 j ≤ m2) ∧
    ∑ j ∈ S, a j + A = r0 * A ∧ ∑ j ∈ S, c1 j + m1 = (r0 + 1) * m1 ∧
    ∑ j ∈ S, c2 j + m2 = r0 * m2 + T2 ∧
    ∑ j ∈ S, a j * (a j + c1 j + c2 j) + A * v ≤ k * (r0 * A) ∧
    ∑ j ∈ S, c1 j * (a j + c1 j + c2 j) + m1 * v ≤ k * ((r0 + 1) * m1) ∧
    ∑ j ∈ S, c2 j * (a j + c1 j + c2 j) + m2 * v ≤ k * (r0 * m2 + T2) ∧
    (S.filter fun j => 1 ≤ a j).card = N

variable {v k b : ℕ} (B : Fin b → Finset (Fin v))

/-- Points of block `i` with excess exactly `t`. -/
def clsEq (r0 t : ℕ) (i : Fin b) : Finset (Fin v) := (B i).filter fun z => eps B r0 z = t
/-- Points of block `i` with excess at least `2`. -/
def cls2 (r0 : ℕ) (i : Fin b) : Finset (Fin v) := (B i).filter fun z => 2 ≤ eps B r0 z
/-- Total excess of `cls2`. -/
def T2In (r0 : ℕ) (i : Fin b) : ℕ := ∑ z ∈ cls2 B r0 i, eps B r0 z

lemma split3 {α : Type*} (s : Finset α) (f g : α → ℕ) :
    ∑ z ∈ s, g z = ∑ z ∈ s.filter (fun z => f z = 0), g z + ∑ z ∈ s.filter (fun z => f z = 1), g z +
      ∑ z ∈ s.filter (fun z => 2 ≤ f z), g z := by
  rw [← sum_filter_add_sum_filter_not s (fun z => f z = 0),
    ← sum_filter_add_sum_filter_not (s.filter fun z => ¬ f z = 0) (fun z => f z = 1),
    filter_filter, filter_filter, add_assoc]
  congr 2
  · exact sum_congr (filter_congr fun z _ => by omega) fun _ _ => rfl
  · exact sum_congr (filter_congr fun z _ => by omega) fun _ _ => rfl

lemma lowIn_eq (r0 : ℕ) (i : Fin b) : lowIn B r0 i = clsEq B r0 0 i := by
  unfold lowIn clsEq; ext z; rw [mem_filter, mem_filter, mem_NL]; unfold eps
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

lemma excessIn_eq (r0 : ℕ) (i : Fin b) :
    excessIn B r0 i = (clsEq B r0 1 i).card + T2In B r0 i := by
  have h1 : excessIn B r0 i = ∑ z ∈ B i, eps B r0 z := by
    rw [excessIn, highIn]
    refine sum_filter_of_ne fun z _ hz => ?_
    rw [mem_NL]; unfold eps at hz; omega
  rw [h1, split3 (B i) (eps B r0) (eps B r0), T2In, cls2, card_eq_sum_ones, clsEq]
  have h0 : ∑ z ∈ (B i).filter (fun z => eps B r0 z = 0), eps B r0 z = 0 :=
    sum_eq_zero fun z hz => (mem_filter.mp hz).2
  have h1' : ∑ z ∈ (B i).filter (fun z => eps B r0 z = 1), eps B r0 z =
      ∑ z ∈ (B i).filter (fun z => eps B r0 z = 1), 1 :=
    sum_congr rfl fun z hz => (mem_filter.mp hz).2
  rw [h0, h1']; ring

lemma card_cls (r0 : ℕ) (i : Fin b) :
    (B i).card = (clsEq B r0 0 i).card + (clsEq B r0 1 i).card + (cls2 B r0 i).card := by
  simp only [card_eq_sum_ones, clsEq, cls2]
  exact split3 (B i) (eps B r0) (fun _ => 1)

lemma two_mul_card_cls2_le (r0 : ℕ) (i : Fin b) : 2 * (cls2 B r0 i).card ≤ T2In B r0 i := by
  rw [T2In, card_eq_sum_ones, mul_sum]
  exact sum_le_sum fun z hz => by have := (mem_filter.mp hz).2; omega

lemma T2In_zero (r0 : ℕ) (i : Fin b) (h : (cls2 B r0 i).card = 0) : T2In B r0 i = 0 := by
  rw [card_eq_zero] at h; rw [T2In, h, sum_empty]

variable (hcard : ∀ i, (B i).card = k)
variable (hcov : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Class count: `∑_{j ≠ i0} |X ∩ B j| + |X| = ∑_{y ∈ X} deg y` for `X ⊆ B i0`. -/
lemma class_count (i0 : Fin b) (X : Finset (Fin v)) (hX : X ⊆ B i0) :
    ∑ j ∈ univ.erase i0, (X.filter (· ∈ B j)).card + X.card = ∑ y ∈ X, deg B y := by
  have h := dc X univ (fun i y => y ∈ B i)
  have h0 : (X.filter (· ∈ B i0)).card = X.card := by
    rw [filter_true_of_mem fun y hy => hX hy]
  rw [← add_sum_erase univ _ (mem_univ i0)] at h
  unfold deg; rw [h, h0]; ring

include hcard hcov in
/-- Class repeat bound: `∑_{j ≠ i0} |X ∩ B j| · n_j + |X| v ≤ k ∑_{y ∈ X} deg y` for `X ⊆ B i0`. -/
lemma class_bound (hkv : k ≤ v) (i0 : Fin b) (X : Finset (Fin v)) (hX : X ⊆ B i0) :
    ∑ j ∈ univ.erase i0, (X.filter (· ∈ B j)).card * ((B i0).filter (· ∈ B j)).card + X.card * v ≤
      k * ∑ y ∈ X, deg B y := by
  have h : ∑ y ∈ X, (∑ i ∈ univ.filter (fun i => y ∈ B i), ((B i0).filter (· ∈ B i)).card + (v - k))
      ≤ ∑ y ∈ X, k * deg B y := by
    refine sum_le_sum fun y hy => ?_
    have := row_bound B hcard hcov i0 y (hX hy)
    rw [star] at this; exact this
  rw [sum_add_distrib, swap_sum, sum_const, smul_eq_mul, ← mul_sum,
    ← add_sum_erase univ _ (mem_univ i0)] at h
  have h0 : (X.filter (· ∈ B i0)).card = X.card := by
    rw [filter_true_of_mem fun y hy => hX hy]
  have h1 : ((B i0).filter (· ∈ B i0)).card = k := by
    rw [filter_true_of_mem fun y hy => hy, hcard]
  rw [h0, h1] at h
  have hv : X.card * v = X.card * k + X.card * (v - k) := by
    rw [← Nat.mul_add]; congr 1; omega
  linarith

include hcard hcov in
/-- **Per-point local lemma (F4)** for an arbitrary block `i0`. -/
theorem local_lemma4 {r0 : ℕ} (hr0 : (k - 1) * (r0 - 1) + 1 < v) (hkv : k ≤ v) (i0 : Fin b) :
    ∃ N, N < b ∧ LocalFeasible4 b k v r0 (clsEq B r0 0 i0).card (clsEq B r0 1 i0).card
      (cls2 B r0 i0).card (T2In B r0 i0) N := by
  set P0 := clsEq B r0 0 i0 with hP0
  set P1 := clsEq B r0 1 i0 with hP1
  set P2 := cls2 B r0 i0 with hP2
  have s0 : P0 ⊆ B i0 := filter_subset _ _
  have s1 : P1 ⊆ B i0 := filter_subset _ _
  have s2 : P2 ⊆ B i0 := filter_subset _ _
  have hdeg : ∀ y, deg B y = r0 + eps B r0 y := fun y => by
    have := deg_ge B hcard hcov hr0 y; unfold eps; omega
  have d0 : ∑ y ∈ P0, deg B y = r0 * P0.card := by
    rw [sum_congr rfl (g := fun _ => r0) (fun y hy => by
      rw [hdeg, (mem_filter.mp hy).2]; rfl), sum_const, smul_eq_mul, mul_comm]
  have d1 : ∑ y ∈ P1, deg B y = (r0 + 1) * P1.card := by
    rw [sum_congr rfl (g := fun _ => r0 + 1) (fun y hy => by
      rw [hdeg, (mem_filter.mp hy).2]), sum_const, smul_eq_mul, mul_comm]
  have d2 : ∑ y ∈ P2, deg B y = r0 * P2.card + T2In B r0 i0 := by
    rw [sum_congr rfl (fun y _ => hdeg y), sum_add_distrib, sum_const, smul_eq_mul, mul_comm]; rfl
  set a : Fin b → ℕ := fun j => (P0.filter (· ∈ B j)).card with ha
  set c1 : Fin b → ℕ := fun j => (P1.filter (· ∈ B j)).card with hc1
  set c2 : Fin b → ℕ := fun j => (P2.filter (· ∈ B j)).card with hc2
  have hn : ∀ j, ((B i0).filter (· ∈ B j)).card = a j + c1 j + c2 j := by
    intro j
    simp only [card_eq_sum_ones, sum_filter, ha, hc1, hc2, hP0, hP1, hP2, clsEq, cls2]
    rw [split3 (B i0) (eps B r0) (fun z => if z ∈ B j then 1 else 0)]
    simp only [sum_filter]
  have hb : (univ.erase i0).card + 1 = b := by
    rw [card_erase_of_mem (mem_univ _)]; simp; have := i0.pos; omega
  refine ⟨((univ.erase i0).filter fun j => 1 ≤ a j).card, ?_, univ.erase i0, a, c1, c2, hb,
    fun j _ => ⟨card_filter_le _ _, card_filter_le _ _, card_filter_le _ _⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact lt_of_le_of_lt (card_filter_le _ _) (by omega)
  · have := class_count B i0 P0 s0; rw [d0] at this; exact this
  · have := class_count B i0 P1 s1; rw [d1] at this; exact this
  · have := class_count B i0 P2 s2; rw [d2] at this; exact this
  · have := class_bound B hcard hcov hkv i0 P0 s0; simp only [hn, d0] at this; exact this
  · have := class_bound B hcard hcov hkv i0 P1 s1; simp only [hn, d1] at this; exact this
  · have := class_bound B hcard hcov hkv i0 P2 s2; simp only [hn, d2] at this; exact this

/-- A per-point Lagrangian certificate for the profile `(A, m2)`, valid for `N ∈ [Nlo, Nhi]`. -/
structure Cert4 where
  A : ℕ
  m2 : ℕ
  Nlo : ℕ
  Nhi : ℕ
  mua : ℕ
  mu1 : ℕ
  mu2 : ℕ
  la : ℤ
  l1 : ℤ
  l2 : ℤ
  nu : ℤ
  β : ℤ
deriving Repr

/-- `g = mua·a n + mu1·c1 n + mu2·c2 n − la a − l1 c1 − l2 c2 + nu [a ≥ 1]`, with `n = a + c1 + c2`. -/
def Cert4.g (C : Cert4) (a c1 c2 : ℕ) : ℤ :=
  let n : ℤ := (a : ℤ) + c1 + c2
  (C.mua : ℤ) * ((a : ℤ) * n) + (C.mu1 : ℤ) * ((c1 : ℤ) * n) + (C.mu2 : ℤ) * ((c2 : ℤ) * n)
    - C.la * a - C.l1 * c1 - C.l2 * c2 + C.nu * (if 1 ≤ a then 1 else 0)

/-- `β ≤ g` on the box `a ≤ A`, `c1 ≤ k - A - m2`, `c2 ≤ m2`. -/
def Cert4.boxOK (k : ℕ) (C : Cert4) : Bool :=
  (List.range (C.A + 1)).all fun a => (List.range (k - C.A - C.m2 + 1)).all fun c1 =>
    (List.range (C.m2 + 1)).all fun c2 => decide (C.β ≤ C.g a c1 c2)

/-- The summed inequality fails at excess `e` and count `N`. -/
def Cert4.marginOK (v k b r0 : ℕ) (C : Cert4) (e N : ℕ) : Bool :=
  let A : ℤ := C.A
  let m2 : ℤ := C.m2
  let m1 : ℤ := (k - C.A - C.m2 : ℕ)
  let T2 : ℤ := (e - (k - C.A - C.m2) : ℕ)
  decide ((C.mua : ℤ) * (k * (r0 * A) - A * v) + (C.mu1 : ℤ) * (k * ((r0 + 1) * m1) - m1 * v)
      + (C.mu2 : ℤ) * (k * (r0 * m2 + T2) - m2 * v)
      - C.la * (r0 * A - A) - C.l1 * (r0 * m1) - C.l2 * (r0 * m2 + T2 - m2) + C.nu * N
      < ((b : ℤ) - 1) * C.β)

/-- **Soundness of `Cert4`.** -/
theorem cert4_sound {v k b r0 e N m1 T2 : ℕ} (C : Cert4) (hbox : C.boxOK k = true)
    (hm : C.marginOK v k b r0 e N = true) (hk : C.A + m1 + C.m2 = k) (he : m1 + T2 = e) :
    ¬ LocalFeasible4 b k v r0 C.A m1 C.m2 T2 N := by
  rintro ⟨S, a, c1, c2, hS, hbd, h1, h2, h3, h4, h5, h6, hN⟩
  have hm1 : k - C.A - C.m2 = m1 := by omega
  have hT2 : e - (k - C.A - C.m2) = T2 := by omega
  have hper : ∀ j ∈ S, C.β ≤ C.g (a j) (c1 j) (c2 j) := by
    intro j hj
    have hb := hbd j hj
    simp only [Cert4.boxOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hbox
    exact hbox (a j) (by omega) (c1 j) (by omega) (c2 j) (by omega)
  have hsum : ∑ j ∈ S, C.β ≤ ∑ j ∈ S, C.g (a j) (c1 j) (c2 j) := sum_le_sum hper
  have hind : ∑ j ∈ S, (if 1 ≤ a j then (1 : ℤ) else 0) = N := by
    rw [sum_boole, hN]
  rw [sum_const, nsmul_eq_mul] at hsum
  simp only [Cert4.g, sum_sub_distrib, sum_add_distrib, ← mul_sum, hind] at hsum
  have hT2' : e - m1 = T2 := by omega
  simp only [Cert4.marginOK, decide_eq_true_eq, hm1, hT2'] at hm
  have hS' : (S.card : ℤ) = (b : ℤ) - 1 := by omega
  rw [hS'] at hsum
  have h1' : (∑ j ∈ S, (a j : ℤ)) = (r0 : ℤ) * C.A - C.A := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h1; push_cast at this; linarith
  have h2' : (∑ j ∈ S, (c1 j : ℤ)) = (r0 : ℤ) * m1 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h2; push_cast at this; linarith
  have h3' : (∑ j ∈ S, (c2 j : ℤ)) = (r0 : ℤ) * C.m2 + T2 - C.m2 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h3; push_cast at this; linarith
  have h4' : (∑ j ∈ S, ((a j : ℤ) * ((a j : ℤ) + c1 j + c2 j))) ≤ (k : ℤ) * (r0 * C.A) - C.A * v := by
    have := (Nat.cast_le (α := ℤ)).mpr h4; push_cast at this; linarith
  have h5' : (∑ j ∈ S, ((c1 j : ℤ) * ((a j : ℤ) + c1 j + c2 j))) ≤ (k : ℤ) * ((r0 + 1) * m1) - m1 * v := by
    have := (Nat.cast_le (α := ℤ)).mpr h5; push_cast at this; linarith
  have h6' : (∑ j ∈ S, ((c2 j : ℤ) * ((a j : ℤ) + c1 j + c2 j))) ≤ (k : ℤ) * (r0 * C.m2 + T2) - C.m2 * v := by
    have := (Nat.cast_le (α := ℤ)).mpr h6; push_cast at this; linarith
  have hma := mul_le_mul_of_nonneg_left h4' (Nat.cast_nonneg (α := ℤ) C.mua)
  have hm1' := mul_le_mul_of_nonneg_left h5' (Nat.cast_nonneg (α := ℤ) C.mu1)
  have hm2' := mul_le_mul_of_nonneg_left h6' (Nat.cast_nonneg (α := ℤ) C.mu2)
  rw [h1', h2', h3'] at hsum
  linarith

end CoveringC73.Gen
