import CoveringC73.General.Counting

/-!
# The local lemma (F2) for a general block, and Lagrangian certificates refuting it

For a block `i0` with `A` low points, `h` non-low points of total excess `e`, and for every other block `j`
the numbers `a j`, `c j` of low and non-low points of block `i0` that it contains, we prove (`local_lemma`):

* `0 ≤ a j ≤ A`, `0 ≤ c j ≤ h`, over the `b - 1` other blocks;
* (i)  `∑ a j = (r0 - 1) A`;  (ii) `∑ c j = (r0 - 1) h + e`;
* (iii) `∑ a j (a j + c j) ≤ A (k r0 - v)`  (repeats at the low points of block `i0`);
* (iv) `∑ (a j + c j)² ≤ k (k r0 - v + e)`  (repeats at all points of block `i0`).

These are stated without natural-number subtraction in `LocalFeasible`.
A `Cert` (integer Lagrange multipliers) refutes the system for given `A`, `e` by `cert_sound`.
-/

open Finset

namespace CoveringC73.Gen

/-- The local system (F2) for a block with `A` low and `h` non-low points of total excess `e`. -/
def LocalFeasible (b k v r0 A h e : ℕ) : Prop :=
  ∃ (S : Finset (Fin b)) (a c : Fin b → ℕ), S.card + 1 = b ∧ (∀ j ∈ S, a j ≤ A ∧ c j ≤ h) ∧
    ∑ j ∈ S, a j + A = r0 * A ∧ ∑ j ∈ S, c j + h = r0 * h + e ∧
    ∑ j ∈ S, a j * (a j + c j) + A * v ≤ A * (k * r0) ∧
    ∑ j ∈ S, (a j + c j) * (a j + c j) + k * v ≤ k * (k * r0 + e)

variable {v k b : ℕ} (B : Fin b → Finset (Fin v))

/-- Low points of block `i`. -/
def lowIn (r0 : ℕ) (i : Fin b) : Finset (Fin v) := (B i).filter (fun z => z ∉ NL B r0)
/-- Non-low points of block `i`. -/
def highIn (r0 : ℕ) (i : Fin b) : Finset (Fin v) := (B i).filter (fun z => z ∈ NL B r0)
/-- Total excess of the non-low points of block `i`. -/
def excessIn (r0 : ℕ) (i : Fin b) : ℕ := ∑ z ∈ highIn B r0 i, eps B r0 z

variable (hcard : ∀ i, (B i).card = k)
variable (hcov : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

include hcard in
lemma low_high_card (r0 : ℕ) (i : Fin b) : (lowIn B r0 i).card + (highIn B r0 i).card = k := by
  rw [← hcard i, add_comm]
  exact card_filter_add_card_filter_not _

lemma excess_ge (r0 : ℕ) (i : Fin b) : (highIn B r0 i).card ≤ excessIn B r0 i := by
  rw [excessIn, card_eq_sum_ones]
  exact sum_le_sum fun z hz => eps_pos B (mem_filter.mp hz).2

lemma excess_le (r0 : ℕ) (i : Fin b) : excessIn B r0 i ≤ ∑ x, eps B r0 x := by
  rw [← sum_eps_NL, excessIn]
  apply sum_le_sum_of_subset
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, (mem_NL B).mp (mem_filter.mp hz).2⟩

include hcard hcov in
/-- For any point `y` of block `i0`: `∑_{z ∈ B i0} lam y z + (v - k) ≤ k · deg y`. -/
lemma row_bound (i0 : Fin b) (y : Fin v) (hy : y ∈ B i0) :
    ∑ z ∈ B i0, lam B y z + (v - k) ≤ k * deg B y := by
  have h1 := sum_lam_univ B hcard y
  have h2 := sum_add_sum_compl (B i0) (lam B y)
  have h3 : (B i0)ᶜ.card ≤ ∑ z ∈ (B i0)ᶜ, lam B y z := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun z hz => lam_pos B hcov y z ?_
    rintro rfl; exact (mem_compl.mp hz) hy
  have h4 : (B i0)ᶜ.card = v - k := by rw [card_compl, hcard]; simp
  omega

include hcard hcov in
/-- **Local lemma (F2)** for an arbitrary block `i0`. -/
theorem local_lemma {r0 : ℕ} (hr0 : (k - 1) * (r0 - 1) + 1 < v) (hkv : k ≤ v) (i0 : Fin b) :
    LocalFeasible b k v r0 (lowIn B r0 i0).card (highIn B r0 i0).card (excessIn B r0 i0) := by
  obtain ⟨Lo, hLo⟩ : ∃ L : Finset (Fin v), L = lowIn B r0 i0 := ⟨_, rfl⟩
  obtain ⟨Hi, hHi⟩ : ∃ H : Finset (Fin v), H = highIn B r0 i0 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = excessIn B r0 i0 := ⟨_, rfl⟩
  rw [← hLo, ← hHi, ← he]
  have hAH : Lo.card + Hi.card = k := by rw [hLo, hHi]; exact low_high_card B hcard r0 i0
  obtain ⟨a, ha⟩ : ∃ a : Fin b → ℕ, a = fun i => (Lo.filter (· ∈ B i)).card := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin b → ℕ, c = fun i => (Hi.filter (· ∈ B i)).card := ⟨_, rfl⟩
  have hLoB : ∀ y ∈ Lo, y ∈ B i0 ∧ y ∉ NL B r0 := fun y hy => by
    rw [hLo, lowIn] at hy; exact mem_filter.mp hy
  have hHiB : ∀ y ∈ Hi, y ∈ B i0 ∧ y ∈ NL B r0 := fun y hy => by
    rw [hHi, highIn] at hy; exact mem_filter.mp hy
  -- sums over all blocks
  have hsa_all : ∑ i, a i = r0 * Lo.card := by
    have h := dc Lo univ (fun i y => y ∈ B i)
    have h' : ∀ y ∈ Lo, (univ.filter fun i => y ∈ B i).card = r0 := fun y hy =>
      deg_eq_of_not_NL B hcard hcov hr0 (hLoB y hy).2
    rw [sum_congr rfl h', sum_const, smul_eq_mul, mul_comm] at h
    rw [ha]; exact h.symm
  have hsc_all : ∑ i, c i = r0 * Hi.card + e := by
    have h := dc Hi univ (fun i y => y ∈ B i)
    have h' : ∀ y ∈ Hi, (univ.filter fun i => y ∈ B i).card = r0 + eps B r0 y := fun y hy => by
      have := (mem_NL B).mp (hHiB y hy).2
      show deg B y = r0 + eps B r0 y
      unfold eps; omega
    rw [sum_congr rfl h', sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at h
    rw [hc, he, excessIn, ← hHi]; exact h.symm
  have ha0 : a i0 = Lo.card := by
    simp only [ha]
    rw [filter_true_of_mem]
    intro y hy; exact (hLoB y hy).1
  have hc0 : c i0 = Hi.card := by
    simp only [hc]
    rw [filter_true_of_mem]
    intro y hy; exact (hHiB y hy).1
  have hsplit : ∀ i, ((B i0).filter (· ∈ B i)).card = a i + c i := by
    intro i
    rw [← card_filter_add_card_filter_not (s := (B i0).filter (· ∈ B i)) (· ∈ NL B r0)]
    have e1 : ((B i0).filter (· ∈ B i)).filter (· ∈ NL B r0) = Hi.filter (· ∈ B i) := by
      rw [hHi, highIn]; ext z; simp only [mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
    have e2 : ((B i0).filter (· ∈ B i)).filter (fun z => ¬ z ∈ NL B r0) = Lo.filter (· ∈ B i) := by
      rw [hLo, lowIn]; ext z; simp only [mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
    rw [e1, e2]
    simp only [ha, hc]
    omega
  -- row sums through block i0
  have hrow : ∀ y ∈ B i0,
      ∑ i ∈ univ.filter (fun i => y ∈ B i), (a i + c i) + (v - k) ≤ k * deg B y := by
    intro y hy
    have h := row_bound B hcard hcov i0 y hy
    rw [star] at h
    simp only [hsplit] at h
    exact h
  have hO := add_sum_erase univ a (mem_univ i0)
  have hO2 := add_sum_erase univ c (mem_univ i0)
  have hb : (univ.erase i0).card + 1 = b := by
    rw [card_erase_of_mem (mem_univ _)]; simp; have := i0.pos; omega
  obtain ⟨w, hw⟩ : ∃ w, w = v - k := ⟨_, rfl⟩
  have hwk : w + k = v := by omega
  refine ⟨univ.erase i0, a, c, hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    constructor
    · simp only [ha]; exact card_filter_le _ _
    · simp only [hc]; exact card_filter_le _ _
  · omega
  · omega
  · -- (iii)
    have h : ∑ y ∈ Lo, (∑ i ∈ univ.filter (fun i => y ∈ B i), (a i + c i) + w) ≤
        ∑ y ∈ Lo, k * r0 := by
      refine sum_le_sum fun y hy => ?_
      have := hrow y (hLoB y hy).1
      rw [deg_eq_of_not_NL B hcard hcov hr0 (hLoB y hy).2] at this
      rw [hw]; exact this
    rw [sum_add_distrib, swap_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
    have hsw : ∑ i, (Lo.filter (fun y => y ∈ B i)).card * (a i + c i) =
        ∑ i, a i * (a i + c i) := by simp only [ha]
    rw [hsw, ← add_sum_erase univ _ (mem_univ i0), ha0, hc0, hAH] at h
    have hv : Lo.card * v = Lo.card * k + Lo.card * w := by rw [← Nat.mul_add, add_comm k w, hwk]
    linarith
  · -- (iv)
    have h : ∑ y ∈ B i0, (∑ i ∈ univ.filter (fun i => y ∈ B i), (a i + c i) + w) ≤
        ∑ y ∈ B i0, k * deg B y := by
      refine sum_le_sum fun y hy => ?_
      rw [hw]; exact hrow y hy
    rw [sum_add_distrib, swap_sum, sum_const, smul_eq_mul, ← mul_sum, hcard] at h
    have hsw : ∑ i, ((B i0).filter (fun y => y ∈ B i)).card * (a i + c i) =
        ∑ i, (a i + c i) * (a i + c i) := by simp only [hsplit]
    have hdeg : ∑ y ∈ B i0, deg B y = k * r0 + e := by
      rw [← sum_filter_add_sum_filter_not (B i0) (fun z => z ∈ NL B r0)]
      have hH : ∑ y ∈ (B i0).filter (fun z => z ∈ NL B r0), deg B y = r0 * Hi.card + e := by
        rw [sum_congr rfl (g := fun y => r0 + eps B r0 y) (fun y hy => by
            have := (mem_NL B).mp (mem_filter.mp hy).2
            unfold eps; omega),
          sum_add_distrib, sum_const, smul_eq_mul, hHi, he, excessIn, highIn, mul_comm]
      have hL : ∑ y ∈ (B i0).filter (fun z => z ∉ NL B r0), deg B y = r0 * Lo.card := by
        rw [sum_congr rfl (g := fun _ => r0) (fun y hy =>
            deg_eq_of_not_NL B hcard hcov hr0 (mem_filter.mp hy).2),
          sum_const, smul_eq_mul, hLo, lowIn, mul_comm]
      rw [hH, hL]
      have : r0 * Hi.card + r0 * Lo.card = k * r0 := by rw [← mul_add, add_comm, hAH, mul_comm]
      omega
    rw [hsw, hdeg, ← add_sum_erase univ _ (mem_univ i0), ha0, hc0, hAH] at h
    have hv : k * v = k * k + k * w := by rw [← Nat.mul_add, add_comm k w, hwk]
    linarith

/-- A Lagrangian certificate for the local system at a given `A` (all `e` checked separately). -/
structure Cert where
  A : ℕ
  m1 : ℕ
  m2 : ℕ
  la : ℤ
  lc : ℤ
  β : ℤ
deriving Repr

/-- The per-block Lagrangian `g(a,c) = m1·a(a+c) + m2·(a+c)² − la·a − lc·c`. -/
def Cert.g (C : Cert) (a c : ℕ) : ℤ :=
  (C.m1 : ℤ) * ((a : ℤ) * (a + c)) + (C.m2 : ℤ) * (((a : ℤ) + c) * (a + c)) - C.la * a - C.lc * c

/-- `β ≤ g(a,c)` on the whole box `0 ≤ a ≤ A`, `0 ≤ c ≤ k - A` (checked by enumeration). -/
def Cert.boxOK (k : ℕ) (C : Cert) : Bool :=
  (List.range (C.A + 1)).all fun a => (List.range (k - C.A + 1)).all fun c => decide (C.β ≤ C.g a c)

/-- The summed inequality fails for excess `e`: `(b-1)β > ∑-bound`. -/
def Cert.marginOK (v k b r0 : ℕ) (C : Cert) (e : ℕ) : Bool :=
  let A : ℤ := C.A
  let h : ℤ := (k - C.A : ℕ)
  decide ((C.m1 : ℤ) * (A * (k * r0) - A * v) + (C.m2 : ℤ) * (k * (k * r0 + e) - k * v)
      - C.la * (r0 * A - A) - C.lc * (r0 * h + e - h) < ((b : ℤ) - 1) * C.β)

/-- **Certificate soundness**: a valid certificate refutes the local system. -/
theorem cert_sound {v k b r0 e : ℕ} (C : Cert) (hbox : C.boxOK k = true)
    (hm : C.marginOK v k b r0 e = true) : ¬ LocalFeasible b k v r0 C.A (k - C.A) e := by
  rintro ⟨S, a, c, hS, hbd, h1, h2, h3, h4⟩
  have hper : ∀ j ∈ S, C.β ≤ C.g (a j) (c j) := by
    intro j hj
    have hb := hbd j hj
    simp only [Cert.boxOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hbox
    exact hbox (a j) (by omega) (c j) (by omega)
  have hsum : ∑ j ∈ S, C.β ≤ ∑ j ∈ S, C.g (a j) (c j) := sum_le_sum hper
  rw [sum_const, nsmul_eq_mul] at hsum
  simp only [Cert.g, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  simp only [Cert.marginOK, decide_eq_true_eq] at hm
  have hS' : (S.card : ℤ) = (b : ℤ) - 1 := by omega
  rw [hS'] at hsum
  have h1' : (∑ j ∈ S, (a j : ℤ)) = (r0 : ℤ) * C.A - C.A := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h1; push_cast at this; linarith
  have h2' : (∑ j ∈ S, (c j : ℤ)) = (r0 : ℤ) * ((k - C.A : ℕ) : ℤ) + e - ((k - C.A : ℕ) : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h2; push_cast at this; linarith
  have h3' : (∑ j ∈ S, ((a j : ℤ) * ((a j : ℤ) + c j))) ≤ (C.A : ℤ) * (k * r0) - C.A * v := by
    have := (Nat.cast_le (α := ℤ)).mpr h3; push_cast at this; linarith
  have h4' : (∑ j ∈ S, (((a j : ℤ) + c j) * ((a j : ℤ) + c j))) ≤ (k : ℤ) * (k * r0 + e) - k * v := by
    have := (Nat.cast_le (α := ℤ)).mpr h4; push_cast at this; linarith
  have hm1 := mul_le_mul_of_nonneg_left h3' (Nat.cast_nonneg (α := ℤ) C.m1)
  have hm2 := mul_le_mul_of_nonneg_left h4' (Nat.cast_nonneg (α := ℤ) C.m2)
  rw [h1', h2'] at hsum
  linarith

end CoveringC73.Gen
