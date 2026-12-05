import CoveringC73.Defs

/-!
# Lower bound: no 22 blocks of size 17 cover all pairs of a 73-set

A formalization of the hand proof in `pair_gaps/c73_17_2/PROOF.md`, working directly from the definition
`Covers 73 17 2 22`. Notation, for a family `B : Fin 22 → Finset (Fin 73)`:

* `deg x` = number of blocks containing `x`;
* `lam x z` = number of blocks containing both `x` and `z` (so `lam x x = deg x`);
* `NL` = the set of *non-low* points, those with `deg ≥ 6`; a *low* point has `deg = 5`.

Steps:
1. `sum_lam_univ`: `∑_z lam x z = 17 · deg x` (double counting), hence `deg x ≥ 5` (`deg_ge`).
2. `sum_deg`: `∑_x deg x = 22 · 17 = 374 = 73 · 5 + 9`, hence at most 9 non-low points (`card_NL_le`).
3. `local_lemma`: every block contains at least 4 non-low points. Suppose block `i0` has `A` low and
   `h ≤ 3` non-low points (so `A ≥ 14`). For the 21 other blocks `j` let `a_j`, `c_j` count the low and
   non-low points of block `i0` they contain. Then (i) `∑ a_j = 4A`, (ii) `∑ c_j ≥ 5h`, `c_j ≤ h`, and
   (iii) `∑ a_j (a_j + c_j) ≤ 12A` (each low `y` in block `i0` has `∑_{z ∈ B i0} lam y z ≤ 85 - 56 = 29`).
   Since `a² + a c ≥ 5a - 6 + c` for naturals with `c ≤ 6`, summing gives `20A + 5h ≤ 12A + 126`,
   impossible for `A + h = 17`, `h ≤ 3`.
   (This replaces the balanced-minimum / case-by-`m` analysis of PROOF.md by one linear bound; the bound
   `a² ≥ 5a - 6` is `(a-2)(a-3) ≥ 0`.)
4. `no_cover_22`: take a low point `x`. Its 5 blocks hold `≥ 5 · 4 = 20` non-low incidences by step 3,
   but `∑_{z ∈ NL} lam x z ≤ 85 - 5 - (72 - |NL|) ≤ 17` by step 2. Contradiction.
-/

open Finset

namespace CoveringC73
namespace Lower

/-- Double counting of a relation between two finite sets. -/
lemma dc {ι α : Type*} (s : Finset α) (t : Finset ι) (p : ι → α → Prop)
    [∀ i a, Decidable (p i a)] :
    ∑ a ∈ s, (t.filter fun i => p i a).card = ∑ i ∈ t, (s.filter fun a => p i a).card := by
  simp only [card_filter]
  exact sum_comm

/-- Elementary inequality behind the local lemma: `a² + a c ≥ 5a - 6 + c` when `c ≤ 6`. -/
lemma key_ineq (a c : ℕ) (hc : c ≤ 6) : 5 * a + c ≤ a * (a + c) + 6 := by
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a <;> omega
  · nlinarith [Nat.zero_le c]

variable (B : Fin 22 → Finset (Fin 73))

/-- Number of blocks containing `x`. -/
def deg (x : Fin 73) : ℕ := (univ.filter fun i => x ∈ B i).card

/-- Number of blocks containing both `x` and `z`. -/
def lam (x z : Fin 73) : ℕ := (univ.filter fun i => x ∈ B i ∧ z ∈ B i).card

/-- Non-low points: degree at least 6. -/
def NL : Finset (Fin 73) := univ.filter fun x => 6 ≤ deg B x

lemma lam_self (x : Fin 73) : lam B x x = deg B x := by
  simp [lam, deg]

lemma lam_pos (hcov : ∀ x y : Fin 73, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)
    (x z : Fin 73) (h : x ≠ z) : 1 ≤ lam B x z := by
  obtain ⟨i, hx, hz⟩ := hcov x z h
  exact card_pos.mpr ⟨i, by simp [hx, hz]⟩

/-- Star identity: `∑_{z ∈ S} lam x z = ∑_{i ∋ x} |B i ∩ S|`. -/
lemma star (x : Fin 73) (S : Finset (Fin 73)) :
    ∑ z ∈ S, lam B x z =
      ∑ i ∈ univ.filter (fun i => x ∈ B i), (S.filter fun z => z ∈ B i).card := by
  unfold lam
  rw [dc S univ (fun i z => x ∈ B i ∧ z ∈ B i), sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ B i <;> simp [hx]

variable (hcard : ∀ i, (B i).card = 17)
variable (hcov : ∀ x y : Fin 73, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

include hcard in
lemma sum_lam_univ (x : Fin 73) : ∑ z, lam B x z = 17 * deg B x := by
  rw [star]
  have h : ∀ i ∈ univ.filter (fun i => x ∈ B i),
      ((univ : Finset (Fin 73)).filter fun z => z ∈ B i).card = 17 := by
    intro i _
    rw [filter_mem_eq_inter, univ_inter, hcard]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, deg, mul_comm]

include hcard hcov in
/-- Step 1 (F1): every point lies in at least 5 blocks. -/
lemma deg_ge (x : Fin 73) : 5 ≤ deg B x := by
  have h1 := sum_lam_univ B hcard x
  have h2 : ∑ z, lam B x z = lam B x x + ∑ z ∈ univ.erase x, lam B x z :=
    (add_sum_erase _ _ (mem_univ x)).symm
  have h3 : (univ.erase x).card ≤ ∑ z ∈ univ.erase x, lam B x z := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun z hz => lam_pos B hcov x z (ne_of_mem_erase hz).symm
  have h4 : (univ.erase x).card = 72 := by
    rw [card_erase_of_mem (mem_univ _)]; simp
  rw [lam_self] at h2
  omega

include hcard in
/-- Step 2: total incidence count `∑_x deg x = 22 · 17 = 374`. -/
lemma sum_deg : ∑ x, deg B x = 374 := by
  unfold deg
  rw [dc univ univ (fun i x => x ∈ B i)]
  have h : ∀ i ∈ (univ : Finset (Fin 22)),
      ((univ : Finset (Fin 73)).filter fun x => x ∈ B i).card = 17 := by
    intro i _
    rw [filter_mem_eq_inter, univ_inter, hcard]
  rw [sum_congr rfl h]
  simp

include hcard hcov in
/-- Step 2 (F2): at most 9 non-low points. -/
lemma card_NL_le : (NL B).card ≤ 9 := by
  rw [NL, card_filter]
  have h : ∀ x, 5 + (if 6 ≤ deg B x then 1 else 0) ≤ deg B x := by
    intro x
    have := deg_ge B hcard hcov x
    split_ifs with h6 <;> omega
  have := sum_le_sum (fun x (_ : x ∈ (univ : Finset (Fin 73))) => h x)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_deg B hcard] at this
  omega

include hcard hcov in
lemma deg_of_not_NL {x : Fin 73} (hx : x ∉ NL B) : deg B x = 5 := by
  have := deg_ge B hcard hcov x
  simp only [NL, mem_filter, mem_univ, true_and, not_le] at hx
  omega

include hcard hcov in
/-- A low point exists. -/
lemma exists_low : ∃ x, x ∉ NL B := by
  by_contra h
  have hsub : (univ : Finset (Fin 73)) ⊆ NL B := fun x _ => by
    by_contra hx; exact h ⟨x, hx⟩
  have h1 := card_le_card hsub
  have h2 := card_NL_le B hcard hcov
  simp at h1
  omega

include hcard hcov in
/-- Step 3 (F3, local lemma): every block contains at least 4 non-low points. -/
lemma local_lemma (i0 : Fin 22) : 4 ≤ ((B i0).filter (· ∈ NL B)).card := by
  by_contra hlt
  obtain ⟨Hi, hHi⟩ : ∃ H : Finset (Fin 73), H = (B i0).filter (· ∈ NL B) := ⟨_, rfl⟩
  obtain ⟨Lo, hLo⟩ : ∃ L : Finset (Fin 73), L = (B i0).filter (fun z => ¬ z ∈ NL B) := ⟨_, rfl⟩
  rw [← hHi] at hlt
  have hH3 : Hi.card ≤ 3 := by omega
  have hAH : Hi.card + Lo.card = 17 := by
    rw [← hcard i0, hHi, hLo]; exact card_filter_add_card_filter_not _
  obtain ⟨a, ha⟩ : ∃ a : Fin 22 → ℕ, a = fun i => (Lo.filter (· ∈ B i)).card := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 22 → ℕ, c = fun i => (Hi.filter (· ∈ B i)).card := ⟨_, rfl⟩
  -- (i)
  have hsa : ∑ i, a i = 5 * Lo.card := by
    have h := dc Lo univ (fun i y => y ∈ B i)
    have h' : ∀ y ∈ Lo, (univ.filter fun i => y ∈ B i).card = 5 := by
      intro y hy
      rw [hLo] at hy
      exact deg_of_not_NL B hcard hcov (mem_filter.mp hy).2
    rw [sum_congr rfl h', sum_const, smul_eq_mul, mul_comm] at h
    rw [ha]; exact h.symm
  -- (ii)
  have hsc : 6 * Hi.card ≤ ∑ i, c i := by
    have h := dc Hi univ (fun i y => y ∈ B i)
    have h' : ∀ y ∈ Hi, 6 ≤ (univ.filter fun i => y ∈ B i).card := by
      intro y hy
      rw [hHi] at hy
      have := (mem_filter.mp hy).2
      rw [NL, mem_filter] at this
      exact this.2
    have h'' := sum_le_sum h'
    rw [sum_const, smul_eq_mul, h] at h''
    rw [hc]; linarith
  have ha0 : a i0 = Lo.card := by
    simp only [ha]
    rw [filter_true_of_mem]
    intro y hy; rw [hLo] at hy; exact (mem_filter.mp hy).1
  have hc0 : c i0 = Hi.card := by
    simp only [hc]
    rw [filter_true_of_mem]
    intro y hy; rw [hHi] at hy; exact (mem_filter.mp hy).1
  have hcle : ∀ i, c i ≤ Hi.card := fun i => by simp only [hc]; exact card_filter_le _ _
  have hsplit : ∀ i, ((B i0).filter (· ∈ B i)).card = a i + c i := by
    intro i
    rw [← card_filter_add_card_filter_not (s := (B i0).filter (· ∈ B i)) (· ∈ NL B)]
    have e1 : ((B i0).filter (· ∈ B i)).filter (· ∈ NL B) = Hi.filter (· ∈ B i) := by
      rw [hHi]; ext z; simp only [mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
    have e2 : ((B i0).filter (· ∈ B i)).filter (fun z => ¬ z ∈ NL B) = Lo.filter (· ∈ B i) := by
      rw [hLo]; ext z; simp only [mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
    rw [e1, e2]
    simp only [ha, hc]
    omega
  -- (iii), per low point of block i0
  have hrow : ∀ y ∈ Lo, ∑ i ∈ univ.filter (fun i => y ∈ B i), (a i + c i) ≤ 29 := by
    intro y hy
    rw [hLo] at hy
    have hyB : y ∈ B i0 := (mem_filter.mp hy).1
    have hdy := deg_of_not_NL B hcard hcov (mem_filter.mp hy).2
    have h1 := sum_lam_univ B hcard y
    have h2 := sum_add_sum_compl (B i0) (lam B y)
    have h3 : (B i0)ᶜ.card ≤ ∑ z ∈ (B i0)ᶜ, lam B y z := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun z hz => lam_pos B hcov y z ?_
      rintro rfl; exact (mem_compl.mp hz) hyB
    have h4 : (B i0)ᶜ.card = 56 := by rw [card_compl, hcard]; simp
    have h5 := star B y (B i0)
    simp only [hsplit] at h5
    omega
  -- (iii), summed
  have hiii : ∑ i, a i * (a i + c i) ≤ 29 * Lo.card := by
    have h := sum_le_sum hrow
    rw [sum_const, smul_eq_mul, mul_comm] at h
    calc ∑ i, a i * (a i + c i)
        = ∑ y ∈ Lo, ∑ i ∈ univ.filter (fun i => y ∈ B i), (a i + c i) := by
          simp only [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul]
          simp only [ha]
      _ ≤ 29 * Lo.card := h
  -- separate block i0 from the other 21
  have hO : (univ.erase i0).card = 21 := by
    rw [card_erase_of_mem (mem_univ _)]; simp
  have e1 := add_sum_erase univ a (mem_univ i0)
  have e2 := add_sum_erase univ c (mem_univ i0)
  have e3 := add_sum_erase univ (fun i => a i * (a i + c i)) (mem_univ i0)
  have hk : ∑ i ∈ univ.erase i0, (5 * a i + c i) ≤
      ∑ i ∈ univ.erase i0, (a i * (a i + c i) + 6) :=
    sum_le_sum fun i _ => key_ineq (a i) (c i) (by have := hcle i; omega)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, hO, smul_eq_mul] at hk
  rw [ha0, hc0] at e3
  have e4 : Lo.card * (Lo.card + Hi.card) = Lo.card * 17 := by rw [add_comm, hAH]
  rw [e4] at e3
  omega

include hcard hcov in
/-- The main combinatorial fact: no family of 22 blocks of size 17 covers all pairs of `Fin 73`. -/
theorem no_family : False := by
  obtain ⟨x, hx⟩ := exists_low B hcard hcov
  have hdx := deg_of_not_NL B hcard hcov hx
  -- lower estimate on non-low incidences through x
  have hlow : 20 ≤ ∑ z ∈ NL B, lam B x z := by
    rw [star]
    have h : ∀ i ∈ univ.filter (fun i => x ∈ B i), 4 ≤ ((NL B).filter fun z => z ∈ B i).card := by
      intro i _
      have := local_lemma B hcard hcov i
      rwa [filter_mem_eq_inter, inter_comm, ← filter_mem_eq_inter]
    have h' := sum_le_sum h
    rw [sum_const, smul_eq_mul] at h'
    simp only [deg] at hdx
    rw [hdx] at h'
    omega
  -- upper estimate
  have h1 := sum_lam_univ B hcard x
  have h2 := sum_add_sum_compl (NL B) (lam B x)
  have hxc : x ∈ (NL B)ᶜ := mem_compl.mpr hx
  have h3 := add_sum_erase (NL B)ᶜ (lam B x) hxc
  have h4 : ((NL B)ᶜ.erase x).card ≤ ∑ z ∈ (NL B)ᶜ.erase x, lam B x z := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun z hz => lam_pos B hcov x z (ne_of_mem_erase hz).symm
  have h5 : ((NL B)ᶜ.erase x).card = 73 - (NL B).card - 1 := by
    rw [card_erase_of_mem hxc, card_compl]; simp
  have h6 := card_NL_le B hcard hcov
  rw [lam_self] at h3
  omega

end Lower

/-- `¬ Covers 73 17 2 22`: there is no covering of the pairs of a 73-set by 22 blocks of size 17. -/
theorem not_covers_73_17_2_22 : ¬ Covers 73 17 2 22 := by
  rintro ⟨B, hB⟩
  obtain ⟨hcard, hcov⟩ := (isCovering_two_iff B).mp hB
  exact Lower.no_family B hcard hcov

end CoveringC73
