import CoveringC73.Defs

/-!
# General degree counting for pair coverings (any `v`, `k`, `b`)

For a family `B : Fin b → Finset (Fin v)` of blocks of size `k` covering all pairs:
`deg x` (blocks through `x`), `lam x z` (blocks through `x` and `z`), the star identities, F1 (`deg ≥ r0`),
the total count `∑ deg = b k`, the excess `eps x = deg x - r0` with `∑ eps = E = b k - v r0`, at most `E`
non-low points, and the existence of a low point when `E < v`.

Domain hypotheses: `2 ≤ k` and the ceiling condition `(k-1)(r0-1) + 1 < v` (so every degree is `≥ r0`).
-/

open Finset

namespace CoveringC73.Gen

/-- Double counting of a relation between two finite sets. -/
lemma dc {ι α : Type*} (s : Finset α) (t : Finset ι) (p : ι → α → Prop)
    [∀ i a, Decidable (p i a)] :
    ∑ a ∈ s, (t.filter fun i => p i a).card = ∑ i ∈ t, (s.filter fun a => p i a).card := by
  simp only [card_filter]
  exact sum_comm

variable {v k b : ℕ} (B : Fin b → Finset (Fin v))

/-- Number of blocks containing `x`. -/
def deg (x : Fin v) : ℕ := (univ.filter fun i => x ∈ B i).card

/-- Number of blocks containing both `x` and `z`. -/
def lam (x z : Fin v) : ℕ := (univ.filter fun i => x ∈ B i ∧ z ∈ B i).card

lemma lam_self (x : Fin v) : lam B x x = deg B x := by
  simp [lam, deg]

lemma lam_pos (hcov : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)
    (x z : Fin v) (h : x ≠ z) : 1 ≤ lam B x z := by
  obtain ⟨i, hx, hz⟩ := hcov x z h
  exact card_pos.mpr ⟨i, by simp [hx, hz]⟩

/-- Weighted star identity: `∑_{z ∈ S} lam x z · w z = ∑_{i ∋ x} ∑_{z ∈ S ∩ B i} w z`. -/
lemma wstar (x : Fin v) (S : Finset (Fin v)) (w : Fin v → ℕ) :
    ∑ z ∈ S, lam B x z * w z =
      ∑ i ∈ univ.filter (fun i => x ∈ B i), ∑ z ∈ S.filter (fun z => z ∈ B i), w z := by
  have h1 : ∀ z, lam B x z * w z = ∑ i, if x ∈ B i ∧ z ∈ B i then w z else 0 := by
    intro z
    rw [lam, card_filter, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ B i
  · simp only [hx, true_and, ite_true]
    rw [sum_filter]
  · simp [hx]

/-- Star identity: `∑_{z ∈ S} lam x z = ∑_{i ∋ x} |S ∩ B i|`. -/
lemma star (x : Fin v) (S : Finset (Fin v)) :
    ∑ z ∈ S, lam B x z =
      ∑ i ∈ univ.filter (fun i => x ∈ B i), (S.filter fun z => z ∈ B i).card := by
  have := wstar B x S (fun _ => 1)
  simpa using this

/-- Swapping a sum over points of a set `P` and blocks through them. -/
lemma swap_sum (P : Finset (Fin v)) (g : Fin b → ℕ) :
    ∑ y ∈ P, ∑ i ∈ univ.filter (fun i => y ∈ B i), g i =
      ∑ i, (P.filter (fun y => y ∈ B i)).card * g i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]

variable (hcard : ∀ i, (B i).card = k)
variable (hcov : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

include hcard in
lemma sum_lam_univ (x : Fin v) : ∑ z, lam B x z = k * deg B x := by
  rw [star]
  have h : ∀ i ∈ univ.filter (fun i => x ∈ B i),
      ((univ : Finset (Fin v)).filter fun z => z ∈ B i).card = k := by
    intro i _
    rw [filter_mem_eq_inter, univ_inter, hcard]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, deg, mul_comm]

include hcard hcov in
/-- `(k-1) · deg x ≥ v - 1`, in the form `deg x + (v - 1) ≤ k · deg x`. -/
lemma deg_bound (x : Fin v) : deg B x + (v - 1) ≤ k * deg B x := by
  have h1 := sum_lam_univ B hcard x
  have h2 : ∑ z, lam B x z = lam B x x + ∑ z ∈ univ.erase x, lam B x z :=
    (add_sum_erase _ _ (mem_univ x)).symm
  have h3 : (univ.erase x).card ≤ ∑ z ∈ univ.erase x, lam B x z := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun z hz => lam_pos B hcov x z (ne_of_mem_erase hz).symm
  have h4 : (univ.erase x).card = v - 1 := by
    rw [card_erase_of_mem (mem_univ _)]; simp
  rw [lam_self] at h2
  omega

include hcard hcov in
/-- F1: every degree is at least `r0` (for `r0` at most the ceiling of `(v-1)/(k-1)`). -/
lemma deg_ge {r0 : ℕ} (hr0 : (k - 1) * (r0 - 1) + 1 < v) (x : Fin v) : r0 ≤ deg B x := by
  have h := deg_bound B hcard hcov x
  by_contra hlt
  have hle : deg B x ≤ r0 - 1 := by omega
  have := Nat.mul_le_mul_left (k - 1) hle
  have hk : k * deg B x = (k - 1) * deg B x + deg B x := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [Nat.add_mul]
  omega

include hcard in
/-- Total incidence count `∑_x deg x = b k`. -/
lemma sum_deg : ∑ x, deg B x = b * k := by
  unfold deg
  rw [dc univ univ (fun i x => x ∈ B i)]
  have h : ∀ i ∈ (univ : Finset (Fin b)),
      ((univ : Finset (Fin v)).filter fun x => x ∈ B i).card = k := by
    intro i _
    rw [filter_mem_eq_inter, univ_inter, hcard]
  rw [sum_congr rfl h]
  simp

/-- Degree excess over `r0`. -/
def eps (r0 : ℕ) (x : Fin v) : ℕ := deg B x - r0

/-- Non-low points: degree `> r0`. -/
def NL (r0 : ℕ) : Finset (Fin v) := univ.filter fun x => r0 < deg B x

lemma mem_NL {r0 : ℕ} {x : Fin v} : x ∈ NL B r0 ↔ r0 < deg B x := by
  simp [NL]

include hcard hcov in
lemma deg_eq_of_not_NL {r0 : ℕ} (hr0 : (k - 1) * (r0 - 1) + 1 < v) {x : Fin v}
    (hx : x ∉ NL B r0) : deg B x = r0 := by
  have := deg_ge B hcard hcov hr0 x
  rw [mem_NL] at hx
  omega

lemma eps_pos {r0 : ℕ} {x : Fin v} (hx : x ∈ NL B r0) : 1 ≤ eps B r0 x := by
  rw [mem_NL] at hx; unfold eps; omega

include hcard hcov in
/-- `∑ deg = v r0 + ∑ eps`. -/
lemma sum_deg_eps {r0 : ℕ} (hr0 : (k - 1) * (r0 - 1) + 1 < v) :
    ∑ x, deg B x = v * r0 + ∑ x, eps B r0 x := by
  have h : ∀ x, deg B x = r0 + eps B r0 x := fun x => by
    have := deg_ge B hcard hcov hr0 x; unfold eps; omega
  simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

include hcard hcov in
/-- `E := ∑ eps = b k - v r0` (and `v r0 ≤ b k`). -/
lemma sum_eps {r0 : ℕ} (hr0 : (k - 1) * (r0 - 1) + 1 < v) :
    ∑ x, eps B r0 x = b * k - v * r0 ∧ v * r0 ≤ b * k := by
  have h1 := sum_deg_eps B hcard hcov hr0
  rw [sum_deg B hcard] at h1
  omega

lemma sum_eps_NL (r0 : ℕ) : ∑ x ∈ NL B r0, eps B r0 x = ∑ x, eps B r0 x := by
  rw [NL, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · unfold eps; omega

lemma card_NL_le_sum (r0 : ℕ) : (NL B r0).card ≤ ∑ x, eps B r0 x := by
  rw [← sum_eps_NL, card_eq_sum_ones]
  exact sum_le_sum fun x hx => eps_pos B hx

include hcard hcov in
/-- F2 (count): at most `E` non-low points. -/
lemma card_NL_le {r0 : ℕ} (hr0 : (k - 1) * (r0 - 1) + 1 < v) :
    (NL B r0).card ≤ b * k - v * r0 := by
  have := card_NL_le_sum B r0
  rw [(sum_eps B hcard hcov hr0).1] at this
  exact this

include hcard hcov in
/-- A low point exists when `E < v`. -/
lemma exists_low {r0 : ℕ} (hr0 : (k - 1) * (r0 - 1) + 1 < v) (hE : b * k - v * r0 < v) :
    ∃ x, x ∉ NL B r0 := by
  by_contra h
  have hsub : (univ : Finset (Fin v)) ⊆ NL B r0 := fun x _ => by
    by_contra hx; exact h ⟨x, hx⟩
  have h1 := card_le_card hsub
  have h2 := card_NL_le B hcard hcov hr0
  simp at h1
  omega

/-- Maximum single excess: `eps z ≤ E + 1 - |NL|` for a non-low `z`. -/
lemma eps_le_of_NL (r0 : ℕ) {z : Fin v} (hz : z ∈ NL B r0) :
    eps B r0 z + ((NL B r0).card - 1) ≤ ∑ x, eps B r0 x := by
  rw [← sum_eps_NL, ← add_sum_erase _ _ hz]
  have : ((NL B r0).erase z).card ≤ ∑ x ∈ (NL B r0).erase z, eps B r0 x := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun x hx => eps_pos B (mem_of_mem_erase hx)
  rw [card_erase_of_mem hz] at this
  omega

end CoveringC73.Gen
