import CoveringC73.General.Local

/-!
# F3 and the accounting lemma at a low point

Fix a low point `x` (degree `r0`) and let `T` be the `r0` blocks through it. With `H = |NL|` non-low
points, `E = ∑ eps`, `q = ∑_{i ∈ T} (A_i - 1)` (low points other than `x` in the blocks through `x`,
counted with multiplicity) and `D = ∑_{z ∈ NL} lam x z - H` (repeated non-low slots) we prove:

* `v ≤ q + H + 1`   (every other low point is met: `q ≥ L - 1` with `L = v - H`);
* `q + D + H = (k - 1) r0`   (slot count; equivalently `D = L - 1 + s0 - q`);
* `E + D ≤ ∑_{i ∈ T} e_i ≤ E + D (E + 1 - H)`   (accounting lemma), where `e_i` is the total excess of
  the non-low points of block `i`.
-/

open Finset

namespace CoveringC73.Gen

variable {v k b : ℕ} (B : Fin b → Finset (Fin v))
variable (hcard : ∀ i, (B i).card = k)
variable (hcov : ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Blocks through `x`. -/
def thru (x : Fin v) : Finset (Fin b) := univ.filter fun i => x ∈ B i

/-- Non-low repeats at `x`. -/
def dupH (r0 : ℕ) (x : Fin v) : ℕ := ∑ z ∈ NL B r0, lam B x z - (NL B r0).card

include hcard hcov in
theorem accounting {r0 : ℕ} (hk : 1 ≤ k) (hr0 : (k - 1) * (r0 - 1) + 1 < v) (x : Fin v) (hx : x ∉ NL B r0)
    (hE : 1 ≤ ∑ z, eps B r0 z) :
    (thru B x).card = r0 ∧
    (∀ i ∈ thru B x, 1 ≤ (lowIn B r0 i).card) ∧
    1 ≤ (NL B r0).card ∧
    v ≤ ∑ i ∈ thru B x, ((lowIn B r0 i).card - 1) + (NL B r0).card + 1 ∧
    ∑ i ∈ thru B x, ((lowIn B r0 i).card - 1) + dupH B r0 x + (NL B r0).card = (k - 1) * r0 ∧
    ∑ z, eps B r0 z + dupH B r0 x ≤ ∑ i ∈ thru B x, excessIn B r0 i ∧
    ∑ i ∈ thru B x, excessIn B r0 i ≤
      ∑ z, eps B r0 z + dupH B r0 x * (∑ z, eps B r0 z + 1 - (NL B r0).card) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = ∑ z, eps B r0 z := ⟨_, rfl⟩
  rw [← hEdef] at hE ⊢
  obtain ⟨H, hHdef⟩ : ∃ H, H = (NL B r0).card := ⟨_, rfl⟩
  rw [← hHdef]
  have hdx : deg B x = r0 := deg_eq_of_not_NL B hcard hcov hr0 hx
  have hT : (thru B x).card = r0 := hdx
  -- low set
  obtain ⟨Low, hLow⟩ : ∃ S : Finset (Fin v), S = univ.filter (fun z => z ∉ NL B r0) := ⟨_, rfl⟩
  have hxLow : x ∈ Low := by rw [hLow]; simp [hx]
  have hLowcard : Low.card + H = v := by
    rw [hLow, hHdef, NL, add_comm]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin v))) (fun z => r0 < deg B z)
    simpa using this
  -- A_i via star on Low
  have hAi : ∀ i ∈ thru B x, (Low.filter (fun z => z ∈ B i)).card = (lowIn B r0 i).card := by
    intro i _
    congr 1
    rw [hLow, lowIn]; ext z; simp [and_comm]
  have hsumA : ∑ i ∈ thru B x, (lowIn B r0 i).card = ∑ z ∈ Low, lam B x z := by
    rw [star, ← sum_congr rfl hAi]; rfl
  have hA1 : ∀ i ∈ thru B x, 1 ≤ (lowIn B r0 i).card := by
    intro i hi
    refine card_pos.mpr ⟨x, ?_⟩
    rw [lowIn]; exact mem_filter.mpr ⟨(mem_filter.mp hi).2, hx⟩
  have hq : ∑ i ∈ thru B x, ((lowIn B r0 i).card - 1) + r0 = ∑ i ∈ thru B x, (lowIn B r0 i).card := by
    have h' : ∑ i ∈ thru B x, ((lowIn B r0 i).card - 1 + 1) = ∑ i ∈ thru B x, (lowIn B r0 i).card :=
      sum_congr rfl fun i hi => by have := hA1 i hi; omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hT] at h'
    exact h'
  -- split ∑ lam over Low and NL
  have hsplit : ∑ z ∈ Low, lam B x z + ∑ z ∈ NL B r0, lam B x z = k * r0 := by
    have h := sum_filter_not_add_sum_filter (univ : Finset (Fin v)) (fun z => z ∈ NL B r0) (lam B x)
    have hNLf : (univ : Finset (Fin v)).filter (fun z => z ∈ NL B r0) = NL B r0 := by ext; simp
    rw [hNLf, ← hLow, sum_lam_univ B hcard x, hdx] at h
    exact h
  have hLowx : ∑ z ∈ Low, lam B x z = r0 + ∑ z ∈ Low.erase x, lam B x z := by
    rw [← add_sum_erase _ _ hxLow, lam_self, hdx]
  have hLowge : Low.card - 1 ≤ ∑ z ∈ Low.erase x, lam B x z := by
    rw [← card_erase_of_mem hxLow, card_eq_sum_ones]
    exact sum_le_sum fun z hz => lam_pos B hcov x z (ne_of_mem_erase hz).symm
  have hNLge : H ≤ ∑ z ∈ NL B r0, lam B x z := by
    rw [hHdef, card_eq_sum_ones]
    refine sum_le_sum fun z hz => lam_pos B hcov x z ?_
    rintro rfl; exact hx hz
  -- H ≥ 1
  have hH1 : 1 ≤ H := by
    by_contra h0
    have hH0 : NL B r0 = ∅ := by rw [← card_eq_zero]; omega
    have := sum_eps_NL B r0
    rw [hH0, sum_empty] at this
    omega
  -- excess identity
  have hex : ∑ i ∈ thru B x, excessIn B r0 i = ∑ z ∈ NL B r0, lam B x z * eps B r0 z := by
    rw [wstar]
    refine sum_congr rfl fun i _ => ?_
    rw [excessIn, highIn]
    congr 1
    ext z; simp [NL, and_comm]
  have hEN : ∑ z ∈ NL B r0, eps B r0 z = E := by rw [sum_eps_NL, hEdef]
  -- lower bound on the excess sum
  have hlow : ∑ z ∈ NL B r0, (eps B r0 z + lam B x z) ≤ ∑ z ∈ NL B r0, (lam B x z * eps B r0 z + 1) := by
    refine sum_le_sum fun z hz => ?_
    have h1 := eps_pos B hz
    have h2 : 1 ≤ lam B x z := lam_pos B hcov x z (by rintro rfl; exact hx hz)
    nlinarith
  rw [sum_add_distrib, sum_add_distrib, hEN, sum_const, smul_eq_mul, mul_one, ← hHdef] at hlow
  -- upper bound
  have hM : ∀ z ∈ NL B r0, eps B r0 z ≤ E + 1 - H := by
    intro z hz
    have := eps_le_of_NL B r0 hz
    rw [← hEdef, ← hHdef] at this
    omega
  have hup : ∑ z ∈ NL B r0, (lam B x z * eps B r0 z + (E + 1 - H)) ≤
      ∑ z ∈ NL B r0, (eps B r0 z + lam B x z * (E + 1 - H)) := by
    refine sum_le_sum fun z hz => ?_
    have h1 := hM z hz
    have h2 : 1 ≤ lam B x z := lam_pos B hcov x z (by rintro rfl; exact hx hz)
    obtain ⟨M, hMdef⟩ : ∃ M, M = E + 1 - H := ⟨_, rfl⟩
    rw [← hMdef] at h1 ⊢
    obtain ⟨l, hl⟩ : ∃ l, lam B x z = l + 1 := ⟨lam B x z - 1, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, M = eps B r0 z + d := ⟨M - eps B r0 z, by omega⟩
    rw [hl, hd]; ring_nf; nlinarith [Nat.zero_le (l * d)]
  rw [sum_add_distrib, sum_add_distrib, hEN, sum_const, smul_eq_mul, ← sum_mul, ← hHdef] at hup
  have hdup : dupH B r0 x + H = ∑ z ∈ NL B r0, lam B x z := by rw [dupH, ← hHdef]; omega
  refine ⟨hT, hA1, hH1, ?_, ?_, ?_, ?_⟩
  · omega
  · have : (k - 1) * r0 + r0 = k * r0 := by
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hk']; simp [Nat.add_mul]
    omega
  · rw [hex]; omega
  · rw [hex]
    rw [← hdup, Nat.add_mul] at hup
    omega

end CoveringC73.Gen
