import Mathlib

/-!
# Covering designs and covering numbers

Convention (indexed family): a covering design with `b` blocks on the point set `Fin v` is a function
`B : Fin b → Finset (Fin v)`. Distinct indices may carry equal blocks, so repeated blocks are allowed.
Every block has size **exactly** `k`, and every `t`-subset of `Fin v` lies in at least one block.

The covering number `C(v,k,t)` is `sInf {b | a covering with b blocks exists}`. We prove the set is
nonempty whenever `t ≤ k ≤ v` (so the infimum is a genuine minimum) and that it is upward closed for `b ≥ 1`
(padding by repeating block `0`).
-/

open Finset

namespace CoveringC73

/-- `B` is a `(v,k,t)` covering design with `b` blocks (indexed family, blocks of size exactly `k`). -/
def IsCovering (v k t b : ℕ) (B : Fin b → Finset (Fin v)) : Prop :=
  (∀ i, (B i).card = k) ∧ ∀ T : Finset (Fin v), T.card = t → ∃ i, T ⊆ B i

/-- A `(v,k,t)` covering design with exactly `b` blocks exists. -/
def Covers (v k t b : ℕ) : Prop := ∃ B : Fin b → Finset (Fin v), IsCovering v k t b B

/-- The covering number `C(v,k,t)`: the least `b` for which a covering with `b` blocks exists. -/
noncomputable def coveringNumber (v k t : ℕ) : ℕ := sInf {b | Covers v k t b}

/-- Well-posedness: for `t ≤ k ≤ v` a covering exists (take all `k`-subsets as blocks). -/
theorem covers_exists {v k t : ℕ} (htk : t ≤ k) (hkv : k ≤ v) :
    ∃ b, Covers v k t b := by
  classical
  let S : Finset (Finset (Fin v)) := powersetCard k univ
  refine ⟨S.card, fun i => (S.equivFin.symm i).1, ?_, ?_⟩
  · intro i
    have h := (S.equivFin.symm i).2
    exact (mem_powersetCard.mp h).2
  · intro T hT
    obtain ⟨U, hTU, hU⟩ := exists_superset_card_eq (s := T) (n := k) (by omega)
      (by simpa using hkv)
    have hUS : U ∈ S := mem_powersetCard.mpr ⟨subset_univ _, hU⟩
    refine ⟨S.equivFin ⟨U, hUS⟩, ?_⟩
    simpa using hTU

theorem coveringNumber_spec {v k t : ℕ} (htk : t ≤ k) (hkv : k ≤ v) :
    Covers v k t (coveringNumber v k t) :=
  Nat.sInf_mem (s := {b | Covers v k t b}) (covers_exists htk hkv)

theorem coveringNumber_le {v k t b : ℕ} (h : Covers v k t b) : coveringNumber v k t ≤ b :=
  Nat.sInf_le h

/-- Padding: from a covering with `b ≥ 1` blocks we get one with any `b' ≥ b` blocks, by repeating block `0`.
This is where the indexed-family convention (repeated blocks allowed) is used. -/
theorem Covers.mono {v k t b b' : ℕ} (h : Covers v k t b) (hb : 0 < b) (hbb' : b ≤ b') :
    Covers v k t b' := by
  obtain ⟨B, hcard, hcov⟩ := h
  refine ⟨fun i => if hi : i.val < b then B ⟨i.val, hi⟩ else B ⟨0, hb⟩, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < b <;> simp [hi, hcard]
  · intro T hT
    obtain ⟨i, hi⟩ := hcov T hT
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    simpa [i.isLt] using hi

/-- For `t = 2` the covering condition says every pair of distinct points lies in a common block. -/
theorem isCovering_two_iff {v k b : ℕ} (B : Fin b → Finset (Fin v)) :
    IsCovering v k 2 b B ↔
      (∀ i, (B i).card = k) ∧ ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  constructor
  · rintro ⟨hc, hcov⟩
    refine ⟨hc, fun x y hxy => ?_⟩
    obtain ⟨i, hi⟩ := hcov {x, y} (card_pair hxy)
    exact ⟨i, hi (by simp), hi (by simp)⟩
  · rintro ⟨hc, hcov⟩
    refine ⟨hc, fun T hT => ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hT
    obtain ⟨i, hx, hy⟩ := hcov x y hxy
    exact ⟨i, by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption⟩

/-- With at least two points, zero blocks cannot cover all pairs. -/
theorem not_covers_zero {v k : ℕ} (hv : 2 ≤ v) : ¬ Covers v k 2 0 := by
  rintro ⟨B, h⟩
  obtain ⟨_, hcov⟩ := (isCovering_two_iff B).mp h
  obtain ⟨i, _⟩ := hcov ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  exact i.elim0

/-- The key reduction: if no covering with `b` blocks exists (and `b ≥ 0`, `v ≥ 2`), then `C(v,k,2) > b`. -/
theorem lt_coveringNumber_of_not_covers {v k b : ℕ} (hkv : 2 ≤ k ∧ k ≤ v)
    (h : ¬ Covers v k 2 b) : b < coveringNumber v k 2 := by
  by_contra hle
  have hle : coveringNumber v k 2 ≤ b := Nat.le_of_not_lt hle
  have hspec := coveringNumber_spec (t := 2) hkv.1 hkv.2
  have hpos : 0 < coveringNumber v k 2 := by
    rcases Nat.eq_zero_or_pos (coveringNumber v k 2) with h0 | h0
    · rw [h0] at hspec; exact absurd hspec (not_covers_zero (by omega))
    · exact h0
  exact h (hspec.mono hpos hle)

end CoveringC73
