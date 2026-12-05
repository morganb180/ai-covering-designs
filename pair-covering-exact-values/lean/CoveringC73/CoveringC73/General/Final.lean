import CoveringC73.Defs

/-!
# From "a covering with `b + 1` blocks exists" and "none with `b` blocks" to the exact covering number
-/

namespace CoveringC73

theorem coveringNumber_eq_of {v k b : ℕ} (hkv : 2 ≤ k ∧ k ≤ v) (hup : Covers v k 2 (b + 1))
    (hlow : ¬ Covers v k 2 b) : coveringNumber v k 2 = b + 1 :=
  le_antisymm (coveringNumber_le hup) (lt_coveringNumber_of_not_covers hkv hlow)

theorem isLeast_of {v k b : ℕ} (hv : 2 ≤ v) (hup : Covers v k 2 (b + 1))
    (hlow : ¬ Covers v k 2 b) : IsLeast {b' | Covers v k 2 b'} (b + 1) := by
  refine ⟨hup, fun b' hb' => ?_⟩
  by_contra hlt
  have hle : b' ≤ b := by omega
  rcases Nat.eq_zero_or_pos b' with h0 | h0
  · subst h0; exact not_covers_zero hv hb'
  · exact hlow (Covers.mono hb' h0 hle)

end CoveringC73
