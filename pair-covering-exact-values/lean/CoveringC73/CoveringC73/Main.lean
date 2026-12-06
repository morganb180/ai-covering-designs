import CoveringC73.Upper
import CoveringC73.Lower

/-!
# `C(73,17,2) = 23`

End-to-end: the upper bound is Atzeni's explicit 23-block design (checked by the kernel), the lower bound
is the formalized hand proof that no 22 blocks of size 17 cover all pairs of a 73-set.
-/

namespace CoveringC73

/-- **Main theorem.** The pair covering number `C(73,17,2)` equals `23`. -/
theorem coveringNumber_73_17_2 : coveringNumber 73 17 2 = 23 :=
  le_antisymm coveringNumber_73_17_2_le
    (lt_coveringNumber_of_not_covers (by norm_num) not_covers_73_17_2_22)

/-- Same result phrased without `sInf`: 23 is the least number of blocks of a `(73,17,2)` covering. -/
theorem isLeast_73_17_2 : IsLeast {b | Covers 73 17 2 b} 23 := by
  refine ⟨covers_73_17_2_23, fun b hb => ?_⟩
  by_contra hlt
  have hlt : b ≤ 22 := by omega
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · subst h0; exact not_covers_zero (by norm_num) hb
  · exact not_covers_73_17_2_22 (Covers.mono hb h0 hlt)

end CoveringC73
