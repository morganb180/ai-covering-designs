import ReconstructionArithmetic

open ReconstructionArithmetic
namespace ReconstructionClosure

/-- Each column outside the special labels needs an integral baseline of
enlarged-class low and high incidences once the capped classes are counted. -/
theorem outside_integral_floor (q t p h : ℕ) (hq : 2 ≤ q)
    (lowMass highMass : ℚ)
    (hl : lowMass ≤ (p:ℚ)*lowCap (q:ℚ))
    (hh : highMass ≤ 2*(h:ℚ)*lowCap (q:ℚ))
    (ht : ((t:ℚ)+1)*lowCap (q:ℚ)+1 ≤ lowMass+highMass) :
    t+2 ≤ p+2*h := by
  by_contra hn
  have H : (p:ℚ)+2*(h:ℚ) ≤ (t:ℚ)+1 := by exact_mod_cast (show p+2*h≤t+1 by omega)
  have hq' : (2:ℚ) ≤ (q:ℚ) := by exact_mod_cast hq
  have U : 0 ≤ lowCap (q:ℚ) := by unfold lowCap; linarith
  have HM := mul_le_mul_of_nonneg_right H U
  linarith

/-- Summing the outside column size bound forces the exact low and high
counts. The incidence-sum premise is not part of this arithmetic theorem. -/
theorem canonical_counts (q k h t : ℕ) (hq : 2 ≤ q)
    (hs : h+k ≤ q)
    (hcount : q*q*(t+2) ≤ q*(q*t+k)+2*q*h) :
    k=0 ∧ h=q := by
  have hi : q*(q*t+2*q) ≤ q*(q*t+(k+2*h)) := by
    simpa [Nat.mul_add,Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_left_comm, Nat.add_comm] using hcount
  have hpos : 0 < q := by omega
  have hh : q*t+2*q ≤ q*t+(k+2*h) := Nat.le_of_mul_le_mul_left hi hpos
  omega

#print axioms outside_integral_floor
#print axioms canonical_counts
end ReconstructionClosure
