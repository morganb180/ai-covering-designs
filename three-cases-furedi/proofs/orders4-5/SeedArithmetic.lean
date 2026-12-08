import LinearSeed

namespace SeedArithmetic

/-- Arithmetic connector once the incidence argument pays for high-free tight
labels. Nothing about geometric completion is assumed here. -/
theorem q4_close (M g f : ℕ) (t H B D : ℚ)
    (hlo : 18 ≤ M) (hh : M+g+f ≤ 22)
    (ht : 152 ≤ t)
    (hD : D = 7*(M:ℚ)-(t-H))
    (hrep : 14*((M:ℚ)-15) ≤ 5*D)
    (hB : 0 ≤ B ∧ B ≤ 32-H)
    (hG : H-B ≤ (64/5)*(g:ℚ))
    (hB0 : f=0 → B=0)
    (hfree : f=0 → 0 < g →
      13*((M:ℚ)+(g:ℚ)-1-5*(g:ℚ)) ≤ 4*D) : False := by
  have hc : M=18 ∨ M=19 ∨ M=20 ∨ M=21 ∨ M=22 := by omega
  rcases hc with h|h|h|h|h <;> subst M <;> norm_num at hrep hD hh hfree
  · linarith [hB.1,hB.2]
  · have hsmall : ¬ g ≤ 2 := by
      intro h
      have hg : (g:ℚ) ≤ 2 := by exact_mod_cast h
      linarith [hB.2,hG]
    have hg : g=3 := by omega
    have hf : f=0 := by omega
    subst g
    have hpay := hfree hf (by decide)
    norm_num at hpay
    linarith [hB.1,hB.2]
  · by_cases hf : f=0
    · have hg : (g:ℚ) ≤ 2 := by exact_mod_cast (show g≤2 by omega)
      linarith [hB0 hf]
    · have hg : (g:ℚ) ≤ 1 := by exact_mod_cast (show g≤1 by omega)
      linarith [hB.2]
  · by_cases hf : f=0
    · have hg : (g:ℚ) ≤ 1 := by exact_mod_cast (show g≤1 by omega)
      linarith [hB0 hf]
    · have hg : g=0 := by omega
      subst g
      norm_num at hG
      linarith [hB.2]
  · have hg : g=0 := by omega
    have hf : f=0 := by omega
    subst g
    norm_num at hG
    linarith [hB0 hf]

/-- q=5 branch arithmetic. The last two hypotheses are the only mixed
three-minimum/one-oversized incidence inputs: its large edge has seven
excess incidences and a too-small weight forces at least 104 exterior deficit. -/
theorem q5_close (M g f : ℕ) (t H B D : ℚ)
    (hlo : 27 ≤ M) (hh : M+g+f ≤ 32)
    (ht : 285 ≤ t)
    (hD : D = 9*(M:ℚ)-(t-H))
    (hrep : 3*((M:ℚ)-23) ≤ D)
    (hB : 0 ≤ B ∧ B ≤ 50-H)
    (hG : H-B ≤ (50/3)*(g:ℚ))
    (hB0 : f=0 → B=0)
    (hfree : f=0 → 0 < g →
      17*((M:ℚ)+(g:ℚ)-1-6*(g:ℚ)) ≤ 5*D)
    (hhbits : M=28 → g=3 → f=1 → D<17 → 7*B ≤ 50-H)
    (hexterior : M=28 → g=3 → f=1 → D<17 → B<1 → 104 ≤ 5*D)
    (hBpos : f>0 → 0<B) : False := by
  have hc : M=27 ∨ M=28 ∨ M=29 ∨ M=30 ∨ M=31 ∨ M=32 := by omega
  rcases hc with h|h|h|h|h|h <;> subst M <;> norm_num at hrep hD hh hfree
  · linarith [hB.1,hB.2]
  · have hsmall : ¬g≤2 := by
      intro h
      have h' : (g:ℚ) ≤ 2 := by exact_mod_cast h
      linarith [hB.2,hG]
    have hg3 : 3 ≤ g := by omega
    by_cases hf0 : f=0
    · have hg : (g:ℚ) ≤ 4 := by exact_mod_cast (show g≤4 by omega)
      have hpay := hfree hf0 (by omega)
      linarith [hB.1,hB.2]
    · have hg : g=3 := by omega
      have hf : f=1 := by omega
      have hd : D<17 := by linarith [hB.2,hBpos (by omega : f>0)]
      have hb := hhbits rfl hg hf hd
      have he := hexterior rfl hg hf hd (by linarith [hb] : B<1)
      linarith
  · have hsmall : ¬g≤2 := by
      intro h
      have h' : (g:ℚ) ≤ 2 := by exact_mod_cast h
      linarith [hB.2,hG]
    have hg : g=3 := by omega
    have hf : f=0 := by omega
    subst g
    have hpay := hfree hf (by decide)
    norm_num at hpay
    linarith [hB.1,hB.2]
  · by_cases hf : f=0
    · have hg : (g:ℚ) ≤ 2 := by exact_mod_cast (show g≤2 by omega)
      linarith [hB0 hf]
    · have hg : (g:ℚ) ≤ 1 := by exact_mod_cast (show g≤1 by omega)
      linarith [hB.2]
  · by_cases hf : f=0
    · have hg : (g:ℚ) ≤ 1 := by exact_mod_cast (show g≤1 by omega)
      linarith [hB0 hf]
    · have hg : g=0 := by omega
      subst g
      norm_num at hG
      linarith [hB.2]
  · have hg : g=0 := by omega
    have hf : f=0 := by omega
    subst g
    norm_num at hG
    linarith [hB0 hf]

end SeedArithmetic

#print axioms SeedArithmetic.q4_close
#print axioms SeedArithmetic.q5_close
