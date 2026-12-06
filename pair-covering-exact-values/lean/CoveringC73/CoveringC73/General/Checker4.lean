import CoveringC73.General.PerPoint

/-!
# The extended checker `caseOK4` (F2 certificates, F4 certificates with an `N`-split, and F3)

`caseOK4 v k b r0 al certs certs4 = true → ¬ Covers v k 2 b`.

Compared with `caseOK`, the coverage step accepts a third way to refute a local profile `(A, e)`: for
**every** split of the non-low points into `m1` points of excess 1 and `m2` points of excess `≥ 2` (total `T2`)
with `m1 + m2 = k - A`, `m1 + T2 = e`, `2 m2 ≤ T2` and `m2 = 0 → T2 = 0`, and for **every** `N < b`, some
`Cert4` for `(A, m2)` covers `N` and has a positive margin.
-/

open Finset

namespace CoveringC73.Gen

/-- The profile `(A, e)` is refuted by per-point certificates, for all class splits and all `N < b`. -/
def refute4 (v k b r0 A e : ℕ) (certs4 : List Cert4) : Bool :=
  (List.range (k - A + 1)).all fun m2 =>
    decide (e < k - A - m2) || decide (e - (k - A - m2) < 2 * m2) ||
    decide (m2 = 0 ∧ e - (k - A - m2) ≠ 0) ||
    (List.range b).all fun N => certs4.any fun C =>
      decide (C.A = A) && decide (C.m2 = m2) && decide (C.Nlo ≤ N) && decide (N ≤ C.Nhi) &&
      C.marginOK v k b r0 e N

/-- Coverage of all local profiles, with the per-point certificates as a third option. -/
def coverOK4 (v k b r0 : ℕ) (al : List (ℕ × ℕ × ℕ)) (certs : List Cert) (certs4 : List Cert4) : Bool :=
  (List.range k).all fun A' => (List.range (b * k - v * r0 + 1)).all fun e =>
    decide (e < k - (A' + 1)) ||
    al.any (fun p => decide (p.1 = A' + 1) && decide (p.2.1 ≤ e) && decide (e ≤ p.2.2)) ||
    certs.any (fun C => decide (C.A = A' + 1) && C.marginOK v k b r0 e) ||
    refute4 v k b r0 (A' + 1) e certs4

/-- The extended checker. -/
def caseOK4 (v k b r0 : ℕ) (al : List (ℕ × ℕ × ℕ)) (certs : List Cert) (certs4 : List Cert4) : Bool :=
  decide (2 ≤ k) && decide (k ≤ v) && decide (1 ≤ r0) && decide ((k - 1) * (r0 - 1) + 1 < v) &&
  decide (1 ≤ b * k - v * r0) && decide (b * k - v * r0 < v) &&
  certs.all (Cert.boxOK k) && certs4.all (Cert4.boxOK k) && coverOK4 v k b r0 al certs certs4 &&
  f3OK v k b r0 al

/-- **Soundness of the extended checker.** -/
theorem not_covers_of_caseOK4 {v k b r0 : ℕ} {al : List (ℕ × ℕ × ℕ)} {certs : List Cert}
    {certs4 : List Cert4} (hok : caseOK4 v k b r0 al certs certs4 = true) : ¬ Covers v k 2 b := by
  rintro ⟨B, hB⟩
  obtain ⟨hcard, hcov⟩ := (isCovering_two_iff B).mp hB
  simp only [caseOK4, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, hkv⟩, hr1⟩, hr0⟩, hE1⟩, hEv⟩, hbox⟩, hbox4⟩, hcover⟩, hf3⟩ := hok
  have hsE := (sum_eps B hcard hcov hr0).1
  obtain ⟨E, hEdef⟩ : ∃ E, E = b * k - v * r0 := ⟨_, rfl⟩
  rw [← hEdef] at hsE hE1 hEv
  obtain ⟨x, hx⟩ := exists_low B hcard hcov hr0 (by omega)
  obtain ⟨hT, hA1, hH1, hqlow, hqD, hel, heu⟩ :=
    accounting B hcard hcov (by omega) hr0 x hx (by omega)
  rw [hsE] at hel heu
  have hHE : (NL B r0).card ≤ E := by rw [hEdef]; exact card_NL_le B hcard hcov hr0
  have hprof : ∀ i ∈ thru B x, ∃ p ∈ al, p.1 = (lowIn B r0 i).card ∧
      p.2.1 ≤ excessIn B r0 i ∧ excessIn B r0 i ≤ p.2.2 := by
    intro i hi
    have hA := hA1 i hi
    have hlh := low_high_card B hcard r0 i
    have hAk : (lowIn B r0 i).card ≤ k := by omega
    have hege := excess_ge B r0 i
    have hele := excess_le B r0 i
    rw [hsE] at hele
    simp only [coverOK4, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.and_eq_true] at hcover
    rcases hcover ((lowIn B r0 i).card - 1) (by omega) (excessIn B r0 i) (by rw [← hEdef]; omega)
      with ((hlt | ⟨p, hp, ⟨hp1, hp2⟩, hp3⟩) | ⟨C, hC, hCA, hCm⟩) | h4
    · omega
    · exact ⟨p, hp, by omega, hp2, hp3⟩
    · exfalso
      have hloc := local_lemma B hcard hcov hr0 hkv i
      have hCA' : C.A = (lowIn B r0 i).card := by omega
      have hh : (highIn B r0 i).card = k - C.A := by omega
      rw [← hCA', hh] at hloc
      simp only [List.all_eq_true] at hbox
      exact cert_sound C (hbox C hC) hCm hloc
    · exfalso
      have hA' : (lowIn B r0 i).card - 1 + 1 = (clsEq B r0 0 i).card := by rw [lowIn_eq] at hA ⊢; omega
      rw [hA'] at h4
      have hcls := card_cls B r0 i
      rw [hcard] at hcls
      have hex := excessIn_eq B r0 i
      have h2 := two_mul_card_cls2_le B r0 i
      have hz := T2In_zero B r0 i
      simp only [refute4, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, Bool.and_eq_true] at h4
      have hm1 : k - (clsEq B r0 0 i).card - (cls2 B r0 i).card = (clsEq B r0 1 i).card := by omega
      have hT : excessIn B r0 i - (clsEq B r0 1 i).card = T2In B r0 i := by omega
      rcases h4 (cls2 B r0 i).card (by omega) with ((hlt | hlt) | ⟨hm0, hne⟩) | hall
      · omega
      · rw [hm1, hT] at hlt; omega
      · rw [hm1, hT] at hne; exact hne (hz hm0)
      · obtain ⟨N, hNb, hloc⟩ := local_lemma4 B hcard hcov hr0 hkv i
        obtain ⟨C, hC, ⟨⟨⟨hCA, hCm2⟩, -⟩, -⟩, hCm⟩ := hall N hNb
        simp only [List.all_eq_true] at hbox4
        rw [← hCA, ← hCm2] at hloc
        exact cert4_sound C (hbox4 C hC) hCm (by omega) hex.symm hloc
  choose! P hP using hprof
  have hPal : ∀ i ∈ thru B x, P i ∈ al := fun i hi => (hP i hi).1
  obtain ⟨hmn, hmx⟩ := dp_sound al (thru B x) P hPal
  have hqeq : ∑ i ∈ thru B x, ((P i).1 - 1) = ∑ i ∈ thru B x, ((lowIn B r0 i).card - 1) :=
    sum_congr rfl fun i hi => by rw [(hP i hi).2.1]
  have hlo : ∑ i ∈ thru B x, (P i).2.1 ≤ ∑ i ∈ thru B x, excessIn B r0 i :=
    sum_le_sum fun i hi => (hP i hi).2.2.1
  have hhi : ∑ i ∈ thru B x, excessIn B r0 i ≤ ∑ i ∈ thru B x, (P i).2.2 :=
    sum_le_sum fun i hi => (hP i hi).2.2.2
  rw [hqeq, hT] at hmn hmx
  obtain ⟨q, hqdef⟩ : ∃ q, q = ∑ i ∈ thru B x, ((lowIn B r0 i).card - 1) := ⟨_, rfl⟩
  rw [← hqdef] at hmn hmx hqlow hqD
  obtain ⟨H, hHdef⟩ : ∃ H, H = (NL B r0).card := ⟨_, rfl⟩
  rw [← hHdef] at hqlow hqD heu hH1 hHE
  have hD : dupH B r0 x = (k - 1) * r0 - H - q := by omega
  rw [hD] at hel heu
  simp only [f3OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hf3
  have := hf3 (H - 1) (by rw [← hEdef]; omega) q (by omega)
  rw [mnRow_eq al _ r0 q (by omega), mxRow_eq al _ r0 q (by omega)] at this
  have hH' : H - 1 + 1 = H := by omega
  rw [hH', ← hEdef] at this
  omega

end CoveringC73.Gen
