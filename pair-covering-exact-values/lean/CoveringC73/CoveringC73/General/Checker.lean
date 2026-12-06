import CoveringC73.General.Accounting

/-!
# A verified checker: `caseOK v k b r0 al certs = true → ¬ Covers v k 2 b`

The checker is an ordinary Boolean function, evaluated for each case by the Lean kernel (`decide +kernel`).
Its soundness is proved once, here, from the definitions.

Data supplied per case (untrusted, produced by `certs/gencert.py`):
* `al : List (ℕ × ℕ × ℕ)`: entries `(A, lo, hi)`. They are the local profiles not refuted: a block through
  a low point with `A` low points must have its non-low excess `e` in `[lo, hi]`.
* `certs : List Cert`: Lagrangian certificates. Each one refutes the local system for its `A` at every
  `e` where its margin check succeeds.

What the checker verifies:
1. domain: `2 ≤ k ≤ v`, `1 ≤ r0`, the ceiling condition `(k-1)(r0-1)+1 < v`, and `1 ≤ E < v` with
   `E = b k - v r0`;
2. every certificate's box inequality (`Cert.boxOK`);
3. coverage: for every `A ∈ [1,k]` and every `e ∈ [k-A, E]`, either some `al` entry `(A, lo, hi)` has
   `lo ≤ e ≤ hi`, or some certificate for `A` has a positive margin at `e`;
4. F3: for every `H ∈ [1,E]` and every `q` with `v ≤ q + H + 1` and `q + H ≤ (k-1) r0`, setting
   `D = (k-1) r0 - H - q`, the minimum possible `∑ lo` exceeds `E + D (E + 1 - H)`, or the maximum
   possible `∑ hi` is below `E + D`. Here `mnE`/`mxE` range over **all** `r0`-tuples of `al` entries with
   `∑ (A - 1) = q`, and `dp_sound` proves this enumeration complete.
-/

open Finset

namespace CoveringC73.Gen

/-- A large sentinel for unreachable states (any value works for soundness). -/
def BIG : ℕ := 1000000

/-- Minimum of `∑ lo` over all `t`-tuples of `al` entries with `∑ (A - 1) = q` (or `BIG`). -/
def mnE (al : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, q => if q = 0 then 0 else BIG
  | t + 1, q => al.foldr (fun p acc =>
      if p.1 - 1 ≤ q then min acc (p.2.1 + mnE al t (q - (p.1 - 1))) else acc) BIG

/-- Maximum of `∑ hi` over all `t`-tuples of `al` entries with `∑ (A - 1) = q` (or `0`). -/
def mxE (al : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, q => al.foldr (fun p acc =>
      if p.1 - 1 ≤ q then max acc (p.2.2 + mxE al t (q - (p.1 - 1))) else acc) 0

lemma foldr_min_le {α : Type*} (l : List α) (c : α → Prop) [DecidablePred c] (g : α → ℕ) (d : ℕ)
    (p : α) (hp : p ∈ l) (hc : c p) :
    l.foldr (fun p acc => if c p then min acc (g p) else acc) d ≤ g p := by
  induction l with
  | nil => simp at hp
  | cons p' l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hl
    · simp only [hc, ite_true]; exact min_le_right _ _
    · have := ih hl
      split_ifs
      · exact le_trans (min_le_left _ _) this
      · exact this

lemma foldr_max_ge {α : Type*} (l : List α) (c : α → Prop) [DecidablePred c] (g : α → ℕ) (d : ℕ)
    (p : α) (hp : p ∈ l) (hc : c p) :
    g p ≤ l.foldr (fun p acc => if c p then max acc (g p) else acc) d := by
  induction l with
  | nil => simp at hp
  | cons p' l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hl
    · simp only [hc, ite_true]; exact le_max_right _ _
    · have := ih hl
      split_ifs
      · exact le_trans this (le_max_left _ _)
      · exact this

lemma mnE_le (al : List (ℕ × ℕ × ℕ)) (t q : ℕ) (p : ℕ × ℕ × ℕ) (hp : p ∈ al) (hq : p.1 - 1 ≤ q) :
    mnE al (t + 1) q ≤ p.2.1 + mnE al t (q - (p.1 - 1)) :=
  foldr_min_le al (fun p => p.1 - 1 ≤ q) (fun p => p.2.1 + mnE al t (q - (p.1 - 1))) BIG p hp hq

lemma mxE_ge (al : List (ℕ × ℕ × ℕ)) (t q : ℕ) (p : ℕ × ℕ × ℕ) (hp : p ∈ al) (hq : p.1 - 1 ≤ q) :
    p.2.2 + mxE al t (q - (p.1 - 1)) ≤ mxE al (t + 1) q :=
  foldr_max_ge al (fun p => p.1 - 1 ≤ q) (fun p => p.2.2 + mxE al t (q - (p.1 - 1))) 0 p hp hq

/-- Row-by-row tabulation of `mnE` for `q ≤ Q` (so the kernel evaluates each entry once). -/
def mnRow (al : List (ℕ × ℕ × ℕ)) (Q : ℕ) : ℕ → List ℕ
  | 0 => (List.range (Q + 1)).map fun q => if q = 0 then 0 else BIG
  | t + 1 =>
    let prev := mnRow al Q t
    (List.range (Q + 1)).map fun q => al.foldr (fun p acc =>
      if p.1 - 1 ≤ q then min acc (p.2.1 + prev.getD (q - (p.1 - 1)) BIG) else acc) BIG

/-- Row-by-row tabulation of `mxE` for `q ≤ Q`. -/
def mxRow (al : List (ℕ × ℕ × ℕ)) (Q : ℕ) : ℕ → List ℕ
  | 0 => (List.range (Q + 1)).map fun _ => 0
  | t + 1 =>
    let prev := mxRow al Q t
    (List.range (Q + 1)).map fun q => al.foldr (fun p acc =>
      if p.1 - 1 ≤ q then max acc (p.2.2 + prev.getD (q - (p.1 - 1)) 0) else acc) 0

lemma getD_map_range (n q d : ℕ) (f : ℕ → ℕ) (hq : q < n) :
    ((List.range n).map f).getD q d = f q := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]

lemma mnRow_eq (al : List (ℕ × ℕ × ℕ)) (Q : ℕ) :
    ∀ t q, q ≤ Q → (mnRow al Q t).getD q BIG = mnE al t q := by
  intro t
  induction t with
  | zero => intro q hq; rw [mnRow, getD_map_range _ _ _ _ (by omega), mnE]
  | succ t ih =>
    intro q hq
    rw [mnRow, getD_map_range _ _ _ _ (by omega), mnE]
    congr 1
    funext p acc
    split_ifs with h
    · rw [ih _ (by omega)]
    · rfl

lemma mxRow_eq (al : List (ℕ × ℕ × ℕ)) (Q : ℕ) :
    ∀ t q, q ≤ Q → (mxRow al Q t).getD q 0 = mxE al t q := by
  intro t
  induction t with
  | zero => intro q hq; rw [mxRow, getD_map_range _ _ _ _ (by omega), mxE]
  | succ t ih =>
    intro q hq
    rw [mxRow, getD_map_range _ _ _ _ (by omega), mxE]
    congr 1
    funext p acc
    split_ifs with h
    · rw [ih _ (by omega)]
    · rfl

/-- **Completeness of the F3 enumeration**: every actual choice of profiles is dominated by `mnE`/`mxE`. -/
theorem dp_sound {ι : Type*} [DecidableEq ι] (al : List (ℕ × ℕ × ℕ)) (T : Finset ι)
    (P : ι → ℕ × ℕ × ℕ) (hP : ∀ i ∈ T, P i ∈ al) :
    mnE al T.card (∑ i ∈ T, ((P i).1 - 1)) ≤ ∑ i ∈ T, (P i).2.1 ∧
    ∑ i ∈ T, (P i).2.2 ≤ mxE al T.card (∑ i ∈ T, ((P i).1 - 1)) := by
  induction T using Finset.induction_on with
  | empty => simp [mnE, mxE]
  | insert j T hj ih =>
    have ih := ih (fun i hi => hP i (mem_insert_of_mem hi))
    have hPj := hP j (mem_insert_self j T)
    rw [card_insert_of_notMem hj, sum_insert hj, sum_insert hj, sum_insert hj]
    have hsub : (P j).1 - 1 + ∑ i ∈ T, ((P i).1 - 1) - ((P j).1 - 1) = ∑ i ∈ T, ((P i).1 - 1) := by
      omega
    constructor
    · have h := mnE_le al T.card ((P j).1 - 1 + ∑ i ∈ T, ((P i).1 - 1)) (P j) hPj (by omega)
      rw [hsub] at h
      omega
    · have h := mxE_ge al T.card ((P j).1 - 1 + ∑ i ∈ T, ((P i).1 - 1)) (P j) hPj (by omega)
      rw [hsub] at h
      omega

/-- Coverage of all local profiles `(A, e)` with `1 ≤ A ≤ k`, `k - A ≤ e ≤ E`. -/
def coverOK (v k b r0 : ℕ) (al : List (ℕ × ℕ × ℕ)) (certs : List Cert) : Bool :=
  (List.range k).all fun A' => (List.range (b * k - v * r0 + 1)).all fun e =>
    decide (e < k - (A' + 1)) ||
    al.any (fun p => decide (p.1 = A' + 1) && decide (p.2.1 ≤ e) && decide (e ≤ p.2.2)) ||
    certs.any (fun C => decide (C.A = A' + 1) && C.marginOK v k b r0 e)

/-- The F3 check over all `H ∈ [1,E]` and all `q ≤ (k-1) r0`, using the tabulated rows. -/
def f3OK (v k b r0 : ℕ) (al : List (ℕ × ℕ × ℕ)) : Bool :=
  let E := b * k - v * r0
  let Q := (k - 1) * r0
  let mn := mnRow al Q r0
  let mx := mxRow al Q r0
  (List.range E).all fun H' => (List.range (Q + 1)).all fun q =>
    decide (q + (H' + 1) + 1 < v) || decide (Q < q + (H' + 1)) ||
    decide (E + (Q - (H' + 1) - q) * (E + 1 - (H' + 1)) < mn.getD q BIG) ||
    decide (mx.getD q 0 < E + (Q - (H' + 1) - q))

/-- The full checker. -/
def caseOK (v k b r0 : ℕ) (al : List (ℕ × ℕ × ℕ)) (certs : List Cert) : Bool :=
  decide (2 ≤ k) && decide (k ≤ v) && decide (1 ≤ r0) && decide ((k - 1) * (r0 - 1) + 1 < v) &&
  decide (1 ≤ b * k - v * r0) && decide (b * k - v * r0 < v) &&
  certs.all (Cert.boxOK k) && coverOK v k b r0 al certs && f3OK v k b r0 al

/-- **Soundness of the checker.** -/
theorem not_covers_of_caseOK {v k b r0 : ℕ} {al : List (ℕ × ℕ × ℕ)} {certs : List Cert}
    (hok : caseOK v k b r0 al certs = true) : ¬ Covers v k 2 b := by
  rintro ⟨B, hB⟩
  obtain ⟨hcard, hcov⟩ := (isCovering_two_iff B).mp hB
  simp only [caseOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk2, hkv⟩, hr1⟩, hr0⟩, hE1⟩, hEv⟩, hbox⟩, hcover⟩, hf3⟩ := hok
  have hsE := (sum_eps B hcard hcov hr0).1
  obtain ⟨E, hEdef⟩ : ∃ E, E = b * k - v * r0 := ⟨_, rfl⟩
  rw [← hEdef] at hsE hE1 hEv
  obtain ⟨x, hx⟩ := exists_low B hcard hcov hr0 (by omega)
  obtain ⟨hT, hA1, hH1, hqlow, hqD, hel, heu⟩ :=
    accounting B hcard hcov (by omega) hr0 x hx (by omega)
  rw [hsE] at hel heu
  have hHE : (NL B r0).card ≤ E := by rw [hEdef]; exact card_NL_le B hcard hcov hr0
  -- every block through x has an allowed profile
  have hprof : ∀ i ∈ thru B x, ∃ p ∈ al, p.1 = (lowIn B r0 i).card ∧
      p.2.1 ≤ excessIn B r0 i ∧ excessIn B r0 i ≤ p.2.2 := by
    intro i hi
    have hA := hA1 i hi
    have hlh := low_high_card B hcard r0 i
    have hAk : (lowIn B r0 i).card ≤ k := by omega
    have hege := excess_ge B r0 i
    have hele := excess_le B r0 i
    rw [hsE] at hele
    simp only [coverOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.and_eq_true] at hcover
    rcases hcover ((lowIn B r0 i).card - 1) (by omega) (excessIn B r0 i) (by rw [← hEdef]; omega)
      with (hlt | ⟨p, hp, ⟨hp1, hp2⟩, hp3⟩) | ⟨C, hC, hCA, hCm⟩
    · omega
    · exact ⟨p, hp, by omega, hp2, hp3⟩
    · exfalso
      have hloc := local_lemma B hcard hcov hr0 hkv i
      have hCA' : C.A = (lowIn B r0 i).card := by omega
      have hh : (highIn B r0 i).card = k - C.A := by omega
      rw [← hCA', hh] at hloc
      simp only [List.all_eq_true] at hbox
      exact cert_sound C (hbox C hC) hCm hloc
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
