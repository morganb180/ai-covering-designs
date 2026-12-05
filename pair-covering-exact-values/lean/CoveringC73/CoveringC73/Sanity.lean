import CoveringC73.Cases

/-!
# Negative tests: the checker rejects bad inputs

These are not needed for any theorem. They show the checker isn't vacuous: it returns `false` when
the claim is false (a covering exists) or when the certificate data are tampered with.
-/

open CoveringC73 CoveringC73.Gen

namespace CoveringC73.Sanity

/-- `C(36,10,2) = 18`, so the claim "no 18-block covering" must be rejected even with valid-looking data. -/
example : caseOK 36 10 18 4 C36_10.al C36_10.certs = false := by decide +kernel

/-- Raising one certificate's `β` by 1 breaks its box inequality (the `β` values are exact minima). -/
example : caseOK 36 10 17 4 C36_10.al
    (C36_10.certs.map fun C => if C.A = 4 then { C with β := C.β + 1 } else C) = false := by
  decide +kernel

/-- Without certificates, the local profiles are not covered. -/
example : caseOK 36 10 17 4 C36_10.al [] = false := by decide +kernel

/-- Widening the allowed table to every profile (no local lemma) makes F3 fail. -/
example : caseOK 36 10 17 4 ((List.range 10).map fun A => (A + 1, 0, 26)) [] = false := by
  decide +kernel

/-- `C(73,13,2) = 39`: the generic checker rejects `b = 39`. -/
example : caseOK 73 13 39 6 C73_13.al C73_13.certs = false := by decide +kernel

/-- `(48,13)`: without the per-point certificates, the pooled certificates alone don't cover the profiles. -/
example : caseOK4 48 13 18 4 C48_13.al C48_13.certs [] = false := by decide +kernel

/-- `(48,13)`: dropping the `N = 8` certificate leaves `N = 8` uncovered (the integer split is really used). -/
example : caseOK4 48 13 18 4 C48_13.al C48_13.certs
    (C48_13.certs4.filter fun C => !(C.Nlo == 8)) = false := by decide +kernel

/-- `(48,13)`: the pooled-only allowed table (`A = 3` from `e = 10`) fails F3. -/
example : caseOK4 48 13 18 4 [(1, 12, 42), (2, 11, 42), (3, 10, 42)] C48_13.certs C48_13.certs4 = false := by
  decide +kernel

/-- `C(48,13,2) = 19`: the extended checker rejects `b = 19`. -/
example : caseOK4 48 13 19 4 C48_13.al C48_13.certs C48_13.certs4 = false := by decide +kernel

end CoveringC73.Sanity
