import ThreeCases
open Finset BigOperators

-- An independent statement of the claimed model, including diagonal pairs.
def PaperExact (m : ℕ) (r : ℚ) : Prop :=
  (∃ (X : Type) (_ : Fintype X) (B : Fin m → Finset X) (w : X → ℚ),
    (∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j) ∧ (∀ x, 0 ≤ w x) ∧
    (∑ x, w x) = 1 ∧ ∀ j, (∑ x ∈ B j, w x) = r) ∧
  (∀ (X : Type) [Fintype X] [DecidableEq X] (B : Fin m → Finset X) (w : X → ℚ),
    (∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j) → (∀ x, 0 ≤ w x) →
    (∑ x, w x) = 1 → ∃ j, r ≤ ∑ x ∈ B j, w x)
example : PaperExact 14 (7/23) ∧ PaperExact 22 (9/38) ∧ PaperExact 32 (11/57) :=
  ThreeCases.exact_values
#print axioms ThreeCases.exact_values
#print axioms ThreeCases.unit14
#print axioms MatchingValues.order4
#print axioms MatchingValues.order5

def PaperMatching (n : ℕ) (bound : ℚ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}, m ≤ n →
    ∀ (B : Fin m → Finset X) (w : X → ℚ),
    (∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j) → (∀ x, 0 ≤ w x) →
    (∀ j, (∑ x ∈ B j, w x) ≤ 1) → (∑ x, w x) ≤ bound
example : PaperMatching 14 (23/7) := @ThreeCases.unit14
example : PaperMatching 22 (38/9) := @MatchingValues.order4
example : PaperMatching 32 (57/11) := @MatchingValues.order5

def PaperInteger (n a b : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (B : Fin n → Finset X),
    (∀ x y, ∃ j, x ∈ B j ∧ y ∈ B j) → ∃ j, a * Fintype.card X ≤ b * (B j).card
example : PaperInteger 14 7 23 := @FractionalCover14.integer_lower
example : PaperInteger 22 9 38 := @ExactValues.integer_lower22
example : PaperInteger 32 11 57 := @ExactValues.integer_lower32
