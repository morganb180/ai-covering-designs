import Std

/-! Exact 14-block witness matching the v001 q=3 incidence certificate.
The types of primal points are indexed by the rows below; the entries within a
row are the blocks that contain that point type. The integer multiplicity
in that row is its point-type mass in units of 1/69. -/

namespace Step3Witness
set_option maxHeartbeats 0

def rows : Fin 14 → List (Fin 14)
  | 0 => [1, 4, 7, 10]
  | 1 => [0, 4, 5, 6]
  | 2 => [3, 4, 9, 11]
  | 3 => [2, 4, 8, 12]
  | 4 => [0, 1, 2, 3, 13]
  | 5 => [1, 6, 9, 12, 13]
  | 6 => [1, 5, 8, 11, 13]
  | 7 => [0, 10, 11, 12]
  | 8 => [3, 6, 8, 10]
  | 9 => [2, 5, 9, 10]
  | 10 => [0, 7, 8, 9]
  | 11 => [2, 6, 7, 11]
  | 12 => [3, 5, 7, 12]
  | 13 => [4, 7, 10, 13]

def mult : Fin 14 → Nat
  | 0 | 13 => 3
  | 4 | 5 | 6 => 6
  | _ => 5

def price : Fin 14 → Nat
  | 1 | 13 => 3
  | 4 | 7 | 10 => 6
  | _ => 5

def incident (i j : Fin 14) : Prop := j ∈ rows i
instance (i j : Fin 14) : Decidable (incident i j) :=
  inferInstanceAs (Decidable (j ∈ rows i))

def indices : List (Fin 14) := List.ofFn (fun j => j)
def total : Nat := (indices.map mult).sum
def blockLoad (j : Fin 14) : Nat :=
  (indices.map (fun i => if incident i j then mult i else 0)).sum

theorem witness_covers : ∀ i k : Fin 14, ∃ j : Fin 14, incident i j ∧ incident k j := by
  decide +kernel

theorem witness_mult_pos : ∀ i : Fin 14, 0 < mult i := by
  decide +kernel

theorem witness_total : total = 69 := by decide +kernel

theorem witness_loads : ∀ j : Fin 14, blockLoad j = 21 := by decide +kernel

theorem witness_pricing : (indices.map price).sum = 69 ∧
    ∀ i : Fin 14, ((rows i).map price).sum = 21 := by
  decide +kernel

/-- Ratio of an integer block load to the total multiplicity, exactly 7/23. -/
theorem witness_load_ratio : ∀ j : Fin 14, 23 * blockLoad j = 7 * total := by
  decide +kernel

theorem witness_certificate :
    (∀ i k : Fin 14, ∃ j : Fin 14, incident i j ∧ incident k j) ∧
    (∀ i : Fin 14, 0 < mult i) ∧
    total = 69 ∧ (∀ j : Fin 14, blockLoad j = 21) ∧
    (∀ j : Fin 14, 23 * blockLoad j = 7 * total) :=
  ⟨witness_covers, witness_mult_pos, witness_total, witness_loads, witness_load_ratio⟩

/-- The probability weight on each point type. -/
def rationalWeight (i : Fin 14) : Rat := (mult i : Rat) / 69

def rationalBlockLoad (j : Fin 14) : Rat :=
  (indices.map (fun i => if incident i j then rationalWeight i else 0)).sum

theorem witness_rational_normalized :
    (∀ i : Fin 14, 0 < rationalWeight i) ∧
    (indices.map rationalWeight).sum = 1 ∧
    (∀ j : Fin 14, rationalBlockLoad j = (7 : Rat) / 23) := by
  decide +kernel

/-- A concrete 14-block, 14-point-type weighted covering attaining 7/23. -/
theorem witness_upper :
    ∃ (M : Fin 14 → Fin 14 → Bool) (w : Fin 14 → Rat),
      (∀ i k : Fin 14, ∃ j : Fin 14, M i j = true ∧ M k j = true) ∧
      (∀ i : Fin 14, 0 < w i) ∧ (indices.map w).sum = 1 ∧
      (∀ j : Fin 14, (indices.map (fun i => if M i j then w i else 0)).sum =
        (7 : Rat) / 23) := by
  refine ⟨fun i j => decide (incident i j), rationalWeight, ?_,
    witness_rational_normalized.1, witness_rational_normalized.2.1, ?_⟩
  · intro i k
    simpa only [decide_eq_true_eq] using witness_covers i k
  · intro j
    simpa only [decide_eq_true_eq, rationalBlockLoad] using witness_rational_normalized.2.2 j

#print axioms witness_certificate
#print axioms witness_pricing
#print axioms witness_rational_normalized
#print axioms witness_upper

end Step3Witness
