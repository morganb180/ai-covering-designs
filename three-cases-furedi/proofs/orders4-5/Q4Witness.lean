import Std

/-! Exact 22-block witness copied from the v001 q=4 incidence certificate.
Rows are point types, entries are block labels, and integer multiplicities
are point-type weights in units of 1/152. No finite-field assumptions are
needed to check the displayed incidence matrix. -/
namespace Q4Witness
set_option maxHeartbeats 0

def rows : Fin 22 → List (Fin 22)
  | 0 => [1, 5, 9, 13, 17]
  | 1 => [0, 5, 6, 7, 8]
  | 2 => [2, 5, 10, 15, 20]
  | 3 => [4, 5, 12, 14, 19]
  | 4 => [3, 5, 11, 16, 18]
  | 5 => [0, 1, 2, 3, 4, 21]
  | 6 => [1, 6, 10, 14, 18, 21]
  | 7 => [1, 8, 12, 16, 20, 21]
  | 8 => [1, 7, 11, 15, 19, 21]
  | 9 => [0, 9, 10, 11, 12]
  | 10 => [2, 6, 9, 16, 19]
  | 11 => [4, 8, 9, 15, 18]
  | 12 => [3, 7, 9, 14, 20]
  | 13 => [0, 17, 18, 19, 20]
  | 14 => [3, 6, 12, 15, 17]
  | 15 => [2, 8, 11, 14, 17]
  | 16 => [4, 7, 10, 16, 17]
  | 17 => [0, 13, 14, 15, 16]
  | 18 => [4, 6, 11, 13, 20]
  | 19 => [3, 8, 10, 13, 19]
  | 20 => [2, 7, 12, 13, 18]
  | 21 => [5, 9, 13, 17, 21]
  | _ => []

def mult : Fin 22 → Nat
  | 0 | 21 => 4
  | 5 | 6 | 7 | 8 => 8
  | _ => 7

def price : Fin 22 → Nat
  | 1 | 21 => 4
  | 5 | 9 | 13 | 17 => 8
  | _ => 7

def incident (i j : Fin 22) : Prop := j ∈ rows i
instance (i j : Fin 22) : Decidable (incident i j) :=
  inferInstanceAs (Decidable (j ∈ rows i))

def indices : List (Fin 22) := List.ofFn (fun j => j)
def total : Nat := (indices.map mult).sum
def blockLoad (j : Fin 22) : Nat :=
  (indices.map (fun i => if incident i j then mult i else 0)).sum

theorem witness_covers : ∀ i k : Fin 22, ∃ j : Fin 22, incident i j ∧ incident k j := by
  decide +kernel

theorem witness_mult_pos : ∀ i : Fin 22, 0 < mult i := by
  decide +kernel

theorem witness_total : total = 152 := by decide +kernel

theorem witness_loads : ∀ j : Fin 22, blockLoad j = 36 := by decide +kernel

theorem witness_pricing : (indices.map price).sum = 152 ∧
    ∀ i : Fin 22, ((rows i).map price).sum = 36 := by
  decide +kernel

theorem witness_load_ratio : ∀ j : Fin 22, 38 * blockLoad j = 9 * total := by
  decide +kernel

theorem witness_certificate :
    (∀ i k : Fin 22, ∃ j : Fin 22, incident i j ∧ incident k j) ∧
    (∀ i : Fin 22, 0 < mult i) ∧
    total = 152 ∧ (∀ j : Fin 22, blockLoad j = 36) ∧
    (∀ j : Fin 22, 38 * blockLoad j = 9 * total) :=
  ⟨witness_covers, witness_mult_pos, witness_total, witness_loads, witness_load_ratio⟩

def rationalWeight (i : Fin 22) : Rat := (mult i : Rat) / 152

def rationalBlockLoad (j : Fin 22) : Rat :=
  (indices.map (fun i => if incident i j then rationalWeight i else 0)).sum

theorem witness_rational_normalized :
    (∀ i : Fin 22, 0 < rationalWeight i) ∧
    (indices.map rationalWeight).sum = 1 ∧
    (∀ j : Fin 22, rationalBlockLoad j = (9 : Rat) / 38) := by
  decide +kernel

/-- A concrete 22-block weighted covering attaining 9/38. This is only
the upper bound on the global fractional covering limit. -/
theorem witness_upper :
    ∃ (M : Fin 22 → Fin 22 → Bool) (w : Fin 22 → Rat),
      (∀ i k : Fin 22, ∃ j : Fin 22, M i j = true ∧ M k j = true) ∧
      (∀ i : Fin 22, 0 < w i) ∧ (indices.map w).sum = 1 ∧
      (∀ j : Fin 22, (indices.map (fun i => if M i j then w i else 0)).sum =
        (9 : Rat) / 38) := by
  refine ⟨fun i j => decide (incident i j), rationalWeight, ?_,
    witness_rational_normalized.1, witness_rational_normalized.2.1, ?_⟩
  · intro i k
    simpa only [decide_eq_true_eq] using witness_covers i k
  · intro j
    simpa only [decide_eq_true_eq, rationalBlockLoad] using witness_rational_normalized.2.2 j

#print axioms witness_certificate
#print axioms witness_pricing
#print axioms witness_upper

end Q4Witness
