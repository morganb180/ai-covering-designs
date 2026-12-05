import CoveringC73.Defs

/-!
# Reflective verification of an explicit block list

`blk L i` is block `i` of a list of lists of natural numbers, as a subset of `Fin v`.
`pairCheck L v` is a Boolean pair-coverage test evaluated by the kernel (`decide +kernel`);
`pairCheck_sound` proves that it implies the covering condition. Block sizes are checked directly
on the `Finset`s by `decide +kernel`.
-/

open Finset

namespace CoveringC73

/-- Block `i` of the list `L`, as a subset of `Fin v`. -/
def blk (v : ℕ) (L : List (List ℕ)) (i : ℕ) : Finset (Fin v) :=
  univ.filter (fun x : Fin v => x.val ∈ L.getD i [])

/-- Every pair `x < y < v` lies in a common block of `L`. -/
def pairCheck (L : List (List ℕ)) (v : ℕ) : Bool :=
  (List.range v).all fun y => (List.range y).all fun x =>
    L.any fun bl => bl.contains x && bl.contains y

theorem pairCheck_sound {L : List (List ℕ)} {v b : ℕ} (hlen : L.length = b)
    (h : pairCheck L v = true) :
    ∀ x y : Fin v, x ≠ y → ∃ i : Fin b, x ∈ blk v L i ∧ y ∈ blk v L i := by
  have key : ∀ x y : Fin v, x.val < y.val → ∃ i : Fin b, x ∈ blk v L i ∧ y ∈ blk v L i := by
    intro x y hxy
    simp only [pairCheck, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨bl, hbl, hx, hy⟩ := h y.val y.isLt x.val hxy
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hbl
    refine ⟨⟨n, by omega⟩, ?_, ?_⟩ <;>
      simp [blk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, hx, hy]
  intro x y hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact key x y hlt
  · obtain ⟨i, h1, h2⟩ := key y x hgt
    exact ⟨i, h2, h1⟩

end CoveringC73
