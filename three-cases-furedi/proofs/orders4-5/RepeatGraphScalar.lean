import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

import Mathlib.Tactic.Ring
namespace RepeatGraphScalar

/-- After buying expensive vertices, three remaining neighbors would cost too much. -/
theorem degree_at_most_two (q x a b c : ℚ) (hq : 3 ≤ q)
    (hx : x < 2/(q+1)) (ha : a < 2/(q+1))
    (hb : b < 2/(q+1)) (hc : c < 2/(q+1))
    (hloc : (1-a)+(1-b)+(1-c) ≤ q*x) : False := by
  have hp : 0 < q+1 := by linarith
  have hq' : 0 < q := by linarith
  have hqmul := mul_lt_mul_of_pos_left hx hq'
  have he : (q+1)*(2/(q+1)) = 2 := by
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hp)]
  have he' : q*(2/(q+1)) + 2/(q+1) = 2 := by
    have hh := he
    rw [add_mul, one_mul] at hh
    exact hh
  have htwo : 2/(q+1) ≤ 1/2 := by
    apply (div_le_div_iff₀ hp (by norm_num : (0:ℚ)<2)).2
    linarith
  linarith

theorem edge_pays (q x y : ℚ)
    (hx : 1-y ≤ q*x) (hy : 1-x ≤ q*y) :
    1 ≤ ((q+1)/2)*(x+y) := by
  have h : 2 ≤ (q+1)*(x+y) := by nlinarith
  linarith only [h, show ((q+1)/2)*(x+y) = ((q+1)*(x+y))/2 by ring]

/-- Summing the local inequalities on a cycle gives `2*n ≤ (q+2)*σ`. -/
theorem odd_cycle_pays (q n σ : ℚ) (hq : 3 ≤ q) (hn : 3 ≤ n)
    (hlocal : 2*n ≤ (q+2)*σ) : (n+1)/2 ≤ ((q+1)/2)*σ := by
  have hσ : 0 ≤ σ := by
    by_contra! h
    have hh := mul_neg_of_pos_of_neg (show 0 < q+2 by linarith) h
    linarith
  have hsum : (n+1)*(q+2) ≤ 2*n*(q+1) := by
    nlinarith [mul_nonneg (show 0 ≤ q-3 by linarith) (show 0 ≤ n-3 by linarith)]
  have hh := mul_le_mul_of_nonneg_right hlocal (show 0 ≤ q+1 by linarith)
  have hc : (n+1)*(q+2) ≤ ((q+1)*σ)*(q+2) := by
    nlinarith [le_trans hsum (show 2*n*(q+1) ≤ ((q+1)*σ)*(q+2) by
      convert hh using 1 <;> ring)]
  have hmain : n+1 ≤ (q+1)*σ := by
    by_contra! h
    exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right h (by linarith : 0 < q+2))
  linarith only [hmain, show ((q+1)/2)*σ = ((q+1)*σ)/2 by ring]

/-- Improved tight-high count: costs include their mutual overlap at p and x. -/
theorem tight_highs_all_rows (q E eps t H : ℚ) (hq : 4 ≤ q)
    (hE : 0 ≤ E) (he : eps ≤ E) (hsmall : E < 1 / (16*q))
    (ht : q+2/(2*q+1)-eps ≤ t)
    (hl : 1-1/(2*q+1)-2*E ≤ H)
    (hu : (2*q-1)*H ≤ (q-1)*(q+2-t)) : False := by
  have hqp : 0 < q := by linarith
  have hmul : q*E < 1/16 := by
    have hs := (lt_div_iff₀ (show 0 < 16*q by positivity)).1 hsmall
    nlinarith
  have hpos : 0 < 2*q+1 := by linarith
  have hT : (2*q-1)*(1-1/(2*q+1)) - (q-1)*(2-2/(2*q+1)) =
      1-1/(2*q+1) := by ring
  have hrat : 1/(2*q+1) ≤ 1/9 := by
    apply (div_le_div_iff₀ hpos (by norm_num : (0:ℚ) < 9)).2
    linarith
  have hp1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*q-1 by linarith)
  have hp2 := mul_le_mul_of_nonneg_left (show q+2-t ≤ 2-2/(2*q+1)+eps by linarith)
    (show 0 ≤ q-1 by linarith)
  have hp3 := mul_le_mul_of_nonneg_left he (show 0 ≤ q-1 by linarith)
  have herr : (2*q-1)*(2*E)+(q-1)*E < 5/16 := by nlinarith
  nlinarith
end RepeatGraphScalar

#print axioms RepeatGraphScalar.degree_at_most_two
#print axioms RepeatGraphScalar.edge_pays
#print axioms RepeatGraphScalar.odd_cycle_pays
#print axioms RepeatGraphScalar.tight_highs_all_rows
