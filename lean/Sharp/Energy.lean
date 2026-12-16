import Sharp.Basics
import Mathlib.Tactic.LinearCombination

/-! Quadratic energies for the halving step. All hypotheses concern real scalars. -/
namespace Energy
noncomputable section
set_option maxHeartbeats 1400000

/-- The difference of the two binary energies is an exact square. -/
theorem binary_square {m a d : ℝ} (hm : m * (a*d + 2) = 1)
    (hd : 0 < d) (b h : ℝ) :
    (b^2 + 2*m*b*h + m*a*h^2)^2 -
       (b^4 + 2*m*b^2*(2*b*h + h^2) + m*(a/(d+2))*(2*b*h+h^2)^2) =
    m*h^2*(m*a^2 - a/(d+2))*(h-d*b)^2 := by
  have he : 0 < d+2 := by linarith
  field_simp
  linear_combination ((d+2)*(m*b^2*h^2*(2-a*d) + 2*m*b*h^3*a)) * hm

/-- A scalar absorption step. P is the loss, D is the weight saving. -/
theorem absorb {P D c d b h : ℝ} (hp : 0 ≤ P) (hd : 0 < d)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hc : P ≤ c*d^2) (hs : P ≤ 2*d*D) :
    b^2*P - D*(4*b*h+h^2) ≤ c*(h-d*b)^2 := by
  have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg (h-d*b))
  have h₂ := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*d*b*h by positivity)
  have h₃ : 0 ≤ (P+D*d^2)*h^2 := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  linarith only [h₁,h₂,h₃]

theorem outer_cost {G L A B D d y : ℝ} (hG : 0 ≤ G)
    (hL : 0 ≤ L) (hA : 0 < A) (hB : 0 < B) (hD : 0 ≤ D)
    (hd : 0 ≤ d) (hy : d ≤ y)
    (he : G+A*L ≤ 2*A*d*D) (hs : A*d ≤ B*(2*y+y^2/2)) :
    G+B*L ≤ B*D*(4*y+y^2) := by
  by_cases h : B ≤ A
  · have h₁ := mul_le_mul_of_nonneg_right h hL
    have h₂ := mul_le_mul_of_nonneg_right hs hD
    linarith only [h₁,h₂,he]
  · have h₁ := mul_le_mul_of_nonneg_left he hB.le
    have h₂ := mul_le_mul_of_nonneg_right (le_of_not_ge h) hG
    have h₃ := mul_le_mul_of_nonneg_left hy (show 0 ≤ A*B*D by positivity)
    have h₄ : 0 ≤ A*B*D*(2*y+y^2) := by
      have h0 := hd.trans hy
      positivity
    apply le_of_mul_le_mul_left _ hA
    linarith only [h₁,h₂,h₃,h₄]

end
end Energy
