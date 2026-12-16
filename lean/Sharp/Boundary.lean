import Sharp.Basics

/-! A one-variable boundary estimate for the logarithm of the envelope. -/
namespace Sharp
noncomputable section
open Real

def boundary (x : ℝ) : ℝ :=
  log 4 - log x - 2 * log (1+x) + 4*x^2/(1+x)^2 - 2/(1+x^2)

def poly (x : ℝ) : ℝ :=
  1 + 7*x + 10*x^2 + 14*x^3 + 5*x^4 + 3*x^5

set_option maxHeartbeats 1800000 in
lemma boundary_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt boundary (-((1-x)^2 * poly x)/(x*(1+x)^3*(1+x^2)^2)) x := by
  have hi := hasDerivAt_id' x
  have ha : 1+x ≠ 0 := by positivity
  have hb : 1+x^2 ≠ 0 := by positivity
  have h1 := (((hi.log hx.ne').const_sub (log 4)).sub
    (((hi.const_add 1).log ha).const_mul 2))
  have h2 := ((hi.pow 2).const_mul 4).div ((hi.const_add 1).pow 2) (pow_ne_zero 2 ha)
  have h3 := (hasDerivAt_const x (2:ℝ)).div ((hi.pow 2).const_add 1) hb
  convert (h1.add h2).sub h3 using 1
  unfold poly
  norm_num
  field_simp [ha,hb]
  ring

lemma boundary_nn {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ boundary z := by
  have b1 : boundary 1 = 0 := by
    have hh : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      norm_num
    unfold boundary
    norm_num [hh]
  rw [← b1]
  apply falling hz1
  intro x hx
  have hp := hz.trans_le hx.1
  refine ⟨_, ?_, boundary_deriv hp⟩
  unfold poly
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

lemma mid_limit {z : ℝ} (hz : 0 < z) :
    mid z (1/z) = (1+z)^2/(4*z) := by
  unfold mid coef
  field_simp
  ring

lemma boundary_identity {z : ℝ} (hz : 0 < z) :
    budget z (1/z) - log (mid z (1/z)) = boundary z := by
  rw [mid_limit hz]
  unfold budget base offset boundary
  have ha : 1+(1/z)^2 = (1+z^2)/z^2 := by field_simp; ring
  have hb : 2*(1/z)^2 / (1+(1/z)^2) = 2/(1+z^2) := by field_simp; ring
  rw [hb,ha, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul (show (4:ℝ) ≠ 0 by norm_num) hz.ne', log_pow,log_pow]
  push_cast
  ring

end
end Sharp
