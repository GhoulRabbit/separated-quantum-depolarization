import Sharp.Boundary

/-! Reduction of the mixed expression to the boundary z v = 1. -/
namespace Sharp
noncomputable section
open Real

def gap (v z : ℝ) : ℝ := budget z v - log (mid z v)

def offsetSlope (z : ℝ) : ℝ := 2*z*(1-z)*(3+z^2)/((1+z)^3*(1+z^2))

def midSlope (z v : ℝ) : ℝ := 1+(1-3*z)*v/2

lemma offset_deriv {z : ℝ} (hz : 0 < z) : HasDerivAt offset (offsetSlope z) z := by
  have hi := hasDerivAt_id' z
  have ha : 1+z ≠ 0 := by positivity
  have hb : 1+z^2 ≠ 0 := by positivity
  have hd := (((hi.pow 2).const_mul 4).div ((hi.const_add 1).pow 2) (pow_ne_zero 2 ha)).sub
    (((hi.pow 2).const_add 1).log hb)
  convert hd using 1
  unfold offsetSlope
  norm_num
  field_simp [ha,hb]
  ring

lemma mid_deriv (z v : ℝ) : HasDerivAt (fun x => mid x v) (midSlope z v) z := by
  have hi := hasDerivAt_id' z
  have hd := hi.add ((((hi.const_sub 1).mul ((hi.const_mul 3).const_add 1)).div_const 4).mul_const v)
  convert hd using 1
  unfold midSlope
  ring

lemma gap_slope {v z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hv : 0 < v) (ht : z*v ≤ 1) :
    offsetSlope z - midSlope z v / mid z v ≤ 0 := by
  have hm := mid_pos hz hz1 hv.le
  have hp := sub_nonneg.mpr hz1
  have hl := sub_nonneg.mpr ht
  apply sub_nonpos.mpr
  calc
    _ ≤ 2*(1-z)/(1+z)^2 := by
      have iden : 2*(1-z)/(1+z)^2 - offsetSlope z =
          2*(1-z)^3/((1+z)^3*(1+z^2)) := by
        unfold offsetSlope
        field_simp
        ring
      exact sub_nonneg.mp (iden.symm ▸ (show (0:ℝ) ≤ 2*(1-z)^3/((1+z)^3*(1+z^2)) by positivity))
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) hm]
      have he : midSlope z v * (1+z)^2 - 2*(1-z) * mid z v =
          (1+3*z^2)*(1-z*v) := by
        unfold mid midSlope coef
        ring
      apply sub_nonneg.mp
      rw [he]
      positivity

lemma mixed_large {z v : ℝ} (hz : 0 < z) (hv1 : 1 ≤ v) (ht : z*v ≤ 1) :
    log (mid z v) ≤ budget z v := by
  have hv : 0 < v := by linarith
  have hq : 0 < 1/v := by positivity
  have hw : 1/v ≤ 1 := by rw [div_le_iff₀ hv]; simpa using hv1
  have he : z ≤ 1/v := (le_div_iff₀ hv).mpr ht
  have hd : gap v (1/v) ≤ gap v z := by
    apply falling he
    intro x hx
    have hp := hz.trans_le hx.1
    have hx1 := hx.2.trans hw
    have ht' := (le_div_iff₀ hv).mp hx.2
    have hh := ((offset_deriv hp).const_add (base v)).sub
      ((mid_deriv x v).log (mid_pos hp hx1 hv.le).ne')
    exact ⟨_,gap_slope hp hx1 hv ht',hh⟩
  have hb := boundary_nn hq hw
  rw [← boundary_identity hq, one_div_one_div] at hb
  exact sub_nonneg.mp (hb.trans hd)

lemma edge_le_mid_sq {z v : ℝ} (hz : 0 < z) (hv : 1 ≤ v) : edge z v ≤ mid z v ^ 2 := by
  have hu : 0 < v := by linarith
  have hh : 0 ≤ (1+3*z)^2*v-8*z := by
    nlinarith [sq_nonneg (1-z), mul_le_mul_of_nonneg_left hv (sq_nonneg (1+3*z))]
  have he : mid z v ^ 2 - edge z v =
      v*(1-z)^2*((1+3*z)^2*v-8*z)/16 := by
    unfold mid coef edge
    ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem envelope {z v : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hv : 0 < v)
    (ht : z*v ≤ 1) : max (mid z v ^ 2) (edge z v) ≤ exp (2*budget z v) := by
  by_cases hs : 1 ≤ v
  · rw [max_eq_left (edge_le_mid_sq hz hs)]
    apply (log_le_iff_le_exp (pow_pos (mid_pos hz hz1 hv.le) 2)).mp
    rw [log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (mixed_large hz hs ht) (by norm_num)
  · have hv1 := (not_le.mp hs).le
    have ht1 : z*1 ≤ 1 := by simpa using hz1
    have h1 : mid z 1 ^ 2 ≤ exp (2*budget z 1) := by
      apply (log_le_iff_le_exp (pow_pos (mid_pos hz hz1 zero_le_one) 2)).mp
      rw [log_pow]
      push_cast
      exact mul_le_mul_of_nonneg_left (mixed_large hz le_rfl ht1) (by norm_num)
    have h2 : budget z 1 ≤ budget z v := add_le_add_right (base_at_one hv hv1) _
    apply le_trans _ (h1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 (by norm_num))))
    apply max_le
    · apply pow_le_pow_left₀ (mid_pos hz hz1 hv.le).le
      exact add_le_add_left (mul_le_mul_of_nonneg_left hv1 (coef_nn hz hz1)) _
    · apply le_trans _ (edge_le_mid_sq hz le_rfl)
      exact add_le_add_left (mul_le_mul_of_nonneg_left hv1
        (mul_nonneg hz.le (show 0 ≤ 1-z^2 by nlinarith))) _

end
end Sharp
