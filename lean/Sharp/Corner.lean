import Sharp.Mixed

/-! The mixed pointwise inequality in the variables of the proof. -/
namespace Sharp
noncomputable section
open Real

def affine (w t : ℝ) : ℝ := (1-t)+t*w
def mixedProduct (w s t : ℝ) : ℝ :=
  ((affine w t)^2 + s-1)*((affine w (1-t))^2+s-1)/(s^2*w^2)
def kernel (L s : ℝ) : ℝ :=
  L*log L/(L-1) - log ((1+L)*s^2/(s^2+L)) - 2*L/(s^2+L)

lemma factor_form {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (t : ℝ) :
    factor (1/w) (w/s) t = (affine w t ^ 2+s-1)/(s*w) := by
  unfold factor affine
  field_simp
  ring

lemma same_product {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (t : ℝ) :
    product (1/w) (w/s) t = mixedProduct w s t := by
  unfold product mixedProduct
  rw [factor_form hw hs, factor_form hw hs, div_mul_div_comm, ← pow_two, mul_pow]

set_option maxHeartbeats 2000000 in
lemma same_target {w s : ℝ} (hw : 1 < w) (hs : 0 < s) :
    target (1/w) (w/s) = kernel (w^2) s := by
  have hp : 0 < w := by linarith
  have hq : 0 < w^2-1 := by nlinarith
  have he : 1-(1/w)^2 ≠ 0 := by
    have h : 1/w < 1 := by rw [div_lt_iff₀ hp]; simpa
    have h' : 0 < 1/w := by positivity
    have h'' : 0 < 1-(1/w)^2 := by nlinarith
    exact h''.ne'
  have f : 1+(w/s)^2=(s^2+w^2)/s^2 := by field_simp
  have g : 1+(1/w)^2=(1+w^2)/w^2 := by field_simp; ring
  have j : -2*(1/w)^2*log (1/w)/(1-(1/w)^2) = log (w^2)/(w^2-1) := by
    rw [one_div w,log_inv,log_pow]
    push_cast
    field_simp [hq.ne',he]
  unfold target base kernel
  rw [j, f, g, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  field_simp [hq.ne']
  ring

/-- The exact pointwise estimate for every nontrivial mixed corner. -/
theorem mixed_corner {w s t : ℝ} (hw : 1 < w) (hs : 1 ≤ s)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    log (mixedProduct w s t)/2 ≤ kernel (w^2) s := by
  have hp : 0 < w := by linarith
  have hq : 0 < s := by linarith
  have h : 1/w < 1 := by rw [div_lt_iff₀ hp]; simpa
  have hu : 1/w * (w/s) ≤ 1 := by
    rw [show 1/w * (w/s)=1/s by field_simp, div_le_iff₀ hq]
    simpa
  rw [← same_product hp hq t, ← same_target hw hq]
  exact mixed (by positivity) h (by positivity) ht ht1 hu

end
end Sharp
