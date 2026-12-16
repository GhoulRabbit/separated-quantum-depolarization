import Sharp.Envelope

/-!
Dimensionless mixed-corner lemma. With w the square root of the odds,
z = 1/w and v = w/s. For 0 ≤ t ≤ 1 the two normalized affine coordinates
are z+(1-z)t and z+(1-z)(1-t).
-/
namespace Sharp
noncomputable section
open Real

def factor (z v t : ℝ) := z+v*((z+(1-z)*t)^2-z^2)
def product (z v t : ℝ) := factor z v t * factor z v (1-t)
def target (z v : ℝ) := base v - log (1+z^2) + -2*z^2*log z/(1-z^2)

lemma factor_pos {z v t : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hv : 0 < v)
    (ht : 0 ≤ t) : 0 < factor z v t := by
  have hh : z ≤ z+(1-z)*t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hz1) ht)
  exact add_pos_of_pos_of_nonneg hz (mul_nonneg hv.le
    (sub_nonneg.mpr (pow_le_pow_left₀ hz.le hh 2)))

set_option maxHeartbeats 800000 in
lemma parabola (z v t : ℝ) :
    product z v t =
      (1-4*t*(1-t))*edge z v + 4*t*(1-t)*mid z v^2 -
        (1-z)^4 * v^2 * (4*t*(1-t)) * (1-4*t*(1-t))/16 := by
  unfold product factor edge mid coef
  ring

lemma product_le (z v : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    product z v t ≤ max (mid z v^2) (edge z v) := by
  let c := max (mid z v^2) (edge z v)
  have a : 0 ≤ 4*t*(1-t) := mul_nonneg (by positivity) (sub_nonneg.mpr ht1)
  have b : 0 ≤ 1-4*t*(1-t) := by nlinarith [sq_nonneg (2*t-1)]
  rw [parabola]
  apply le_trans (sub_le_self _ (by positivity))
  have he : edge z v ≤ c := le_max_right _ _
  have hm : mid z v ^ 2 ≤ c := le_max_left _ _
  calc
    _ ≤ (1-4*t*(1-t))*c + 4*t*(1-t)*c :=
      add_le_add (mul_le_mul_of_nonneg_left he b) (mul_le_mul_of_nonneg_left hm a)
    _ = c := by ring

/-- The full dimensionless expression is controlled uniformly in the segment parameter. -/
theorem mixed {z v t : ℝ} (hz : 0 < z) (hz1 : z < 1) (hv : 0 < v)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : z*v ≤ 1) :
    log (product z v t)/2 ≤ target z v := by
  have hp : 0 < product z v t :=
    mul_pos (factor_pos hz hz1.le hv ht) (factor_pos hz hz1.le hv (sub_nonneg.mpr ht1))
  have hh := (log_le_iff_le_exp hp).mpr ((product_le z v ht ht1).trans (envelope hz hz1.le hv h))
  unfold budget offset at hh
  unfold target
  linarith [bound_for_log hz hz1]

end
end Sharp
