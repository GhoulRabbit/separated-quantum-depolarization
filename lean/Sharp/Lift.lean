import Sharp.Basics

/-! The endpoint losses in the real exponent doubling step. -/
namespace Lift
noncomputable section

def cost (w v : ℝ) : ℝ := w^2*(v^4-1)/(v^2*(w^4-1))
def loss (w v : ℝ) : ℝ := (v-1)^2/v + cost w v*((w-1)^2/w)
def slack (w v : ℝ) : ℝ := 2*(w^2*v^2-1)*w^2*(v^2-1)/((1+w^2*v^2)*(w^2+1))

def polyA (x y : ℝ) : ℝ :=
  2*x^4 + 8*x^3 + 14*x^2 + 8*x
  + y^4*(x^4 + 4*x^3 + 7*x^2 + 6*x + 2)
  + y^3*(4*x^4 + 16*x^3 + 28*x^2 + 24*x + 8)
  + y^2*(7*x^4 + 28*x^3 + 49*x^2 + 41*x + 14)
  + y*(6*x^4 + 24*x^3 + 41*x^2 + 30*x + 8)

def polyB (x y : ℝ) : ℝ :=
  x^7 + 6*x^6 + 15*x^5 + 20*x^4 + 14*x^3 + 4*x^2
  + y^4*(x^3 + 3*x^2 + 4*x + 2)
  + y^3*(4*x^4 + 15*x^3 + 23*x^2 + 17*x + 4)
  + y^2*(6*x^5 + 27*x^4 + 49*x^3 + 45*x^2 + 20*x + 4)
  + y*(4*x^6 + 21*x^5 + 45*x^4 + 50*x^3 + 30*x^2 + 12*x + 4)

set_option maxHeartbeats 1200000

lemma polynomials {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ polyA x y ∧ 0 ≤ polyB x y := by
  unfold polyA polyB
  constructor <;> positivity

lemma endpoint_slack {w v : ℝ} (hw : 1 < w) (hv : w ≤ v) :
    2 * loss w v ≤ slack w v := by
  have hw0 : 0 < w := by linarith
  have hv0 : 0 < v := by linarith
  have hw4 : 0 < w^4-1 := by
    exact sub_pos.mpr (one_lt_pow₀ hw (by decide))
  have hp := (polynomials (x := w-1) (y := v-1) (by linarith) (by linarith)).1
  have ht : 0 ≤ v*w-1 := by
    have h : 1*1 ≤ v*w := mul_le_mul (by linarith) hw.le (by norm_num) hv0.le
    linarith
  have h1 : 0 ≤ v - 1 := by linarith
  have eq : slack w v - 2 * loss w v =
      2*(v-1)*(v*w-1)*polyA (w-1) (v-1)/(v^2*(w+1)*(w^2+1)*(v^2*w^2+1)) := by
    unfold slack loss cost polyA
    field_simp
    ring
  apply sub_nonneg.mp
  rw [eq]
  positivity

lemma endpoint_gain {w v : ℝ} (hw : 1 < w) (hv : w ≤ v) :
    loss w v ≤ cost w v * (w^2-1) * (1-1/v) := by
  have hw0 : 0 < w := by linarith
  have hv0 : 0 < v := by linarith
  have hw4 : 0 < w^4-1 := by
    exact sub_pos.mpr (one_lt_pow₀ hw (by decide))
  have hp := (polynomials (x := w-1) (y := v-w) (by linarith) (by linarith)).2
  have h1 : 0 ≤ v - 1 := by linarith
  have eq : cost w v * (w^2-1) * (1-1/v) - loss w v =
      (v-1)*polyB (w-1) (v-w)/(v^3*(w+1)*(w^2+1)) := by
    unfold loss cost polyB
    field_simp
    ring
  apply sub_nonneg.mp
  rw [eq]
  positivity

/-- Transfer the two rational estimates from the endpoint, given the
secant-slope comparison proved in the text. -/
lemma transfer {w v r z : ℝ} (hw : 1 < w) (hv : w ≤ v)
    (hr : 1 < r) (hz : 1 < z) (hzv : z ≤ v)
    (hsec : ((r-1)^2/r)/(1-1/z) ≤ ((w-1)^2/w)/(1-1/v)) :
    (z-1)^2/z + cost w v*((r-1)^2/r) ≤ slack w v ∧
    (z-1)^2/z + cost w v*((r-1)^2/r) ≤ cost w v*(w^2-1)*(1-1/z) := by
  have hp : 0 < w := by linarith
  have hs : 0 < v := by linarith
  have ht : 0 < r := by linarith
  have hu : 0 < z := by linarith
  have h1 : 0 < 1-1/v := sub_pos.mpr ((div_lt_iff₀ hs).mpr (by linarith))
  have h2 : 0 < 1-1/z := sub_pos.mpr ((div_lt_iff₀ hu).mpr (by linarith))
  have h3 : 1-1/z ≤ 1-1/v := by gcongr
  have hA : 0 < cost w v := by
    have hw4 : 0 < w^4-1 := sub_pos.mpr (one_lt_pow₀ hw (by decide))
    have hv4 : 0 < v^4-1 := sub_pos.mpr (one_lt_pow₀ (hw.trans_le hv) (by decide))
    unfold cost
    positivity
  have hB : 0 ≤ loss w v := by
    unfold loss
    positivity
  have hg : ((z-1)^2/z+cost w v*((r-1)^2/r))/(1-1/z) ≤ loss w v/(1-1/v) := by
    unfold loss
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
    apply add_le_add _ (mul_le_mul_of_nonneg_left hsec hA.le)
    have hzt : 0 < z-1 := by linarith
    have hvt : 0 < v-1 := by linarith
    calc
      _ = z - 1 := by field_simp; ring
      _ ≤ v - 1 := by linarith
      _ = _ := by field_simp; ring
  refine ⟨?_, (div_le_iff₀ h2).mp (hg.trans ((div_le_iff₀ h1).mpr (endpoint_gain hw hv)))⟩
  have hrat : loss w v/(1-1/v) ≤ loss w v/(1-1/z) := by gcongr
  have hb := (div_le_div_iff_of_pos_right h2).mp (hg.trans hrat)
  linarith [endpoint_slack hw hv]

end
end Lift
