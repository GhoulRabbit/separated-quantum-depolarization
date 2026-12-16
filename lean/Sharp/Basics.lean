import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-! Scalar calculus for the mixed spectral corner. All logarithms are natural. -/
namespace Sharp
noncomputable section

open Real Set

lemma falling {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ c ≤ 0, HasDerivAt f c x) : f b ≤ f a := by
  have ha : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro x hxx
      obtain ⟨c, _, hc⟩ := h x hxx
      exact hc.continuousAt.continuousWithinAt
    · intro x hxx
      obtain ⟨c, _, hc⟩ := h x (interior_subset hxx)
      exact hc.differentiableAt.differentiableWithinAt
    · intro x hxx
      obtain ⟨c, h0, hc⟩ := h x (interior_subset hxx)
      rw [hc.deriv]
      exact h0
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- An elementary logarithm estimate on (0,1]. -/
lemma log_upper {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    log z ≤ 2 * (z-1)/(1+z) := by
  let f := fun x : ℝ => 2 * (x-1)/(1+x) - log x
  have he : f 1 ≤ f z := by
    apply falling hz1
    intro x hx
    have hp := hz.trans_le hx.1
    have hi := hasDerivAt_id' x
    have hd := ((((hi.sub_const 1).const_mul 2).div (hi.const_add 1)
      (show (1:ℝ) + x ≠ 0 by positivity)).sub (hi.log hp.ne'))
    refine ⟨_, ?_, hd⟩
    change (2 * 1 * (1+x) - 2*(x-1)*1)/(1+x)^2 - 1/x ≤ 0
    field_simp
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith [sq_nonneg (1-x)]
  simp only [f, sub_self, mul_zero, zero_div, log_one] at he
  linarith

def base (v : ℝ) : ℝ := log (1+v^2) - 2*v^2/(1+v^2)
def offset (z : ℝ) : ℝ := 4*z^2/(1+z)^2 - log (1+z^2)
def coef (z : ℝ) : ℝ := (1-z)*(1+3*z)/4
def mid (z v : ℝ) : ℝ := z+coef z*v
def edge (z v : ℝ) : ℝ := z^2 + z*(1-z^2)*v
def budget (z v : ℝ) : ℝ := base v + offset z

lemma coef_nn {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ coef z := by
  unfold coef
  have hh := sub_nonneg.mpr hz1
  positivity

lemma mid_pos {z v : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hv : 0 ≤ v) :
    0 < mid z v := add_pos_of_pos_of_nonneg hz (mul_nonneg (coef_nn hz hz1) hv)

lemma edge_nn {z v : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hv : 0 ≤ v) :
    0 ≤ edge z v := by
  have h : 0 ≤ 1-z^2 := by nlinarith
  unfold edge
  positivity

lemma base_at_one {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : base 1 ≤ base v := by
  apply falling hv1
  intro x hx
  have hp := hv.trans_le hx.1
  have hi := (hasDerivAt_id' x).pow 2
  have he : (1:ℝ)+x^2 ≠ 0 := by positivity
  have hd := ((hi.const_add 1).log he).sub ((hi.const_mul 2).div (hi.const_add 1) he)
  have hl : x^2 ≤ 1 := by nlinarith [hx.2]
  refine ⟨2*x*(x^2-1)/(1+x^2)^2, ?_, ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl)) (sq_nonneg _)
  · convert hd using 1
    norm_num
    field_simp [he]
    ring

lemma bound_for_log {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    4*z^2/(1+z)^2 ≤ -2*z^2*log z/(1-z^2) := by
  have hd : 0 < 1-z^2 := by nlinarith
  have h := log_upper hz hz1.le
  calc
    _ = -2*z^2*(2*(z-1)/(1+z))/(1-z^2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left h (by nlinarith [sq_nonneg z])) hd.le

end
end Sharp
