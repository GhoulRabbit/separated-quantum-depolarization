import Sharp.Lift
import Sharp.Energy

/-! The quadratic penalty, its exact coefficient and the averaged comparison. -/
namespace Lift
noncomputable section
set_option maxHeartbeats 1400000

lemma coefficients {w v : ℝ} (hw : 1 < w) (hv : w ≤ v) :
    let m := 1/(1+w^2*v^2)
    let a := (w^2*v^2-1)/(w^2-1)
    let d := w^2-1
    m*(a*d+2)=1 ∧ (a/(d+2)-m)/(1-m)=cost w v ∧
      (m*a^2-a/(d+2))*d^2=slack w v := by
  have hw0 : 0 < w := by linarith
  have hv0 : 0 < v := by linarith
  have hw2 : 0 < w^2-1 := sub_pos.mpr (one_lt_pow₀ hw (by decide))
  have hw4 : 0 < w^4-1 := sub_pos.mpr (one_lt_pow₀ hw (by decide))
  have hm : 0 < 1-1/(1+w^2*v^2) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < 1+w^2*v^2)).mpr
    have hh : 0 < w^2*v^2 := by positivity
    linarith
  dsimp
  unfold cost slack
  rw [show w^2-1+2=w^2+1 by ring]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

/-- Averaging the two possible orientations of a rectangular matrix.
n is the binary squared norm of the array after squaring the two values.
t is its mean, g is the excess in the averaged mean divided by m*h^2.
l is the excess in the squared norm of the linear term.
The matrix bounds for the input averages are the hypotheses ht and hn. -/
theorem averaged {m h b B g l D t n t₁ t₂ n₁ n₂ : ℝ}
    (hm : 0 ≤ m) (hg : 0 ≤ g) (hB : 1 ≤ B) (hb : b^2 ≤ t)
    (ht : (t₁+t₂)/2 = t+m*h^2*g)
    (hn : (n₁+n₂)/2 ≤ n+m*h^2*(b^2*(l+2*g)-D*(4*b*h+h^2))) :
    (B*n₁-(B-1)*t₁^2+(B*n₂-(B-1)*t₂^2))/2 ≤
       B*n-(B-1)*t^2 + m*h^2*(b^2*(B*l+2*g)-B*D*(4*b*h+h^2)) := by
  have hgap : t^2+2*b^2*m*h^2*g ≤ (t₁^2+t₂^2)/2 := by
    have h₁ := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*m*h^2*g by positivity)
    have h₂ : ((t₁+t₂)/2)^2 ≤ (t₁^2+t₂^2)/2 := by
      linarith only [sq_nonneg (t₁-t₂)]
    rw [ht] at h₂
    linarith only [h₁,h₂,sq_nonneg (m*h^2*g)]
  have hx := mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hB)
  have hy := mul_le_mul_of_nonneg_left hn (show 0 ≤ B by linarith)
  linarith only [hx,hy]

end
end Lift
