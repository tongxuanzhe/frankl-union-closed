import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
noncomputable section
open Real
namespace Frankl192
set_option maxHeartbeats 1150000


theorem second_pair (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
    (5:ℝ)/3 ≤ t/(2*(1-t^2/4)^2) + 1/(t*(1-t^2/4)) := by
  have hw : 0 < 1-t^2/4 := by nlinarith
  have hv : 1-t^2/4 ≤ 1 := by nlinarith [sq_nonneg t]
  have a : t/2 ≤ t/(2*(1-t^2/4)^2) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*(1-t^2/4)^2)]
    have j : (1-t^2/4)^2 ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left j ht.le]
  have b : 1/t+t/4 ≤ 1/(t*(1-t^2/4)) := by
    rw [le_div_iff₀ (by positivity : 0 < t*(1-t^2/4))]
    field_simp
    nlinarith [sq_nonneg (t^2)]
  have c : 5/3 ≤ 1/t+3*t/4 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ht]
    nlinarith [sq_nonneg (9*t-10)]
  linarith

theorem second_many (a c t b : ℝ)
    (ha : a ≤ 4/3) (h0 : 0 ≤ a) (hc : 7/4 ≤ c)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hb : 0 ≤ b) :
    t*a*(1-c*b) ≤ max 0 (4/3-5*b/3) := by
  by_cases h : 0 ≤ 1-c*b
  · apply le_trans _ (le_max_right _ _)
    have g : t*a ≤ 4/3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right g h,mul_le_mul_of_nonneg_right hc hb]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h))
      (le_max_left _ _)

theorem residual_bound (b : ℝ) (_h0 : 0 ≤ b) (h1 : b ≤ 1) :
    (5:ℝ)/18 * (max 0 (b-4/5))^3 ≤ b^4/12 := by
  by_cases h : b ≤ 4/5
  · rw [max_eq_left (by linarith : b-4/5 ≤ 0)]
    norm_num
    positivity
  · rw [max_eq_right (by linarith : 0 ≤ b-4/5)]
    have l : (b-4/5)^3 ≤ (1/5 : ℝ)^3 := by
      gcongr <;> linarith
    have g : (4/5:ℝ)^4 ≤ b^4 := by
      gcongr; linarith
    linarith

theorem cubic_bound (b h1 hs : ℝ) (l : 0 ≤ b) (u : b ≤ 1)
    (a : b^2/2+b^4/12 ≤ h1)
    (d : hs ≤ 2*b^2/3-5*b^3/18+5*(max 0 (b-4/5))^3/18) :
    hs-h1 ≤ b^2/6 - 5*b^3/18 := by linarith [residual_bound b l u]

theorem penalty (b w : ℝ) (l : 0 ≤ b) (h : 0 < w) :
    w*(b^2/6-5*b^3/18)-b^2/2 ≤ (w-3)^2/(40*w)*b := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 40*w)]
  nlinarith only [mul_nonneg l (sq_nonneg (10*w*b-3*(w-3)))]

#print axioms second_pair
#print axioms second_many
#print axioms residual_bound
#print axioms cubic_bound
#print axioms penalty
end Frankl192
