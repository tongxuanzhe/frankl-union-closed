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
namespace Frankl187
set_option maxHeartbeats 1150000


theorem capacity {x y a b : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : a*x+b*y ≤ 1 := by
  nlinarith

theorem fixed_tail {p a x y : ℝ} (hx : 0 < x) (hp : p < 1) :
    p*x*(a*y/x) = (1-p)*y*(a*p/(1-p)) := by
  have h : 0 < 1-p := by linarith
  field_simp

theorem one_probability {p q a b : ℝ} (hp : p < 1) (hq : q < 1) (hab : a+b=1) :
    p*q + (1-p)*q*(a*p/(1-p)) + (1-q)*p*(b*q/(1-q)) = 2*p*q := by
  have h : 0 < 1-p := by linarith
  have k : 0 < 1-q := by linarith
  rw [show a=1-b by linarith]
  field_simp
  ring

theorem correction {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : p ≤ 1/2) (hv : q ≤ 1/2) :
    p*q*((1/p-2)+(1/q-2)) ≤ 1/2 ∧
    p*q*(1+(1/p-2)+(1/q-2)) ≤ 1/2 := by
  have h : p+q-2*p*q ≤ 1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  constructor <;> field_simp <;> nlinarith [mul_pos hp hq]

theorem off_diag {p q A B : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : p ≤ 1/2) (hv : q ≤ 1/2) (hA : A = 1/p-2)
    (hB : B = 1/q-2) (h : 0 < A+B) :
    2*(p-q)^2 ≤ (A-B)^2/(2*(A+B)*(1+A+B)) := by
  have h1 : 0 < 1+A+B := by linarith
  have k := correction hp hq hu hv
  rw [← hA, ← hB] at k
  have j := mul_le_mul k.1 k.2 (show 0 ≤ p*q*(1+A+B) by positivity)
    (show (0:ℝ) ≤ 1/2 by norm_num)
  have eq : p*q*(A-B) = q-p := by
    rw [hA,hB]
    field_simp
    ring
  apply (le_div_iff₀ (show 0 < 2*(A+B)*(1+A+B) by positivity)).mpr
  rw [show p-q = -(p*q*(A-B)) by linarith]
  nlinarith only [mul_le_mul_of_nonneg_right j (sq_nonneg (A-B))]

theorem conditional_gap {x y v v' w u : ℝ} (hv : v' = (1-y)*w)
    (h : u ≤ v/2+(1-x)*w/2) : (x-y)*w/2 ≤ (v+v')/2-u := by
  linarith

#print axioms Frankl187.capacity
#print axioms Frankl187.fixed_tail
#print axioms Frankl187.one_probability
#print axioms Frankl187.correction
#print axioms Frankl187.off_diag
#print axioms Frankl187.conditional_gap
end Frankl187
