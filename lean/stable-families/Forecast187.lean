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


open Set

def normalize (p : ℝ) := binEntropy p / p
def scaled (t : ℝ) := normalize (exp t) + exp t / 2
def slope (x : ℝ) := log (1-x)/x + x/2

theorem entropy_diff {x : ℝ} (h : 0 < x) (hu : x < 1) :
    HasDerivAt normalize (log (1-x)/x^2) x := by
  have d := (hasDerivAt_binEntropy h.ne' hu.ne).div (hasDerivAt_id' x) h.ne'
  convert d using 1
  · rfl
  · unfold binEntropy
    rw [log_inv, log_inv]
    field_simp
    ring

theorem log_bound {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    0 ≤ (1-x)*log (1-x)+x-x^2/2 := by
  let R (y : ℝ) := (1-y)*log (1-y)+y-y^2/2
  have diff (y : ℝ) (hy : y ∈ Icc (0:ℝ) x) :
      HasDerivAt R (-log (1-y)-y) y := by
    have hp : 0 < 1-y := by linarith [hy.2]
    have d := (hasDerivAt_mul_log hp.ne').comp y ((hasDerivAt_id' y).const_sub 1)
    convert (d.add (hasDerivAt_id' y)).sub (((hasDerivAt_id' y).pow 2).div_const 2) using 1
    · rfl
    · ring
  have hm : MonotoneOn R (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => -log (1-y)-y)
      (convex_Icc _ _) (fun y hy => (diff y hy).continuousAt.continuousWithinAt)
    · exact fun y hy => (diff y (interior_subset hy)).hasDerivWithinAt
    · intro y hy
      have hh : y ≤ x := (interior_subset hy).2
      linarith [log_le_sub_one_of_pos (show 0 < 1-y by linarith)]
  simpa [R] using hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

theorem slope_anti : AntitoneOn slope (Ioo 0 1) := by
  let d (x : ℝ) := ((-1/(1-x))*x - log (1-x))/x^2+1/2
  have h (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt slope (d x) x := by
    have e := hasDerivAt_id' x
    have k := (e.const_sub 1).log (show 1-x ≠ 0 by linarith [hx.2])
    convert (k.div e hx.1.ne').add (e.div_const 2) using 1
    · rfl
    · unfold d
      ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ioo _ _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
  · exact fun x hx => (h x (interior_subset hx)).hasDerivWithinAt
  · intro x h'
    have hx : x ∈ Ioo (0:ℝ) 1 := interior_subset h'
    have h0 := hx.1
    have h1 : 0 < 1-x := by linarith [hx.2]
    unfold d
    field_simp
    nlinarith [log_bound h0.le hx.2, pow_pos h0 3]

theorem scaled_concave : ConcaveOn ℝ (Iio 0) scaled := by
  have h (x : ℝ) (hx : x ∈ Iio (0:ℝ)) : HasDerivAt scaled (slope (exp x)) x := by
    have e := hasDerivAt_exp x
    have d := (entropy_diff (exp_pos x) (exp_lt_one_iff.mpr hx)).comp x e
    convert d.add (e.div_const 2) using 1
    · rfl
    · unfold slope
      have hp := exp_pos x
      field_simp
  apply AntitoneOn.concaveOn_of_deriv (convex_Iio _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  have ax := interior_subset hx
  have ay := interior_subset hy
  rw [(h x ax).deriv, (h y ay).deriv]
  exact slope_anti ⟨exp_pos x,exp_lt_one_iff.mpr ax⟩
    ⟨exp_pos y,exp_lt_one_iff.mpr ay⟩ (exp_le_exp.mpr hxy)

theorem two_forecasts {p q : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hq : 0 < q) (hq' : q ≤ 1/2) :
    normalize (2*p^2) + normalize (2*q^2) + (p-q)^2 ≤ 2*normalize (2*p*q) := by
  have a : log (2*p^2) ∈ Iio (0:ℝ) :=
    log_neg (by positivity) (by nlinarith)
  have b : log (2*q^2) ∈ Iio (0:ℝ) :=
    log_neg (by positivity) (by nlinarith)
  have h := scaled_concave.2 a b (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have e : 1/2 * log (2*p^2)+1/2 * log (2*q^2)=log (2*p*q) := by
    rw [log_mul (by norm_num) (by positivity), log_pow,
      log_mul (by norm_num) (by positivity), log_pow,
      log_mul (by positivity) hq.ne', log_mul (by norm_num) hp.ne']
    norm_num
    ring
  simp only [smul_eq_mul, e, scaled, exp_log (show 0 < 2*p*q by positivity),
    exp_log (show 0 < 2*p^2 by positivity), exp_log (show 0 < 2*q^2 by positivity)] at h
  linarith

#print axioms Frankl187.entropy_diff
#print axioms Frankl187.log_bound
#print axioms Frankl187.scaled_concave
#print axioms Frankl187.two_forecasts
end Frankl187
