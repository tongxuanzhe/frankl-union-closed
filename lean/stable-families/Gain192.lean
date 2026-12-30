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


theorem and_cost (s : ℕ) (h : 2 ≤ s) :
    1 - 2*((1:ℝ)/2)^s ≤ (s:ℝ)/4 := by
  by_cases hu : s ≤ 3
  · interval_cases s <;> norm_num
  · have l : (4:ℝ) ≤ s := by exact_mod_cast (show 4 ≤ s from by omega)
    linarith [show (0:ℝ) ≤ (1/2)^s by positivity]

theorem entropy_factor (s : ℕ) (h : 1 ≤ s) :
    (s:ℝ)*(1/2)^s ≤ 1/2 := by
  induction s with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · norm_num
    · have j := ih (by omega)
      rw [pow_succ, Nat.cast_succ]
      have hc : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by simp
      linarith [mul_le_mul_of_nonneg_right hc
        (show (0:ℝ) ≤ (1/2)^(m+1) by positivity)]

theorem ratio_tight (k w : ℝ) (hk : 79/10 ≤ k) (hw : k-1 ≤ w)
    (hw' : w ≤ k+1) :
    (6/5)*((k+1)/2)+(w-3)^2/(40*w) ≤ k*(255/256)*log 2 := by
  have p : 0 < w := by linarith
  have bound : (w-3)^2/(40*w) ≤ (k-2)^2/(40*(k+1)) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 40*w) (by linarith : 0 < 40*(k+1))]
    have h9 : 0 ≤ (k+1)*w-9 := by nlinarith
    nlinarith only [mul_nonneg (by linarith : 0 ≤ k+1-w) h9]
  have lower : k*(255/256)*(693/1000) ≤ k*(255/256)*log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9])
      (by linarith : 0 ≤ k*(255/256))
  apply le_trans _ lower
  have e : (k-2)^2/(40*(k+1)) ≤ k*(255/256)*(693/1000) - 6/5*((k+1)/2) := by
    rw [div_le_iff₀ (by linarith : 0 < 40*(k+1))]
    nlinarith [sq_nonneg (k-79/10)]
  linarith

theorem total_gain (k w m y z : ℝ) (hk : 79/10 ≤ k) (hw : k-1 ≤ w)
    (hw' : w ≤ k+1) (hm : m ≤ (k+1)/2)
    (hy : 0 ≤ y) (hz : y*(255/256) ≤ z) (hz' : z ≤ y) :
    (6/5)*m*y ≤ k*log 2*z - (w-3)^2/(40*w)*z := by
  have p : 0 < w := by linarith
  have logs : 0 ≤ k*log 2 := mul_nonneg (by linarith) (by linarith [Real.log_two_gt_d9])
  have hh : 0 ≤ (w-3)^2/(40*w) := by positivity
  linarith only [mul_le_mul_of_nonneg_right (ratio_tight k w hk hw hw') hy,
    mul_le_mul_of_nonneg_left hz logs, mul_le_mul_of_nonneg_left hz' hh,
    mul_le_mul_of_nonneg_right hm hy]

theorem excess (q q' x x' : ℝ) :
    (1-q')-(q'-x')-(x-(2*q-1)) = 2*(q-q')-(x-x') := by ring

theorem universal_drop (q q' x x' u e : ℝ)
    (h : x' ≤ x) (hu : u = x-(2*q-1))
    (g : 6/5*u ≤ 1-q'-(q'-x')+e) :
    u/10 + (x-x')/2 ≤ q-q'+e/2 ∧ u/10 ≤ q-q'+e/2 := by
  constructor <;> linarith

#print axioms and_cost
#print axioms entropy_factor
#print axioms ratio_tight
#print axioms total_gain
#print axioms excess
#print axioms universal_drop
end Frankl192
