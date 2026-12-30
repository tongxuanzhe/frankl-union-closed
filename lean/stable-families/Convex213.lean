import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
noncomputable section
open Finset
namespace Frankl213
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

def hlog (x : ℝ) := x * log x
def extra (x : ℝ) := hlog x - (1 + log 2) * x + 2
def base (x : ℝ) := hlog x + (log 2 - 1) * x

theorem hlog_zero : hlog 0 = 0 := by simp [hlog]

theorem hlog_mul (x y : ℝ) : hlog (x*y) = y*hlog x+x*hlog y := by
  by_cases a : x = 0
  · simp [hlog,a]
  by_cases b : y = 0
  · simp [hlog,b]
  unfold hlog
  rw [Real.log_mul a b]
  ring

theorem hlog_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (1 + log y)*x - y ≤ hlog x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h,hlog_zero]
    linarith
  have e := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at e
  have b := mul_le_mul_of_nonneg_right e h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at b
  unfold hlog
  linarith

theorem extra_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ extra x := by
  unfold extra
  linarith [hlog_tangent hx (show (0:ℝ)<2 by norm_num)]

theorem base_tangent {a : ℝ} (ha : 0 ≤ a) : a * log 2 - 1 ≤ base a := by
  have h := hlog_tangent ha (show (0:ℝ)<1 by norm_num)
  rw [Real.log_one] at h
  unfold base
  linarith

theorem log_two_bounds : 0 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · exact log_nonneg (by norm_num)
  · linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

#print axioms hlog_zero
#print axioms hlog_mul
#print axioms hlog_tangent
#print axioms extra_nonneg
#print axioms base_tangent
#print axioms log_two_bounds
end Frankl213
