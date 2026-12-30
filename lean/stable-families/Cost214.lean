import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open Real

variable {a b c d p x z y : ℝ}

def cost (p x z y : ℝ) := p * (log x + log z - log p) + (1-p) * log y
def ent (a b c d : ℝ) := -(a*log a + b*log b + c*log c + d*log d)

theorem cancel_cost (m : p+x+z+y = 1) :
    ent p x z y + ((x+y)+(z+y))*log y + (1-(x+y))*log z +
      (1-(z+y))*log x = cost p x z y := by
  unfold cost ent
  rw [← m]
  ring

theorem cost_gap (m : a+b+c+d = 1) :
    ent a b c d + log b + log c - cost a b c d =
      (c+d)*(log b - log d) + (b+d)*(log c - log d) := by
  unfold cost ent
  rw [show 1-a = b+c+d by linarith]
  linear_combination -(log b + log c)*m

theorem cost_le (m : a+b+c+d = 1) (hd : 0 < d) (hb : d ≤ b) (hc : d ≤ c) :
    cost a b c d ≤ ent a b c d + log b + log c := by
  have e := cost_gap m
  have h₁ := log_le_log hd hb
  have h₂ := log_le_log hd hc
  have g₁ := mul_nonneg (by linarith : 0 ≤ c+d) (sub_nonneg.mpr h₁)
  have g₂ := mul_nonneg (by linarith : 0 ≤ b+d) (sub_nonneg.mpr h₂)
  linarith

theorem log_touch (hp : 0 < p) (hx : 0 < x) :
    log x - log p ≤ (x-p)/p := by
  rw [← Real.log_div hx.ne' hp.ne',sub_div,div_self hp.ne']
  exact log_le_sub_one_of_pos (div_pos hx hp)

theorem corr_slope (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b*c < a*d) : log b + log c - log a - log d < 0 := by
  have e := Real.log_lt_log (mul_pos hb hc) h
  rw [log_mul hb.ne' hc.ne',log_mul ha.ne' hd.ne'] at e
  linarith

#print axioms cancel_cost
#print axioms cost_gap
#print axioms cost_le
#print axioms log_touch
#print axioms corr_slope
end Frankl214
