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


/-- log 2 times the diagonal correction, expressed in terms of p. -/
def H (p : ℝ) := (p-1/(2*p))*log (1-2*p^2) - p*log p/2 +
  (1-3*p/2)*log (2-3*p)+(p-1)*log 2

def H1 (p : ℝ) := (1+1/(2*p^2))*log (1-2*p^2) - log p/2 -
  3/2*log (2-3*p)+log 2

def H2 (p : ℝ) := -log (1-2*p^2)/p^3 - 4/(p*(1-2*p^2)) + 3/(p*(2-3*p))

theorem origin : H (1/2) = 0 ∧ H1 (1/2) = 0 := by
  norm_num [H,H1,show log ((1:ℝ)/2) = -log 2 by rw [log_div one_ne_zero (by norm_num),log_one]; ring]
  constructor <;> ring

theorem H_deriv {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2) :
    HasDerivAt H (H1 p) p := by
  have ha : 0 < 1-2*p^2 := by nlinarith
  have hb : 0 < 2-p*3 := by linarith
  have hbs : 0 < 2-3*p := by linarith
  have e := hasDerivAt_id' p
  have r := (hasDerivAt_const p (1:ℝ)).div (e.const_mul 2) (show 2*p ≠ 0 by positivity)
  have a := (((e.pow 2).const_mul 2).const_sub 1).log ha.ne'
  have b := ((e.const_mul 3).const_sub 2).log hbs.ne'
  have h := ((((e.sub r).mul a).sub ((hasDerivAt_mul_log hp.ne').div_const 2)).add
    ((((e.const_mul 3).div_const 2).const_sub 1).mul b)).add
    ((e.sub_const 1).mul_const (log 2))
  convert h using 1
  · rfl
  · unfold H1
    dsimp
    field_simp [hb,hbs]
    ring

theorem H1_deriv {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2) :
    HasDerivAt H1 (H2 p) p := by
  have ha : 0 < 1-2*p^2 := by nlinarith
  have hb : 0 < 2-p*3 := by linarith
  have hbs : 0 < 2-3*p := by linarith
  have e := hasDerivAt_id' p
  have r := (hasDerivAt_const p (1:ℝ)).div ((e.pow 2).const_mul 2)
    (show 2*p^2 ≠ 0 by positivity)
  have a := (((e.pow 2).const_mul 2).const_sub 1).log ha.ne'
  have b := ((e.const_mul 3).const_sub 2).log hbs.ne'
  have h := ((((r.const_add 1).mul a).sub ((e.log hp.ne').div_const 2)).sub
    (b.const_mul (3/2))).add_const (log 2)
  convert h using 1
  · rfl
  · unfold H2
    dsimp
    field_simp [hb,hbs]
    ring

theorem upper_curvature {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2) :
    H2 p ≤ 8 := by
  have ha : 0 < 1-2*p^2 := by nlinarith
  have hb : 0 < 2-p*3 := by linarith
  have hbs : 0 < 2-3*p := by linarith
  have k := log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [log_inv] at k
  have k' : -log (1-2*p^2) ≤ 2*p^2/(1-2*p^2) := by
    apply k.trans
    field_simp
    linarith
  have j := div_le_div_of_nonneg_right k' (show 0 ≤ p^3 by positivity)
  unfold H2
  calc
    _ ≤ -2/p + 3/(p*(2-3*p)) := by
      gcongr
      apply le_trans (sub_le_sub j (le_refl _))
      field_simp
      nlinarith
    _ ≤ 8 := by
      field_simp [hb,hbs]
      nlinarith

#print axioms Frankl187.origin
#print axioms Frankl187.H_deriv
#print axioms Frankl187.H1_deriv
#print axioms Frankl187.upper_curvature
end Frankl187
