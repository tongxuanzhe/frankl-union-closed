import Adaptive204
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


theorem chord_log {t : ℝ} (hp : 0 < t) (hu : t ≤ 1/2) :
    -(2*t)*log 2 ≤ log (1-t) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ)/2 ∈ Set.Ioi 0 by norm_num)
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2*t by positivity) (show 0 ≤ 1-2*t by linarith) (by ring)
  simp only [smul_eq_mul,log_div one_ne_zero (show (2:ℝ) ≠ 0 by norm_num),log_one] at h
  rw [show 2*t*(1/2)+(1-2*t)*1=1-t by ring] at h
  linarith

def arc (t : ℝ) := (bh t - 2 * √(2*t))/t

theorem arc_slope {t : ℝ} (hp : 0 < t) (hu : t ≤ 1/2) :
    HasDerivAt arc ((log (1-t)/log 2 + √(2*t))/t^2) t := by
  have hl := log2p
  have hs := sqrt_pos.mpr (show 0 < 2*t by positivity)
  have hx : t ≠ 1 := by linarith
  have hm : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul (2:ℝ)
  have hb := (hasDerivAt_binEntropy hp.ne' hx).div_const (log 2)
  have hg := ((hm.sqrt (by positivity)).const_mul (2:ℝ))
  have h := (hb.sub hg).div (hasDerivAt_id' t) hp.ne'
  convert h using 1
  · rfl
  change (log (1-t)/log 2 + √(2*t))/t^2 =
    (((log (1-t)-log t)/log 2 - 2*(2/(2*√(2*t))))*t -
    (binEntropy t/log 2-2*√(2*t))*1) /t^2
  congr 1
  unfold binEntropy
  simp only [log_inv]
  field_simp
  have ha : (√(t*2))^2 * log 2=t*2 * log 2 := by rw [Real.sq_sqrt (by positivity)]
  nlinarith

theorem arc_up : MonotoneOn arc (Set.Ioc 0 (1/2)) := by
  have h (x) (hx : x ∈ Set.Ioc (0:ℝ) (1/2)) := arc_slope hx.1 hx.2
  apply monotoneOn_of_deriv_nonneg (convex_Ioc ..)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  have hp := interior_subset hx
  rw [(h _ hp).deriv]
  apply div_nonneg _ (sq_nonneg x)
  have k : 2*x ≤ √(2*x) := by
    have e : 0 ≤ 2*x := by linarith [hp.1]
    have g := Real.sq_sqrt e
    nlinarith [Real.sqrt_nonneg (2*x), hp.2]
  have l := (le_div_iff₀ log2p).mpr (chord_log hp.1 hp.2)
  linarith

theorem arc_bound {t : ℝ} (hp : 0 ≤ t) (hu : t ≤ 1/2) :
    bh t+2*t ≤ 2*√(2*t) := by
  rcases hp.eq_or_lt with h|h
  · simp [←h,bh0]
  have k := arc_up ⟨h,hu⟩ (show (1:ℝ)/2 ∈ Set.Ioc 0 (1/2) by norm_num) hu
  unfold arc at k
  rw [bh_half, show (2:ℝ)*(1/2)=1 by norm_num,Real.sqrt_one] at k
  linarith [(div_le_iff₀ h).mp k]

#print axioms chord_log
#print axioms arc_slope
#print axioms arc_up
#print axioms arc_bound
end Frankl204
