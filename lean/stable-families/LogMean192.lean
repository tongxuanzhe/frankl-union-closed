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


open Set Filter Topology

def leftLog (x : ℝ) := -log x
def tailLog (x : ℝ) := -log (1-x)
def logMean (x : ℝ) := x / tailLog x
def negSlope (x : ℝ) := (x/(1-x) - tailLog x)/(tailLog x)^2
def prodLog (x : ℝ) := leftLog x * tailLog x
def speed (x : ℝ) := prodLog x * negSlope x

theorem left_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < leftLog x :=
  neg_pos.mpr (log_neg hx.1 hx.2)
theorem tail_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < tailLog x :=
  neg_pos.mpr (log_neg (sub_pos.mpr hx.2) (by linarith [hx.1]))

theorem tail_deriv {x : ℝ} (hx : x < 1) :
    HasDerivAt tailLog (1/(1-x)) x := by
  have h : 0 < 1-x := by linarith
  convert (((hasDerivAt_id' x).const_sub 1).log h.ne').neg using 1
  · rfl
  ring

theorem mean_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt logMean (-negSlope x) x := by
  convert (hasDerivAt_id' x).div (tail_deriv hx.2) (tail_pos hx).ne' using 1
  · rfl
  simp only [negSlope]
  ring

theorem slope_nn {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ negSlope x := by
  have h : 0 < 1-x := sub_pos.mpr hx.2
  have g := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at g
  have eq : (1-x)⁻¹-1 = x/(1-x) := by field_simp; ring
  rw [eq] at g
  exact div_nonneg (sub_nonneg.mpr g) (sq_nonneg _)

lemma mon_segment {f d : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hn : ∀ x ∈ Ioo a b, 0 ≤ d x) : f a ≤ f b := by
  have m := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (by rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro x hx; rw [(hd x hx).deriv]; exact hn x hx)
  exact m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem log_trapezoid {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    2*x ≤ (2-x)*tailLog x := by
  let f := fun t : ℝ => tailLog t - 2*t/(2-t)
  let d := fun t : ℝ => t^2 / ((1-t)*(2-t)^2)
  have hd : ∀ t : ℝ, t < 1 → HasDerivAt f (d t) t := by
    intro t ht
    have p : 0 < 1-t := by linarith
    have q : 0 < 2-t := by linarith
    convert (tail_deriv ht).sub (((hasDerivAt_id' t).const_mul 2).div
      ((hasDerivAt_id' t).const_sub 2) q.ne') using 1
    simp only [d]
    field_simp
    ring
  have step : f 0 ≤ f x := by
    apply mon_segment (d := d) hx.1.le
    · intro y hy
      exact (hd y (hy.2.trans_lt hx.2)).continuousAt.continuousWithinAt
    · exact fun t ht => hd t (ht.2.trans hx.2)
    · intro t ht
      exact div_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (ht.2.trans hx.2).le) (sq_nonneg _))
  have v : 0 < 2-x := by linarith [hx.2]
  have g : 2*x/(2-x) ≤ tailLog x := by
    have h0 : f 0 = 0 := by simp [f,tailLog]
    rw [h0] at step
    exact sub_nonneg.mp step
  linarith [(div_le_iff₀ v).mp g]

theorem slope_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt negSlope (((2-x)*tailLog x - 2*x)/((1-x)^2*tailLog x^3)) x := by
  have u := tail_pos hx
  have v : 0 < 1-x := sub_pos.mpr hx.2
  convert (((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) v.ne').sub
    (tail_deriv hx.2)).div ((tail_deriv hx.2).pow 2) (pow_ne_zero 2 u.ne') using 1
  · rfl
  norm_num [Pi.pow_apply, Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

theorem slope_mono : MonotoneOn negSlope (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  have u : Icc a b ⊆ Ioo (0:ℝ) 1 := fun _ ht =>
    ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  apply mon_segment (d := fun x => ((2-x)*tailLog x - 2*x)/((1-x)^2*tailLog x^3)) hab
  · exact fun _ ht => (slope_deriv (u ht)).continuousAt.continuousWithinAt
  · exact fun _ ht => slope_deriv (u (Ioo_subset_Icc_self ht))
  · intro x ht
    have hx := u (Ioo_subset_Icc_self ht)
    have v := tail_pos hx
    exact div_nonneg (sub_nonneg.mpr (log_trapezoid hx)) (by positivity)

#print axioms tail_deriv
#print axioms mean_deriv
#print axioms slope_nn
#print axioms mon_segment
#print axioms log_trapezoid
#print axioms slope_deriv
#print axioms slope_mono
end Frankl192
