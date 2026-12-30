import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

noncomputable section
namespace Frankl215
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open Real
open Set

def el (x : ℝ) := -log (1 - x)
def gh (x : ℝ) := binEntropy x / x

lemma el_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < el x :=
  neg_pos.mpr (log_neg (by linarith [hx.2]) (by linarith [hx.1]))

lemma d_el {x : ℝ} (hx : x < 1) : HasDerivAt el (1 / (1 - x)) x := by
  unfold el
  convert (((hasDerivAt_id' x).const_sub (1 : ℝ)).log (by linarith)).neg using 1
  ring

lemma small_mul {a x : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    a * x ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos ha.1 hx.1, lt_of_le_of_lt (mul_le_of_le_one_left hx.1.le ha.2) hx.2⟩

lemma entropy_write (x : ℝ) :
    binEntropy x = -x * log x + (1 - x) * el x := by
  simp only [binEntropy, Real.log_inv, el]; ring

lemma d_gh {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt gh (-el x / x ^ 2) x := by
  unfold gh
  convert (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).div (hasDerivAt_id' x) hx.1.ne' using 1
  rw [entropy_write, el]
  ring

lemma scaled_log {x a : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioc (0 : ℝ) 1) :
    a * ((1-x) * el x) ≤ (1-a*x) * el (a*x) := by
  have ht := concaveOn_negMulLog.2
    (show 1 - x ∈ Ici (0:ℝ) from sub_nonneg.mpr hx.2.le)
    (show 1 ∈ Ici (0:ℝ) from (zero_le_one : (0:ℝ) ≤ 1)) ha.1.le (sub_nonneg.mpr ha.2)
    (show a + (1-a) = 1 from by ring)
  simp only [smul_eq_mul, show a*(1-x)+(1-a)*1=1-a*x from by ring,
    negMulLog, log_one] at ht
  unfold el
  linarith

lemma gh_cont {x : ℝ} (hx : 0 < x) : ContinuousAt gh x :=
  (binEntropy_continuous.continuousAt).div continuousAt_id hx.ne'

lemma deriv_inc {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hc : ContinuousOn f (Icc x y))
    (hd : ∀ z ∈ Ioo x y, ∃ d, HasDerivAt f d z ∧ 0 ≤ d) :
    f x ≤ f y := by
  rw [← interior_Icc] at hd
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y) hc
    (fun z hz => (hd z hz).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun z hz => by
      obtain ⟨d, h, hd'⟩ := hd z hz
      rwa [h.deriv])
  exact hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

lemma deriv_dec {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hc : ContinuousOn f (Icc x y))
    (hd : ∀ z ∈ Ioo x y, ∃ d, HasDerivAt f d z ∧ d ≤ 0) :
    f y ≤ f x := by
  apply neg_le_neg_iff.mp
  refine deriv_inc (f := fun z => -f z) hxy hc.neg ?_
  intro z hz
  obtain ⟨d, h, hd'⟩ := hd z hz
  exact ⟨_, h.neg, neg_nonneg.mpr hd'⟩

lemma ratio_fall {a x y : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (h : x ≤ y) :
    el (a * y) / el y ≤ el (a * x) / el x := by
  have sub : Icc x y ⊆ Ioo (0:ℝ) 1 :=
    fun _ hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have d (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :=
    ((d_el (small_mul ha hz).2).comp z ((hasDerivAt_id' z).const_mul a)).div
      (d_el hz.2) (el_pos hz).ne'
  refine deriv_dec (f := fun z => el (a*z) / el z) h
    (fun z hz => (d z (sub hz)).continuousAt.continuousWithinAt) ?_
  intro z hz'
  have hz := sub (Ioo_subset_Icc_self hz')
  refine ⟨_, d z hz, div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
  have h1 := sub_pos.mpr hz.2
  have h2 := sub_pos.mpr (small_mul ha hz).2
  dsimp only [Function.comp_apply]
  field_simp
  linarith [scaled_log hz ha]

#print axioms el_pos
#print axioms d_el
#print axioms small_mul
#print axioms entropy_write
#print axioms d_gh
#print axioms scaled_log
#print axioms gh_cont
#print axioms deriv_inc
#print axioms deriv_dec
#print axioms ratio_fall
end Frankl215
