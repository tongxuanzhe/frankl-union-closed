import Rows211
noncomputable section
open Finset
namespace Frankl211
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

def post (v : Finset I) (w : I → ℝ) (x : I → J) (z : I → K) (a : J) (b : K) : ℝ :=
  wt v w (pair x z) (a,b) / wt v w x a

lemma post_nonneg (hw : ∀ i ∈ v, 0 ≤ w i) (x : I → J) (z : I → K)
    (a : J) (b : K) : 0 ≤ post v w x z a b :=
  div_nonneg (wt_nonneg hw _ _) (wt_nonneg hw _ _)

lemma post_pos (hw : ∀ i ∈ v, 0 < w i) (x : I → J) (z : I → K)
    {i : I} (hi : i ∈ v) : 0 < post v w x z (x i) (z i) :=
  div_pos (wt_pos hw (pair x z) hi) (wt_pos hw x hi)

lemma post_sum (x : I → J) (z : I → K)
    (a : J) : ∑ b ∈ v.image z, post v w x z a b ≤ 1 := by
  unfold post
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, marginal (fun i hi => mem_image_of_mem z hi),← div_eq_mul_inv]
  by_cases hc : wt v w x a = 0
  · simp [hc]
  · rw [div_self hc]

lemma post_ent (hw : ∀ i ∈ v, 0 < w i) (x : I → J) (z : I → K) :
    (∑ i ∈ v, w i * log (post v w x z (x i) (z i))) =
      E v w x - E v w (pair x z) := by
  unfold E post
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have ha := (wt_pos hw (pair x z) hi).ne'
  change wt v w (pair x z) (x i,z i) ≠ 0 at ha
  rw [log_div ha (wt_pos hw x hi).ne']
  unfold pair
  ring

lemma score_bound {p m r : ℝ} (hp : 0 ≤ p) (hm : 0 < m)
    (hr : 0 ≤ r) (hs : 0 < p → 0 < r) :
    p * (log r - log (p / m)) ≤ m * r - p := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul,sub_zero]
    exact mul_nonneg hm.le hr
  have ht := log_le_sub_one_of_pos (div_pos (hs h) (div_pos h hm))
  rw [log_div (hs h).ne' (div_pos h hm).ne'] at ht
  exact (mul_le_mul_of_nonneg_left ht hp).trans_eq (by field_simp)

#print axioms post_nonneg
#print axioms post_pos
#print axioms post_sum
#print axioms post_ent
#print axioms score_bound
end Frankl211
