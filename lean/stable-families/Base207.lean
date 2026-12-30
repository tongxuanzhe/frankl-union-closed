import Cube207
import Relative207
noncomputable section
open Finset
namespace Frankl207
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
variable {s y : Finset I} {A : Finset (Finset I)} {p : I → ℝ} {w : Finset I → ℝ}

variable {x z b d y : Finset I} {a : I → ℝ} {i : I} {f g : Finset I → ℝ}

lemma log_volume (h : table s A) (a : I → ℝ) (hf : reward A f) :
    (∑ x ∈ A, tilt s a x * f x * log (volume A a x)) ≤
    rowSum s A a f * (log (fullSum s a) - log (rowZ s A a)) := by
  apply vol_log_sum (rowZ_pos h.top a) (full_pos s a)
    (fun x hx => volume_pos h.meet hx a) (fun x _ => mul_nonneg (tilt_pos s a x).le (hf.nonneg x))
  have he := relative_volume h a hf
  unfold rowSum at he
  apply le_trans (le_of_eq ?_) he
  refine congrArg (fun r => r * rowZ s A a) (sum_congr rfl ?_)
  intro x hx
  ring

lemma lift_lower (h : table s A) (hf : reward A f) (ha : ∀ i, 0 < a i) :
    rowSum s A a f * log (fullSum s a) ≤
      cubeSum s a (fun y => carried A a f y * score s a y) := by
  have hr : reverseOrder s (score s a) := fun _ _ hx _ => score_decreasing ha _ hx
  have hh := cube_harris a (carried_reverse h hf a) hr
    (carried_nonneg hf a) (score_nonneg ha s)
  rw [carried_sum h,full_score ha,← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (full_pos s a)

theorem relative_score (h : table s A) (hf : reward A f) (ha : ∀ i, 0 < a i) :
    rowSum s A a f * log (rowZ s A a) ≤
      ∑ x ∈ A, tilt s a x * f x * score s a x := by
  have ht := le_trans (lift_lower h hf ha) (move_score h hf ha)
  linarith only [ht,log_volume h a hf]

theorem all_partition (h : table s A) (ha : ∀ i, 0 < a i) :
    (∑ x ∈ A, tilt s a x) * log (∑ x ∈ A, tilt s a x) ≤
      ∑ i ∈ s, charge (a i) * miss A (tilt s a) i := by
  rw [← sum_score]
  simpa only [rowSum,rowZ,mul_one] using relative_score h (one_reward A) ha

#print axioms log_volume
#print axioms lift_lower
#print axioms relative_score
#print axioms all_partition
end Frankl207
