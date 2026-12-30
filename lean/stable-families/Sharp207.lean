import Gap207
import Base207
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

def rowInfo (s : Finset I) (A : Finset (Finset I)) (a : I → ℝ) (f : Finset I → ℝ) :=
  rowSum s A a (fun x => f x * log (f x)) +
    log (rowZ s A a) * rowSum s A a f - rowSum s A a f * log (rowSum s A a f)

lemma log_div_weight {b v : ℝ} (hv : 0 < v) :
    v * (b / v * log (b / v)) = b * log b - b * log v := by
  by_cases h : b = 0
  · simp [h]
  rw [log_div h hv.ne',← mul_assoc,mul_div_cancel₀ _ hv.ne']
  ring

lemma lift_log (h : table s A) (a : I → ℝ) (f : Finset I → ℝ) :
    cubeSum s a (fun x => carried A a f x * log (carried A a f x)) =
    rowSum s A a (fun x => f x * log (f x)) -
      ∑ x ∈ A, tilt s a x * f x * log (volume A a x) := by
  unfold carried
  rw [cube_closed_sum h a (fun x => f x / volume A a x * log (f x / volume A a x))]
  unfold rowSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  dsimp only
  rw [log_div_weight (volume_pos h.meet hx a)]
  ring

lemma info_dominates (h : table s A) (a : I → ℝ) (hf : reward A f) :
    rowInfo s A a f ≤ cubeInfo s a (carried A a f) := by
  unfold rowInfo cubeInfo
  rw [carried_sum h,lift_log h]
  linarith only [log_volume h a hf]

theorem corrected_score (h : table s A) (hf : reward A f) (ha : ∀ i, 0 < a i)
    {k : ℝ} (hk0 : 0 ≤ k) (hk : ∀ i ∈ s, k ≤ ratio (prob (a i))) :
    rowSum s A a f * log (rowZ s A a) + k * rowInfo s A a f ≤
      ∑ x ∈ A, tilt s a x * f x * score s a x := by
  have hl := le_trans (mul_le_mul_of_nonneg_left (info_dominates h a hf) hk0)
    (cube_correction ha (carried_reverse h hf a) (carried_nonneg hf a) hk0 hk)
  rw [carried_sum h] at hl
  linarith only [hl,move_score h hf ha,log_volume h a hf]

#print axioms log_div_weight
#print axioms lift_log
#print axioms info_dominates
#print axioms corrected_score
end Frankl207
