import Lift207
import Drop207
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

lemma vol_log_point {b t z W : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hz : 0 < z)
    (hw : 0 < W) :
    t * (log b - (log W - log z)) ≤ t * (b * z / W - 1) := by
  apply mul_le_mul_of_nonneg_left _ ht
  have he := log_le_sub_one_of_pos (div_pos (mul_pos hb hz) hw)
  rw [log_div (mul_pos hb hz).ne' hw.ne', log_mul hb.ne' hz.ne'] at he
  linarith only [he]

lemma vol_log_sum {z W : ℝ} (hz : 0 < z) (hW : 0 < W)
    (hb : ∀ x ∈ A, 0 < g x) (hw : ∀ x ∈ A, 0 ≤ w x)
    (h : (∑ x ∈ A, w x * g x) * z ≤ (∑ x ∈ A, w x) * W) :
    (∑ x ∈ A, w x * log (g x)) ≤ (∑ x ∈ A, w x) * (log W - log z) := by
  have ht : (∑ x ∈ A, (w x * log (g x) - w x * (log W - log z))) ≤
      ∑ x ∈ A, (w x * g x * z / W - w x) := by
    refine sum_le_sum ?_
    intro x hx
    have hh := vol_log_point (hb x hx) (hw x hx) hz hW
    convert hh using 1 <;> ring
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul] at ht
  simp only [div_eq_mul_inv, ← sum_mul] at ht
  rw [← div_eq_mul_inv] at ht
  have hh := (div_le_iff₀ hW).mpr h
  linarith only [ht,hh]

lemma move_drop (h : table s A) (hf : reward A f) (ha : ∀ i, 0 < a i)
    (hx : x ∈ A) :
    (∑ d ∈ drops A x, monom a d *
      (carried A a f (x \ d) * score s a (x \ d))) ≤
      f x * (score s a x + log (volume A a x)) := by
  have ht := drop_score h.meet hx (h.inside x hx) ha
  calc
    _ = f x / volume A a x * ∑ d ∈ drops A x, monom a d * score s a (x \ d) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro d hd
      rw [carried,(drops_iff.mp hd).2]
      ring
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left ht
        (div_nonneg (hf.nonneg x) (volume_nonneg A a x))
      rw [← mul_assoc, div_mul_cancel₀ _ (volume_pos h.meet hx a).ne'] at he
      exact he

theorem move_score (h : table s A) (hf : reward A f) (ha : ∀ i, 0 < a i) :
    cubeSum s a (fun y => carried A a f y * score s a y) ≤
      (∑ x ∈ A, tilt s a x * f x * score s a x) +
      ∑ x ∈ A, tilt s a x * f x * log (volume A a x) := by
  rw [sum_by_seed h,← sum_add_distrib]
  refine sum_le_sum ?_
  intro x hx
  have hh := mul_le_mul_of_nonneg_left (move_drop h hf ha hx) (tilt_pos s a x).le
  refine hh.trans_eq ?_
  ring

#print axioms vol_log_point
#print axioms vol_log_sum
#print axioms move_drop
#print axioms move_score
end Frankl207
