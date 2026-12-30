import Delete207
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

lemma major {W w r : ℝ} (hW : 0 < W) (hw : 0 < w) (hr : 0 < r) :
    w * log W - w * log w ≤ w * (-log r) + W * r - w := by
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hW hr) hw)
  rw [log_div (mul_pos hW hr).ne' hw.ne', log_mul hW.ne' hr.ne'] at h
  have hm := mul_le_mul_of_nonneg_right h hw.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hw.ne'] at hm
  linarith

theorem kraft (r : Finset I → ℝ) (hw : ∀ x ∈ A, 0 < w x) (hr : ∀ x ∈ A, 0 < r x)
    (hs : (∑ x ∈ A, r x) ≤ 1) :
    entropyMass A w ≤ ∑ x ∈ A, w x * (-log (r x)) := by
  rcases A.eq_empty_or_nonempty with h|h
  · simp [h,entropyMass]
  have ht := sum_pos hw h
  have hb := sum_le_sum (s:=A) (fun x hx => major ht (hw x hx) (hr x hx))
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum] at hb
  unfold entropyMass
  linarith only [hb,mul_le_mul_of_nonneg_left hs ht.le]

#print axioms major
#print axioms kraft
end Frankl207
