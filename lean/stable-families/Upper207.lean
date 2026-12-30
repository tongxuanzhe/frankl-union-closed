import Box207
import Kraft207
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

variable {u : I → ℕ} {i : I} {B : Finset I → Finset I}

lemma factor_pos {x b : Finset I} (h : b ⊆ x) (hp : good (p i)) :
    0 < hitBit p x i + missBit p b i := by
  by_cases h1 : i ∈ b
  · simpa [hitBit,missBit,h1,h h1] using sub_pos.mpr hp.2
  by_cases h2 : i ∈ x
  · simp [hitBit,missBit,h1,h2]
  · simpa [hitBit,missBit,h1,h2] using hp.1

lemma factor_cost {x b : Finset I} (h : b ⊆ x) (p : I → ℝ) (i : I) :
    -log (hitBit p x i + missBit p b i) =
    (if i ∉ x then bcost (p i) else 0) + (if i ∈ b then tcost (p i) else 0) := by
  by_cases h1 : i ∈ b
  · simp [hitBit,missBit,h1,h h1,tcost]
  by_cases h2 : i ∈ x <;> simp [hitBit,missBit,h1,h2,bcost]

lemma box_cost {x b : Finset I} (h : b ⊆ x) (hp : ∀ i ∈ s, good (p i)) :
    -log (box s p x b) = ∑ i ∈ s, ((if i ∉ x then bcost (p i) else 0) +
                                      (if i ∈ b then tcost (p i) else 0)) := by
  unfold box
  rw [log_prod (fun i hi => (factor_pos h (hp i hi)).ne'), ← sum_neg_distrib]
  exact sum_congr rfl (fun i _ => factor_cost h p i)

theorem upper (hb : choices s u A B) (hp : ∀ i ∈ s, good (p i))
    (hw : ∀ x ∈ A, 0 < w x) :
    entropyMass A w ≤
      ∑ i ∈ s, (bcost (p i) * miss A w i + tcost (p i) * hit A w B i) := by
  have h1 := kraft (fun x => box s p x (B x)) hw
    (fun x hx => prod_pos (fun i hi => factor_pos (opt_sub (hb x hx)) (hp i hi)))
    (total_boxes hp hb)
  refine h1.trans_eq ?_
  rw [show (∑ x ∈ A, w x * -log (box s p x (B x))) =
      ∑ x ∈ A, ∑ i ∈ s, w x * ((if i ∉ x then bcost (p i) else 0) +
          (if i ∈ B x then tcost (p i) else 0)) by
        refine sum_congr rfl ?_
        intro x hx
        rw [box_cost (opt_sub (hb x hx)) hp, mul_sum], sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  unfold miss hit
  rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  split_ifs <;> ring

#print axioms factor_pos
#print axioms factor_cost
#print axioms box_cost
#print axioms upper
end Frankl207
