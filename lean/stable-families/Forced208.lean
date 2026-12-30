import Metric208
noncomputable section
open Finset
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {J R : Type*} {v : Finset I} {s : Finset J} {r : Finset R}
variable {q : J → I → ℝ} {w : I → ℝ} {a y : J → ℝ} {h g b : R → ℝ} {e : J → R → ℝ}

theorem profile_forced {δ : ℝ}
    (hy : ∀ j ∈ s, 0 ≤ y j) (hs : ∑ j ∈ s, y j * a j = 1)
    (hw : ∀ d ∈ v, 0 ≤ w d) (hw1 : ∑ d ∈ v, w d = 1)
    (hf : ∀ j ∈ s, (∑ d ∈ v, w d * q j d) ≤
         innerSum r b h (e j) - a j * energy r b h / 2)
    (hd : ∀ d ∈ v, energy r b (center s y e) / 2 - δ ≤ ∑ j ∈ s, y j * q j d) :
    sqDiff r b h (center s y e) ≤ 2 * δ := by
  have lo := sum_le_sum (s:=v) (fun d hm => mul_le_mul_of_nonneg_left (hd d hm) (hw d hm))
  rw [← sum_mul,hw1,one_mul] at lo
  have hi := profile_average hy hs hf
  rw [diff_identity]
  linarith

lemma identity_of_zero (hb : ∀ i ∈ r, 0 < b i)
    (he : sqDiff r b h g ≤ 0) {i : R} (hi : i ∈ r) : h i = g i := by
  have hc : 0 ≤ b i * (h i - g i)^2 := mul_nonneg (hb i hi).le (sq_nonneg _)
  have hk := single_le_sum (s:=r) (f:=fun j => b j * (h j - g j)^2)
    (fun j hj => mul_nonneg (hb j hj).le (sq_nonneg _)) hi
  have hz := le_antisymm (hk.trans he) hc
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hb i hi).ne'))

#print axioms profile_forced
#print axioms identity_of_zero
end Frankl208
