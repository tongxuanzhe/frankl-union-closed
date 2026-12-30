import Triangle208
import Forced208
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

theorem narrow_range {A : J → J → ℝ} {p δ : ℝ}
    (hy : ∀ j ∈ s, 0 ≤ y j) (hs : ∑ j ∈ s, y j * a j = 1)
    (hp : ∀ k ∈ s, ∑ j ∈ s, y j * A j k = p)
    (he : ∀ j ∈ s, ∀ k ∈ s, innerSum r b (e j) (e k) = A j k * a k + A k j * a j)
    (hw : ∀ d ∈ v, 0 ≤ w d) (hw1 : ∑ d ∈ v, w d = 1)
    (hf : ∀ j ∈ s, (∑ d ∈ v, w d * q j d) ≤
         innerSum r b h (e j) - a j * energy r b h / 2)
    (hd : ∀ d ∈ v, p - δ ≤ ∑ j ∈ s, y j * q j d) :
    sqDiff r b h (center s y e) ≤ 2 * δ := by
  have hl := half_matrix (a:=a) (y:=y) (s:=s)
      (H:=fun j k => innerSum r b (e j) (e k)) hs hp he
  rw [gram_energy] at hl
  refine profile_forced hy hs hw hw1 hf ?_
  intro d hD
  rw [hl]
  linarith [hd d hD]

#print axioms narrow_range
end Frankl208
