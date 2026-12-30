import Blocks208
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

def energy (r : Finset R) (b h : R → ℝ) := ∑ k ∈ r, b k * (h k)^2
def innerSum (r : Finset R) (b h g : R → ℝ) := ∑ k ∈ r, b k * h k * g k
def sqDiff (r : Finset R) (b h g : R → ℝ) := ∑ k ∈ r, b k * (h k - g k)^2
def center (s : Finset J) (y : J → ℝ) (e : J → R → ℝ) (k : R) :=
  ∑ j ∈ s, y j * e j k

lemma diff_identity (r : Finset R) (b h g : R → ℝ) :
    sqDiff r b h g = energy r b h + energy r b g - 2 * innerSum r b h g := by
  unfold energy sqDiff innerSum
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

lemma average_pair (s : Finset J) (y : J → ℝ) (v : Finset I) (w : I → ℝ) (q : J → I → ℝ) :
    (∑ j ∈ s, y j * (∑ d ∈ v, w d * q j d)) =
    ∑ d ∈ v, w d * (∑ j ∈ s, y j * q j d) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))

lemma average_cost (s : Finset J) (y : J → ℝ) (r : Finset R) (b h : R → ℝ)
    (e : J → R → ℝ) :
    (∑ j ∈ s, y j * innerSum r b h (e j)) = innerSum r b h (center s y e) := by
  unfold center innerSum
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))

lemma profile_average (hy : ∀ j ∈ s, 0 ≤ y j) (hs : ∑ j ∈ s, y j * a j = 1)
    (hf : ∀ j ∈ s, (∑ d ∈ v, w d * q j d) ≤
         innerSum r b h (e j) - a j * energy r b h / 2) :
    (∑ d ∈ v, w d * (∑ j ∈ s, y j * q j d)) ≤
         innerSum r b h (center s y e) - energy r b h / 2 := by
  have hi := sum_le_sum (s:=s) (fun j hj => mul_le_mul_of_nonneg_left (hf j hj) (hy j hj))
  rw [average_pair] at hi
  have he : (∑ j ∈ s, y j * (innerSum r b h (e j) - a j * energy r b h / 2))
      = (∑ j ∈ s, y j * innerSum r b h (e j)) - (∑ j ∈ s, y j * a j) * (energy r b h / 2) := by
    rw [sum_mul,← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [he,average_cost,hs,one_mul] at hi
  exact hi

#print axioms diff_identity
#print axioms average_pair
#print axioms average_cost
#print axioms profile_average
end Frankl208
