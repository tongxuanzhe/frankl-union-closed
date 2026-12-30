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

def prefixMass (s : Finset J) (a y : J → ℝ) := ∑ j ∈ s, y j * a j
def matEnergy (s : Finset J) (y : J → ℝ) (H : J → J → ℝ) :=
  ∑ i ∈ s, y i * (∑ j ∈ s, y j * H i j)

lemma half_matrix {A H : J → J → ℝ} {p : ℝ}
    (hs : prefixMass s a y = 1)
    (hp : ∀ k ∈ s, ∑ j ∈ s, y j * A j k = p)
    (he : ∀ j ∈ s, ∀ k ∈ s, H j k = A j k * a k + A k j * a j) :
    matEnergy s y H = 2*p := by
  have h1 : (∑ i ∈ s, y i * a i * (∑ j ∈ s, y j * A j i)) = p := by
    calc
      _ = (∑ i ∈ s, y i * a i) * p := by
        rw [sum_mul]
        exact sum_congr rfl (fun i h => by rw [hp i h])
      _ = _ := by rw [show (∑ i ∈ s, y i * a i) = 1 from hs,one_mul]
  let R := fun i j => y i * a i * (y j * A j i)
  have h2 : (∑ i ∈ s, ∑ j ∈ s, R i j) = p := by simpa only [R,mul_sum] using h1
  have h3 : (∑ i ∈ s, ∑ j ∈ s, R j i) = p := by rw [sum_comm];exact h2
  unfold matEnergy
  calc
    _ = (∑ i ∈ s, ∑ j ∈ s, R i j) + (∑ i ∈ s, ∑ j ∈ s, R j i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i hi
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun j hj => by rw [he i hi j hj];unfold R;ring)
    _ = _ := by rw [h2,h3];ring

lemma gram_energy (s : Finset J) (y : J → ℝ) (r : Finset R)
    (b : R → ℝ) (e : J → R → ℝ) :
    matEnergy s y (fun i j => innerSum r b (e i) (e j)) =
    energy r b (center s y e) := by
  have h1 (i : J) := average_cost s y r b (e i) e
  unfold matEnergy
  calc
    _ = ∑ i ∈ s, y i * innerSum r b (center s y e) (e i) := by
      refine sum_congr rfl ?_
      intro i _
      rw [h1 i]
      congr 1
      unfold innerSum
      exact sum_congr rfl (fun k _ => by ring)
    _ = _ := by
      rw [average_cost]
      unfold energy innerSum
      exact sum_congr rfl (fun k _ => by ring)

#print axioms half_matrix
#print axioms gram_energy
end Frankl208
