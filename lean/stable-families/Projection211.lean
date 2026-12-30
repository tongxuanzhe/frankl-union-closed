import Swap211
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

def cellCost (s : Finset I) (a b c : I → ℝ) (r : ℝ) :=
  ∑ i ∈ s, saving (a i) (b i) (c i) r

lemma cells_nonneg (s : Finset I) (a b c : I → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h1 : r ≤ 1) (ha : ∀ i ∈ s, b i ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    0 ≤ cellCost s a b c r := by
  refine sum_nonneg fun i hi => ?_
  exact saving_floor (hb i hi) (hc i hi) hr h1
    ((mul_le_of_le_one_left (hb i hi) (sub_le_self _ hr)).trans (ha i hi))

lemma cells_exact (s : Finset I) (a b c : I → ℝ) (r : ℝ) :
    (∑ i ∈ s, chip (a i+(1-r)*c i) (b i+r*c i)) + cellCost s a b c r =
    (∑ i ∈ s, chip (a i) (b i+c i)) + (∑ i ∈ s, c i) * chip (1-r) r := by
  unfold cellCost
  rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => exact_chip (a i) (b i) (c i) r

theorem steps_exact (n : ℕ) (a b c : ℕ → I → ℝ) (s : ℕ → Finset I)
    (H C r : ℕ → ℝ)
    (ho : ∀ j ∈ range n, H j = C j + ∑ i ∈ s j, chip (a j i) (b j i+c j i))
    (hn : ∀ j ∈ range n, H (j+1) = C j +
      ∑ i ∈ s j, chip (a j i+(1-r j)*c j i) (b j i+r j*c j i)) :
    H n + (∑ j ∈ range n, cellCost (s j) (a j) (b j) (c j) (r j)) =
      H 0 + ∑ j ∈ range n, (∑ i ∈ s j, c j i) * chip (1-r j) (r j) := by
  have h : ∑ j ∈ range n, (H (j+1) - H j) = ∑ j ∈ range n,
      ((∑ i ∈ s j, c j i) * chip (1-r j) (r j) - cellCost (s j) (a j) (b j) (c j) (r j)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hn j hj,ho j hj]
    linarith only [cells_exact (s j) (a j) (b j) (c j) (r j)]
  rw [sum_range_sub,sum_sub_distrib] at h
  linarith only [h]

theorem steps_clip (n : ℕ) (a b c : ℕ → I → ℝ) (s : ℕ → Finset I)
    (H : ℕ → ℝ) (t : ℝ)
    (ha : ∀ j ∈ range n, ∀ i ∈ s j, b j i ≤ a j i)
    (hc : ∀ j ∈ range n, ∀ i ∈ s j, 0 ≤ c j i)
    (ho : ∀ j ∈ range n, H j = clipped (a j) t (s j) +
      clipped (fun i => b j i+c j i) t (s j))
    (hn : ∀ j ∈ range n, H (j+1) = clipped (fun i => a j i+c j i) t (s j) +
      clipped (b j) t (s j)) :
    H 0 ≤ H n := by
  have h : 0 ≤ ∑ j ∈ range n, (H (j+1)-H j) := by
    refine sum_nonneg fun j hj => sub_nonneg.mpr ?_
    rw [ho j hj,hn j hj]
    exact clip_sum _ _ _ _ (ha j hj) (hc j hj) _
  rwa [sum_range_sub,sub_nonneg] at h

#print axioms cells_nonneg
#print axioms cells_exact
#print axioms steps_exact
#print axioms steps_clip
end Frankl211
