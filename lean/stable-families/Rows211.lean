import Binary211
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

def wt (v : Finset I) (w : I → ℝ) (x : I → J) (a : J) : ℝ :=
  ∑ i ∈ v with x i = a, w i

def E (v : Finset I) (w : I → ℝ) (x : I → J) : ℝ :=
  ∑ i ∈ v, w i * (-log (wt v w x (x i)))

def pair (x : I → J) (z : I → K) : I → J × K := fun i => (x i, z i)

lemma wt_nonneg (hw : ∀ i ∈ v, 0 ≤ w i) (x : I → J) (a : J) :
    0 ≤ wt v w x a :=
  sum_nonneg fun i hi => hw i (mem_filter.mp hi).1

lemma wt_pos (hw : ∀ i ∈ v, 0 < w i) (x : I → J) {i : I} (hi : i ∈ v) :
    0 < wt v w x (x i) := by
  refine (hw i hi).trans_le (single_le_sum (f := w)
    (fun j hj => (hw j (mem_filter.mp hj).1).le) ?_)
  exact mem_filter.mpr ⟨hi,rfl⟩

lemma same_entropy (h : ∀ i ∈ v, ∀ j ∈ v, (x i = x j ↔ z i = z j)) :
    E v w x = E v w z := by
  unfold E wt
  refine sum_congr rfl fun i hi => ?_
  have a : v.filter (fun j => x j = x i) = v.filter (fun j => z j = z i) := by
    ext j
    simp only [mem_filter]
    exact and_congr_right fun hj => h j hj i hi
  rw [a]

lemma exchange_pair : E v w (pair x z) = E v w (pair z x) := by
  apply same_entropy
  simp [pair, and_comm]

lemma grouped {u : Finset J} (hu : ∀ i ∈ v, x i ∈ u) (w : I → ℝ) (f : J → ℝ) :
    ∑ i ∈ v, w i * f (x i) = ∑ a ∈ u, wt v w x a * f a := by
  calc
    _ = ∑ i ∈ v, ∑ a ∈ u, if x i = a then w i * f a else 0 := by
      refine sum_congr rfl fun i hi => ?_
      simp [hu i hi]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter, wt, sum_mul]

lemma marginal {u : Finset K} (hu : ∀ i ∈ v, z i ∈ u)
    (x : I → J) (w : I → ℝ) (a : J) :
    ∑ b ∈ u, wt v w (pair x z) (a,b) = wt v w x a := by
  unfold wt
  simp only [pair, Prod.mk.injEq, ← filter_filter]
  have he := grouped (v := v.filter fun i => x i = a) (x := z) (u := u)
    (fun i hi => hu i (mem_filter.mp hi).1) w (fun _ => 1)
  simpa [wt] using he.symm

#print axioms wt_nonneg
#print axioms wt_pos
#print axioms same_entropy
#print axioms exchange_pair
#print axioms grouped
#print axioms marginal
end Frankl211
