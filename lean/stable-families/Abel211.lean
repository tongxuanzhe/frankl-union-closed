import Signal211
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

lemma levels_aux (v : Finset I) (a : I → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (b : I → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hb : ∀ i ∈ v, 0 ≤ b i ∧ b i ≤ m)
    (full : ∑ i ∈ v, a i ≤ k)
    (cut : ∀ t ≥ 0, (∑ i ∈ v with t < b i, a i) ≤ k) :
    (∑ i ∈ v, a i * b i) ≤ k * m := by
  induction v using Finset.strongInductionOn generalizing b m with
  | _ v ih =>
    by_cases hv : v.Nonempty
    · obtain ⟨j,hj,hmin⟩ := v.exists_min_image b hv
      let u := v.filter (fun i => b j < b i)
      have hu : u ⊂ v :=
        ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h hj)).2⟩
      have hn := (hb j hj).1
      have hx : ∀ i ∈ u, 0 ≤ b i - b j ∧ b i - b j ≤ m - b j :=
        fun i hi => ⟨sub_nonneg.mpr (hmin i (mem_filter.mp hi).1),
          sub_le_sub (hb i (mem_filter.mp hi).1).2 le_rfl⟩
      have hc : ∀ t ≥ 0, (∑ i ∈ u with t < b i - b j, a i) ≤ k := by
        intro t ht
        have he : u.filter (fun i => t < b i - b j) =
            v.filter (fun i => t + b j < b i) := by
          ext i
          simp only [u,mem_filter]
          constructor
          · exact fun hi => ⟨hi.1.1,by linarith only [hi.2]⟩
          · exact fun hi => ⟨⟨hi.1,by linarith only [ht,hi.2]⟩,by linarith only [hi.2]⟩
        rw [he]
        exact cut _ (add_nonneg ht hn)
      have hp := ih u hu (fun i => b i - b j) (m-b j)
        (sub_nonneg.mpr (hb j hj).2) hx (cut _ hn) hc
      have he : (∑ i ∈ v, a i * b i) =
          (∑ i ∈ u, a i * (b i - b j)) + (∑ i ∈ v, a i) * b j := by
        rw [show u = v.filter (fun i => b j < b i) from rfl, sum_filter,
          sum_mul,← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        split
        · ring
        · rename_i h'
          rw [le_antisymm (le_of_not_gt h') (hmin i hi),zero_add]
      rw [he]
      linarith only [hp,mul_le_mul_of_nonneg_right full hn]
    · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
      exact mul_nonneg hk hm

theorem levels (v : Finset I) (a b : I → ℝ)
    {k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ i ∈ v, 0 ≤ b i ∧ b i ≤ 1)
    (cut : ∀ t : ℝ, (∑ i ∈ v with t < b i, a i) ≤ k) :
    (∑ i ∈ v, a i * b i) ≤ k := by
  have he : v.filter (fun i => -1 < b i) = v :=
    filter_true_of_mem fun i hi => by linarith only [(hb i hi).1]
  have hf := cut (-1)
  rw [he] at hf
  simpa using levels_aux v a hk b 1 zero_le_one hb hf (fun t _ => cut t)

#print axioms levels_aux
#print axioms levels
end Frankl211
