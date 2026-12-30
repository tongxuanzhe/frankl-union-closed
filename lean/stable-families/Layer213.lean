import Batch213
noncomputable section
open Finset
namespace Frankl213
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

theorem layer_nonpos {V : Finset I} {f w : I → ℝ}
    (hn : ∀ i ∈ V, 0 ≤ w i)
    (lev : ∀ t : ℝ, 0 ≤ t → (∑ i ∈ V with t < w i, f i) ≤ 0) :
    (∑ i ∈ V, f i * w i) ≤ 0 := by
  induction V using Finset.strongInductionOn generalizing w with
  | _ V ih =>
    by_cases ne : V.Nonempty
    · obtain ⟨j,hj,hmin⟩ := exists_min_image _ w ne
      have h1 : (∑ i ∈ V, f i)*w j ≤ 0 := by
        rcases (hn j hj).eq_or_lt with eq|lt
        · rw [←eq,mul_zero]
        · have eq : V.filter (fun i => 0 < w i) = V :=
            filter_true_of_mem (fun i hi => lt.trans_le (hmin i hi))
          have l := lev 0 le_rfl
          rw [eq] at l
          exact mul_nonpos_of_nonpos_of_nonneg l lt.le
      have l (t : ℝ) (ht : 0 ≤ t) :
          (∑ i ∈ V.erase j with t < w i - w j, f i) ≤ 0 := by
        have eq : (V.erase j).filter (fun i => t < w i - w j) =
            V.filter (fun i => t+w j < w i) := by
          ext i
          simp only [mem_filter,mem_erase,lt_sub_iff_add_lt]
          exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => by subst i; linarith [h.2],
            h.1⟩,h.2⟩⟩
        rw [eq]
        exact lev _ (add_nonneg ht (hn j hj))
      have h2 := ih (V.erase j) (erase_ssubset hj) (w := fun i => w i-w j)
        (fun i hi => sub_nonneg.mpr (hmin i (mem_of_mem_erase hi))) l
      rw [sum_erase_eq_sub hj] at h2
      simp only [sub_self,mul_zero,sub_zero,mul_sub,sum_sub_distrib,←sum_mul] at h2
      linarith
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem layer_zero {V : Finset I} {f w : I → ℝ}
    (eq : (∑ i ∈ V, f i) = 0)
    (lev : ∀ t : ℝ, (∑ i ∈ V with t < w i, f i) ≤ 0) :
    (∑ i ∈ V, f i * w i) ≤ 0 := by
  by_cases ne : V.Nonempty
  · obtain ⟨j,_,hmin⟩ := exists_min_image _ w ne
    have h := layer_nonpos (f := f) (V := V) (w := fun i => w i-w j)
      (fun i hi => sub_nonneg.mpr (hmin i hi)) (fun t _ => by
        simp only [lt_sub_iff_add_lt]; exact lev _)
    simpa only [mul_sub,sum_sub_distrib,←sum_mul,eq,zero_mul,sub_zero] using h
  · simp [not_nonempty_iff_eq_empty.mp ne]

#print axioms layer_nonpos
#print axioms layer_zero
end Frankl213
