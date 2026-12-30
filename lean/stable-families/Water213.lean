import Threshold213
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

theorem water_level {x : I → ℝ} {V : Finset I} {p : ℝ} (hp : 0 < p)
    (hx : ∀ i ∈ V, 0 ≤ x i) (high : p < ∑ i ∈ V, x i) :
    ∃ l : ℝ, 0 < l ∧ (∑ i ∈ V, min (x i) (p*l)) = p ∧
        (V.filter fun i => p*l ≤ x i).Nonempty := by
  let t := ∑ i ∈ V, x i
  let f := fun a : ℝ => ∑ i ∈ V, min (x i) a
  have cont : Continuous f := continuous_finsetSum V (fun i _ => continuous_const.min continuous_id)
  have h0 : f 0 = 0 := sum_eq_zero (fun i hi => min_eq_right (hx i hi))
  have ht : f t = t := sum_congr rfl (fun i hi => min_eq_left (single_le_sum hx hi))
  have hit : p ∈ Set.Icc (f 0) (f t) := by
    rw [h0,ht]; exact ⟨hp.le,high.le⟩
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc (show 0 ≤ t from hp.le.trans high.le)
    cont.continuousOn hit
  have pos : 0 < a := lt_of_le_of_ne ha.1 fun hh => by rw [←hh,h0] at ea; exact hp.ne ea
  refine ⟨a/p,div_pos pos hp,?_,?_⟩
  · rw [mul_div_cancel₀ _ hp.ne']; exact ea
  · rw [mul_div_cancel₀ _ hp.ne']
    have hall : (∑ i ∈ V, min (x i) a) < (∑ i ∈ V, x i) :=
      lt_of_eq_of_lt ea high
    obtain ⟨i,hi,h⟩ := exists_lt_of_sum_lt hall
    exact ⟨i,mem_filter.mpr ⟨hi,le_of_not_gt fun h' => by
      rw [min_eq_left h'.le] at h; exact lt_irrefl _ h⟩⟩

theorem pick_witness {x : I → ℝ} {V : Finset I} {rank : I → ℕ} {p q b l : ℝ}
    (hx : ∀ i ∈ V, 0 ≤ x i) (hp : 0 < p)
    (cap : ∀ i ∈ V, p*x i ≤ q*b + p*(∑ j ∈ V with rank j < rank i, x j))
    (hne : (V.filter fun i => p*l ≤ x i).Nonempty) :
    ∃ i ∈ V.filter (fun i => p*l ≤ x i),
      p*x i ≤ q*b + p*(∑ j ∈ V with ¬p*l ≤ x j, x j) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ rank hne
  refine ⟨i,hi,(cap i (mem_filter.mp hi).1).trans ?_⟩
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨hj',hji⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj',fun h => not_lt.mpr (hmin j (mem_filter.mpr ⟨hj',h⟩)) hji⟩
  · exact fun j hj _ => hx j (mem_filter.mp hj).1

#print axioms water_level
#print axioms pick_witness
end Frankl213
