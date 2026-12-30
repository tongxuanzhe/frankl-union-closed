import Product211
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

lemma split_surplus (a b u r : ℝ) :
    a*(1-b)-r*(1-r) =
      (1-b)*(a-b)-(b-r)*(b-u)-(b-r)*(u+r-1) := by ring

lemma split_full (a b u r : ℝ) :
    a*(1-b)-r*(1-r) =
      r*(a-b)-(a-r)*(b-u)-(a-r)*(u+r-1) := by ring

theorem variance_debt (s : Finset I) (a b u r : I → ℝ) {D : ℝ}
    (h : (∑ i ∈ s, (a i*b i + r i*(1-r i))) + D ≤ ∑ i ∈ s, a i) :
    (∑ i ∈ s, (a i-r i)*(u i+r i-1)) +
     (∑ i ∈ s, (a i-r i)*(b i-u i)) + D ≤ ∑ i ∈ s, r i*(a i-b i) := by
  have he : (∑ i ∈ s, (a i*b i + r i*(1-r i))) =
      ∑ i ∈ s, (a i-r i*(a i-b i)+(a i-r i)*(b i-u i)+(a i-r i)*(u i+r i-1)) :=
    sum_congr rfl fun _ _ => by ring
  simp_rw [sum_add_distrib, sum_sub_distrib] at he
  rw [sum_add_distrib] at h
  linarith only [he,h]

theorem variance_half (s : Finset I) (a b u r : I → ℝ) {D : ℝ}
    (h : (∑ i ∈ s, (a i*b i + r i*(1-r i))) + D ≤ ∑ i ∈ s, a i)
    (hr : ∀ i ∈ s, r i ≤ u i)
    (hu : ∀ i ∈ s, u i ≤ b i) (ha : ∀ i ∈ s, b i ≤ a i)
    (hW : 0 < ∑ i ∈ s, (a i-r i))
    (hc : ∀ i ∈ s, 1 < u i+r i) :
    2*D + 2*(∑ i ∈ s, (b i-r i)*(b i-u i)) < ∑ i ∈ s, (a i-b i) := by
  have he : (∑ i ∈ s, (a i*b i + r i*(1-r i))) =
      ∑ i ∈ s, (a i-(a i-b i)/2+(b i-r i)*(b i-u i)+
        ((b i-1/2)*(a i-b i)+(b i-r i)*(u i+r i-1))) :=
    sum_congr rfl fun _ _ => by ring
  have ht : ∃ j ∈ s, r j < a j := by
    by_contra! hf
    exact not_le.mpr hW (sum_nonpos fun i hi => sub_nonpos.mpr (hf i hi))
  obtain ⟨j,hj,hp⟩ := ht
  have hn : 0 < ∑ i ∈ s, ((b i-1/2)*(a i-b i)+(b i-r i)*(u i+r i-1)) := by
    apply sum_pos'
    · intro i hi
      exact add_nonneg (mul_nonneg (by linarith [hr i hi,hu i hi,hc i hi]) (sub_nonneg.mpr (ha i hi)))
        (mul_nonneg (sub_nonneg.mpr ((hr i hi).trans (hu i hi))) (by linarith [hc i hi]))
    · refine ⟨j,hj,?_⟩
      have hj1 : 0 < b j-1/2 := by linarith [hr j hj,hu j hj,hc j hj]
      have hj2 : 0 < u j+r j-1 := by linarith [hc j hj]
      rcases (ha j hj).eq_or_lt with h'|h'
      · rw [h',sub_self,mul_zero,zero_add]
        exact mul_pos (sub_pos.mpr (by linarith)) hj2
      exact add_pos_of_pos_of_nonneg (mul_pos hj1 (sub_pos.mpr h'))
        (mul_nonneg (sub_nonneg.mpr ((hr j hj).trans (hu j hj))) hj2.le)
  rw [he,sum_add_distrib,sum_add_distrib,sum_sub_distrib] at h
  simp_rw [div_eq_mul_inv,←sum_mul] at h
  linarith only [hn,h]

#print axioms split_surplus
#print axioms split_full
#print axioms variance_debt
#print axioms variance_half
end Frankl211
