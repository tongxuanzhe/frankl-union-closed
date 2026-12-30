import Layer213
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

theorem ratio_one {x y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    hlog x - x*log y ≥ hlog x - x*log m +
      (x-m)*(log m-log y) + m - y := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hm)) hm.le
  rw [log_div hy.ne' hm.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hm.ne'] at h
  linarith

theorem ratio_inner {A : Finset I} {x u : I → ℝ} {m : ℝ}
    (hm : 0 < m) (hu : ∀ i ∈ A, 0 < u i)
    (mass : (∑ i ∈ A, x i) = A.card*m)
    (level : ∀ t : ℝ, (∑ i ∈ A with t < log (u i), (x i-m)) ≤ 0) :
    (∑ i ∈ A, hlog (x i)) - A.card*hlog m + (∑ i ∈ A, (x i - u i)) ≤
      ∑ i ∈ A, (hlog (x i) - x i*log (u i)) := by
  have eq : (∑ i ∈ A, (x i-m)) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mass,sub_self]
  have l := layer_zero (w := fun i => log (u i)) eq level
  have h := sum_le_sum (s := A) fun i hi => ratio_one (x := x i) (hu _ hi) hm
  simp only [mul_sub, sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  rw [←sum_mul,←sum_mul,mass,eq] at h
  rw [sum_sub_distrib,sum_sub_distrib,mass]
  unfold hlog at *
  linarith

theorem ratio_total {A V : Finset I} {x u : I → ℝ} {m : ℝ}
    (sub : A ⊆ V) (hm : 0 < m) (hu : ∀ i ∈ V, 0 < u i)
    (hx : ∀ i ∈ V, 0 ≤ x i)
    (nx : (∑ i ∈ V, x i) = 1) (nu : (∑ i ∈ V, u i) = 1)
    (mass : (∑ i ∈ A, x i) = A.card*m)
    (level : ∀ t : ℝ, (∑ i ∈ A with t < log (u i), (x i-m)) ≤ 0) :
    (∑ i ∈ A, hlog (x i)) - A.card*hlog m ≤
      ∑ i ∈ V, (hlog (x i) - x i*log (u i)) := by
  have h := ratio_inner hm (fun i hi => hu i (sub hi)) mass level
  have l : (∑ i ∈ V \ A, (x i-u i)) ≤
      ∑ i ∈ V \ A, (hlog (x i) - x i*log (u i)) := by
    refine sum_le_sum fun i hi => ?_
    have hv := (mem_sdiff.mp hi).1
    linarith only [hlog_tangent (hx _ hv) (hu _ hv)]
  have e := sum_sdiff (f := fun i => x i-u i) sub
  have eq : (∑ i ∈ V, (x i-u i)) = 0 := by rw [sum_sub_distrib,nx,nu,sub_self]
  rw [eq] at e
  rw [←sum_sdiff sub]
  linarith only [l,h,e]

#print axioms ratio_one
#print axioms ratio_inner
#print axioms ratio_total
end Frankl213
