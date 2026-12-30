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

theorem singleton_cost {b : ℝ} (hb : 0 ≤ b) (hi : b ≤ 1/2) :
    -log (1-b) ≤ 2*b*log 2 := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num)
    (show (1/2:ℝ) ∈ Set.Ioi (0:ℝ) by norm_num)
    (show 0 ≤ 1-2*b by linarith) (show 0 ≤ 2*b by linarith) (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add] at h
  rw [show (1-2*b)*1+2*b*(1/2)=1-b by ring,one_div,log_inv] at h
  linarith

theorem saved_pair {b a d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ord : a ≤ b)
    (hd : 0 < d) :
    d ≤ (hlog b - ((1+log d)*b-d)) + (hlog a - ((1+log d)*a-d)) +
      2*b*log 2 := by
  have h := hlog_tangent hb (half_pos hd)
  have k := hlog_tangent ha (half_pos hd)
  rw [log_div hd.ne' (by norm_num)] at h k
  have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  linarith [mul_le_mul_of_nonneg_right ord hlog2]

theorem pair_cost {A : Finset I} {x : I → ℝ} {b j : I} {m d : ℝ}
    (hb : b ∈ A) (hj : j ∈ A) (diff : b ≠ j) (hx : ∀ i ∈ A, 0 ≤ x i)
    (ord : x j ≤ x b) (hm : 0 < m) (hi : m < 1) (hd : d = m/(1-m))
    (mass : (∑ i ∈ A, x i) = A.card*m) (atmost : (A.card:ℝ)*m ≤ 1) :
    -log (1-m) ≤ (∑ i ∈ A, hlog (x i)) - (A.card:ℝ)*hlog m +
      2*x b*log 2 := by
  have hy := sub_pos.mpr hi
  have pos : 0 < d := hd.symm ▸ div_pos hm hy
  let f := fun i => hlog (x i) - ((1+log d)*x i-d)
  have sub : ({b,j} : Finset I) ⊆ A := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hb
    · exact hj
  have h := sum_le_sum_of_subset_of_nonneg (f := f) sub
    (fun i hi _ => sub_nonneg.mpr (hlog_tangent (hx _ hi) pos))
  rw [sum_pair diff] at h
  have cost : d ≤ (∑ i ∈ A, f i) + 2*x b*log 2 :=
    (saved_pair (hx _ hj) (hx _ hb) ord pos).trans (add_le_add_left h _)
  unfold f at cost
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mass,
    hd, log_div hm.ne' hy.ne'] at cost
  have h' := log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [log_inv,show (1-m)⁻¹ - 1 = m/(1-m) by field_simp; ring] at h'
  have h'' := mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr atmost)
  have e : m/(1-m)*(1-m)=m := div_mul_cancel₀ _ hy.ne'
  unfold hlog at cost ⊢
  linarith only [h'',cost,congrArg (fun z => (A.card:ℝ)*z) e]

#print axioms singleton_cost
#print axioms saved_pair
#print axioms pair_cost
end Frankl213
