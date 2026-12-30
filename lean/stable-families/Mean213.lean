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

theorem log_scale {x a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    x * log a ≤ x * log b + (x*a-x*b)/b := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hx
  rw [sub_div, mul_div_assoc, mul_div_assoc, div_self hb.ne'] 
  linarith

theorem log_mean {V : Finset I} {x u : I → ℝ} {m r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hm : 0 < m)
    (hx : ∀ i ∈ V, 0 ≤ x i) (hu : ∀ i ∈ V, 0 < u i)
    (nx : (∑ i ∈ V, x i) = 1)
    (lev : ∀ t : ℝ, 0 ≤ t → (∑ i ∈ V with t < u i, (x i-m)) ≤ 0)
    (nu : (∑ i ∈ V, u i) = 1) :
    (∑ i ∈ V, x i * log (1-r+r*u i)) ≤ log (1-r+r*m) := by
  have l := layer_nonpos (w := u) (fun i hi => (hu _ hi).le) lev
  simp only [sub_mul,sum_sub_distrib,←mul_sum,nu,mul_one] at l
  have hy : 0 < 1-r+r*m := by linarith [mul_pos hr hm]
  have p (i) (hi : i ∈ V) : 0 < 1-r+r*u i := by linarith [mul_pos hr (hu i hi)]
  have h := sum_le_sum (s := V) fun i hi => log_scale (p i hi) hy (hx _ hi)
  rw [sum_add_distrib,←sum_mul,show (∑ i ∈ V, (x i * (1-r+r*u i) - x i * (1-r+r*m))/(1-r+r*m)) = (∑ i ∈ V, (x i * (1-r+r*u i) - x i * (1-r+r*m)))/(1-r+r*m) by simp only [div_eq_mul_inv,Finset.sum_mul],sum_sub_distrib,←sum_mul,nx,one_mul,one_mul] at h
  have ea : (∑ i ∈ V, x i * (1-r+r*u i)) ≤ 1-r+r*m := by
    simp only [mul_add,sum_add_distrib,←sum_mul,nx,one_mul]
    simp_rw [mul_left_comm (x _) r]
    rw [←mul_sum]
    linarith [mul_le_mul_of_nonneg_left l hr.le]
  exact h.trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ea) hy.le))

theorem two_log_cost {p q m r : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p+q=1)
    (hm : 0 < m) (hm' : m < 1) (hr : 0 < r) (hr' : r ≤ 1) :
    p*log r + q*log (1-r+r*m) ≤ -entropy2 p q - p*log (1-m) := by
  have a := mul_pos hr (sub_pos.mpr hm')
  have b : 0 < 1-r+r*m := by linarith [mul_pos hr hm]
  have h := log_scale a hp hp.le
  have k := log_scale b hq hq.le
  rw [log_mul hr.ne' (sub_pos.mpr hm').ne',sub_div,mul_div_cancel_left₀ _ hp.ne',
    mul_div_cancel_left₀ _ hp.ne'] at h
  rw [sub_div, mul_div_cancel_left₀ _ hq.ne', mul_div_cancel_left₀ _ hq.ne'] at k
  unfold entropy2 hlog
  linarith

#print axioms log_scale
#print axioms log_mean
#print axioms two_log_cost
end Frankl213
