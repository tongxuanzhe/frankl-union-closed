import Binary213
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

theorem small_tail {V : Finset I} {x u : I → ℝ} {s c p q a r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hc : 0 < c)
    (hx : ∀ i ∈ V, 0 ≤ x i) (hu : ∀ i ∈ V, 0 < u i)
    (nx : (∑ i ∈ V, x i) = s) (nu : (∑ i ∈ V, u i) = c)
    (hr : r ≤ 1) (e : r = a+c) :
    p*(hlog s-s*log c) - p*(∑ i ∈ V, hlog (x i)) - q*s*log (1-a) ≤
      -(∑ i ∈ V, x i*(p*log (u i)+q*log (1-r+u i))) := by
  have h := color_divergence hs hc hx hu nx nu
  have hl : (∑ i ∈ V, x i*log (1-r+u i)) ≤ s*log (1-a) := by
    rw [←nx,sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (log_le_log (by linarith [hu i hi]) ?_) (hx _ hi)
    have hi' : u i ≤ ∑ j ∈ V, u j := single_le_sum (fun j hj => (hu _ hj).le) hi
    linarith
  have hm (i) : x i*(p*log (u i)+q*log (1-r+u i)) =
      p*(x i*log (u i))+q*(x i*log (1-r+u i)) := by ring
  simp_rw [hm]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  rw [sum_sub_distrib] at h
  linarith only [mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_left hl hq.le]

theorem few_active {V : Finset I} {x u : I → ℝ} {b : I}
    {p q r : ℝ} (hp : 0 < p) (ord : p ≤ q) (e : p+q=1)
    (hr : r ≤ 1) (hx : ∀ i ∈ V, 0 ≤ x i) (hu : ∀ i ∈ V, 0 < u i)
    (nx : (∑ i ∈ V, x i) = 1) (nu : (∑ i ∈ V, u i) = r)
    (hb : b ∈ V) (hi : 1/2 ≤ x b) (lo : x b < 1) :
    -p*(∑ i ∈ V, hlog (x i)) + 2*(1-x b)*(entropy2 p q-p*log 2) ≤
      -(∑ i ∈ V, x i*(p*log (u i) + q*log (1-r+u i))) := by
  have ex : (∑ i ∈ V.erase b, x i) = 1-x b := by rw [sum_erase_eq_sub hb,nx]
  have eu : (∑ i ∈ V.erase b, u i) = r-u b := by rw [sum_erase_eq_sub hb,nu]
  have el := sub_pos.mpr lo
  have hn : (V.erase b).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at ex
    linarith
  have hl : 0 < r-u b := by
    rw [←eu]
    exact sum_pos (fun i hi => hu i (mem_of_mem_erase hi)) hn
  have tail := small_tail hp (hp.trans_le ord) el hl
    (fun i hi => hx _ (mem_of_mem_erase hi))
    (fun i hi => hu _ (mem_of_mem_erase hi)) ex eu hr (a := u b) (by ring)
  have kl := binary_cost hp.le ord e el.le (by linarith) (hu b hb)
    (by linarith) hl (by linarith [hu b hb])
  rw [show 1-(1-x b)=x b by ring,show 1-(r-u b)=1-r+u b by ring] at kl
  unfold entropy2 at *
  simp only [sum_erase_eq_sub hb] at tail
  linarith only [kl,tail]

#print axioms small_tail
#print axioms few_active
end Frankl213
