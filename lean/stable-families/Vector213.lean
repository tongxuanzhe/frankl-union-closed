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

theorem cap_floor {R : Finset I} {r : I → ℝ} {p q a t : ℝ} {j : I}
    (hp : 0 < p) (e : p+q=1) (ord : p ≤ q) (ht : 0 ≤ t)
    (hj : j ∈ R) (caps : ∀ i ∈ R, p*r i ≤ a)
    (cap : p*r j ≤ q*a+p*p*t)
    (mass : a + (∑ i ∈ R, r i) + p*t = R.card + t) :
    p ≤ a := by
  have h := single_le_sum (f := fun i => a-p*r i)
    (fun i hi => sub_nonneg.mpr (caps i hi)) hj
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul, ← mul_sum] at h
  have hc : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨j,hj⟩
  apply le_of_mul_le_mul_left _ hc
  linarith only [h,cap,congrArg (fun x : ℝ => p*x) mass,
    congrArg (fun x : ℝ => a*x) e,congrArg (fun x : ℝ => p*t*x) e,
    mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr ord)) ht]

theorem vector_bound {R : Finset I} {N : Finset J} {r : I → ℝ} {u : J → ℝ}
    {p q a t : ℝ} {j : I} (hp : 0 < p) (e : p+q=1) (ord : p ≤ q)
    (hj : j ∈ R) (hr : ∀ i ∈ R, 0 ≤ r i)
    (hu : ∀ i ∈ N, 0 ≤ u i) (hu' : ∀ i ∈ N, u i ≤ 1)
    (tot : t = ∑ i ∈ N, u i) (caps : ∀ i ∈ R, p*r i ≤ a)
    (cap : p*r j ≤ q*a+p*p*t)
    (mass : a + (∑ i ∈ R, r i) + p*t = R.card + t) :
    0 ≤ account p q a + p * (∑ i ∈ R, loss (r i)) +
      p * loss p * t - p*q*(∑ i ∈ N, hlog (u i)) := by
  have hq := hp.trans_le ord
  have ht : 0 ≤ t := tot.symm ▸ sum_nonneg hu
  have ha := cap_floor hp e ord ht hj caps cap mass
  have hm := mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => loss (r i))
    (fun i hi => loss_nonneg (hr i hi)) hj) hp.le
  rcases le_total t 1 with ht'|ht'
  · have h := total_hlog hu
    rw [←tot] at h
    linarith only [cutoff_small hp hq e ord ha ht ht' (hr j hj) cap,
      hm, mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hq.le)]
  · have hn : (∑ i ∈ N, hlog (u i)) ≤ 0 :=
      sum_nonpos fun i hi => hlog_nonpos (hu i hi) (hu' i hi)
    linarith only [cutoff_large hp hq e ord ha ht',hm,
      mul_nonneg hp.le (loss_nonneg (hr j hj)),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hq.le) hn]

#print axioms cap_floor
#print axioms vector_bound
end Frankl213
