import Mask213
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

theorem account_tangent {p q a : ℝ} (hp : 0 < p) (_hq : 0 < q)
    (e : p+q=1) (ha : 0 ≤ a) :
    -p * loss q - q * log q * (a-p) ≤ account p q a := by
  have h := mul_le_mul_of_nonneg_left (hlog_tangent ha hp) hp.le
  unfold account entropy2 loss
  unfold hlog at *
  linarith [congrArg (fun z : ℝ => p*z) e]

theorem account_floor {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p+q=1)
    (ha : p ≤ a) : -p * loss q ≤ account p q a := by
  have h := account_tangent hp hq e (hp.le.trans ha)
  have hq' : log q ≤ 0 := log_nonpos hq.le (by linarith)
  linarith [mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hq.le hq') (sub_nonneg.mpr ha)]

theorem compensates {p q a t r : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p+q=1)
    (ha : p ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r)
    (cap : p*r ≤ q*a+p*p*t) :
    -p * loss q + p * loss (q+p*t) ≤ account p q a + p * loss r := by
  have hz : 0 < q+p*t := by positivity
  have hz' : q+p*t ≤ 1 := by nlinarith
  have l := log_nonpos hz.le hz'
  have m := log_le_log hq (show q ≤ q+p*t by nlinarith)
  have h := mul_le_mul_of_nonneg_left (loss_tangent hr hz) hp.le
  have c := mul_le_mul_of_nonpos_right cap l
  have f := mul_le_mul_of_nonneg_left m (mul_nonneg hq.le (sub_nonneg.mpr ha))
  linarith only [h,c,f,account_tangent hp hq e (hp.le.trans ha)]

theorem cutoff_small {p q a r t : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p+q=1)
    (ord : p ≤ q) (ha : p ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r)
    (cap : p*r ≤ q*a+p*p*t) :
    0 ≤ account p q a + p * loss r + p * loss p * t - p * q * hlog t := by
  have h1 := compensates hp hq e ha ht ht' hr cap
  have h2 := mul_le_mul_of_nonneg_left (loss_mix hp.le hq.le e ht ht') hp.le
  have h3 := mul_le_mul_of_nonneg_left (loss_anti hp.le hq ord (by linarith))
    (mul_nonneg hp.le ht)
  have h4 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left ord hp.le)
    (hlog_nonpos ht ht')
  linarith only [h1,h2,h3,h4]

theorem cutoff_large {p q a t : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p+q=1)
    (ord : p ≤ q) (ha : p ≤ a) (ht : 1 ≤ t) :
    0 ≤ account p q a + p * loss p * t := by
  have h := account_floor hp hq e ha
  have h' := mul_le_mul_of_nonneg_left (loss_anti hp.le hq ord (by linarith)) hp.le
  linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hp.le (loss_nonneg hp.le))]

#print axioms account_tangent
#print axioms account_floor
#print axioms compensates
#print axioms cutoff_small
#print axioms cutoff_large
end Frankl213
