import Dual213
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

theorem gap_large {c n z h t L K u A : ℝ}
    (zpos : 0 < z) (lpos : 0 ≤ L)
    (_np : 0 < n) (cn : 1 ≤ 2*n*c)
    (ent : z*h ≥ L*t + A)
    (rows : 2*n*(z*u) < 2*n*c*A + h-A)
    (hit : z*u ≤ t)
    (cert : (2*n*c-1)*z*(K-u*L) ≤ 2*n*z*u-K) :
    K < h := by
  by_contra! le
  have cut : A ≤ z*(K-u*L) := by
    linarith only [ent,mul_le_mul_of_nonneg_left hit lpos,
      mul_le_mul_of_nonneg_left le zpos.le]
  linarith only [mul_le_mul_of_nonneg_left cut (sub_nonneg.mpr cn),rows,le,cert]

theorem gap_mono {c n z y h K u : ℝ}
    (hz : y ≤ z) (hu : c ≤ u) (hc : 0 ≤ c) (hn : 0 < n)
    (hh : 0 ≤ h) (hi : h ≤ 1) (cert : (2*n*c-1)*y*h ≤ 2*n*y*u-K) :
    (2*n*c-1)*z*h ≤ 2*n*z*u-K := by
  have r : 0 ≤ 2*n*u - (2*n*c-1)*h := by
    have e := (mul_le_of_le_one_right hc hi).trans hu
    linarith only [hh,mul_le_mul_of_nonneg_left e hn.le]
  linarith only [cert,mul_nonneg r (sub_nonneg.mpr hz)]

theorem strong_enough {n c l D z K h : ℝ}
    (hn : 0 < n) (hl : 0 < l) (_cn : 1 ≤ 2*n*c) (_hc : 0 < c) (hz : 0 < z)
    (deg : 2*z*l = l+D) (cap : K ≤ n)
    (term : (l+1)*c*h ≤ log (l+1) + 1) (hh : 0 ≤ h)
    (suff : 2*z*(log (l+1)+1) ≤ D-1) :
    (2*n*c-1)*z*h ≤ 2*n*z*(l/(l+1))-K := by
  have lp : 0 < l+1 := by linarith
  apply le_of_mul_le_mul_right _ lp
  rw [sub_mul _ K, mul_assoc (2*n*z),div_mul_cancel₀ _ lp.ne']
  linarith only [mul_le_mul_of_nonneg_right cap lp.le,congrArg (fun x => n*x) deg,
    mul_le_mul_of_nonneg_left term (mul_pos (by linarith : 0 < 2*n) hz).le,
    mul_le_mul_of_nonneg_left suff hn.le,
    mul_nonneg (mul_nonneg hz.le hh) lp.le]

theorem lost_mass {x : ℝ} (h : 0 < 1-x) : x ≤ -log (1-x) := by
  linarith [log_le_sub_one_of_pos h]

#print axioms gap_large
#print axioms gap_mono
#print axioms strong_enough
#print axioms lost_mass
end Frankl213
