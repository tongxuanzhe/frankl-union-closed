import Cost211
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

def through (p u r : ℝ) :=
  chip p (u+(p+u)) + (1-r) * chip u (p+u) - chip p ((1-r)*u)

lemma top_heavy (z : ℝ) : chip z z = 2*z*log 2 := by
  have h := chip_scale 1 1 z
  rw [mul_one] at h
  rw [h]
  unfold chip tlog
  rw [one_add_one_eq_two,log_one]
  ring

lemma through_full (p u : ℝ) : through p u 0 = 2*(p+u)*log 2 := by
  unfold through
  rw [← top_heavy, sub_zero, one_mul, one_mul]
  unfold chip
  rw [← add_assoc]
  ring

theorem through_tangent {p u r : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hr : r ≤ 1) :
    2*(p+u)*log 2 - r*((p+u+u)*(log (p+u+u) - log (p+u))) ≤
    through p u r := by
  have h := through_full p u
  unfold through at *
  rw [sub_zero,one_mul,one_mul] at h
  rcases hu.eq_or_lt with hu|hu
  · subst u
    simpa [chip_swap 0 p] using h.ge
  have h1 := chip_tangent hp (mul_nonneg (sub_nonneg.mpr hr) hu.le) hu
  have h2 : chip u (p+u) - u*(log (p+u)-log u) =
      (p+u+u)*(log (p+u+u)-log (p+u)) := by
    unfold chip tlog
    rw [add_comm u (p+u)]
    ring
  rw [← h2]
  linarith only [h,h1]

theorem through_lower {p u r : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hr : 0 ≤ r) (h1 : r ≤ 1) :
    (2*(p+u)-r*(2*u))*log 2 ≤ through p u r := by
  apply le_trans _ (through_tangent hp hu h1)
  rcases (add_nonneg hp hu).eq_or_lt with h|h
  · have he : u = 0 := by linarith
    subst u
    simp
  have hb := octave h hu (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hb hr]

theorem signal_bound (s : Finset I) (p u : I → ℝ) {r d l : ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hu : ∀ i ∈ s, 0 ≤ u i)
    (hr : 0 ≤ r) (h1 : r ≤ 1)
    (hm : ∑ i ∈ s, 2*(p i+u i) = d)
    (hl : ∑ i ∈ s, p i = l) :
    (d-r*(d-2*l))*log 2 ≤ ∑ i ∈ s, through (p i) (u i) r := by
  have h : ∑ i ∈ s, 2*u i = d-2*l := by
    rw [←hm,←hl,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have e := sum_le_sum (s := s) fun i hi => through_lower (hp i hi) (hu i hi) hr h1
  rw [←sum_mul,sum_sub_distrib,hm,←mul_sum,h] at e
  exact e

#print axioms top_heavy
#print axioms through_full
#print axioms through_tangent
#print axioms through_lower
#print axioms signal_bound
end Frankl211
