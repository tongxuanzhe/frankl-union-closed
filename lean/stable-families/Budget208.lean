import Blocks208
noncomputable section
open Finset
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {u v x y z : Finset I} {a b t : Fin 3 → Finset I} {i j : Fin 3} {k l : ℕ}

variable {D E : Finset (Finset I)} {w : I → ℝ} {c : ℝ}

def splitCost (a b : ℝ) := (a+b)*log (a+b) - a*log a - b*log b

lemma split_nonneg {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0 ≤ splitCost a b := by
  have p := mul_le_mul_of_nonneg_left (log_le_log ha (show a ≤ a+b by linarith)) ha.le
  have q := mul_le_mul_of_nonneg_left (log_le_log hb (show b ≤ a+b by linarith)) hb.le
  unfold splitCost
  linarith

lemma tangent {a u n m : ℝ} (ha : 0<a) (hu : 0<u) (hn : 0<n) (hm : 0<m) :
    a * (log u + log n - log a - log m) ≤ u*n/m - a := by
  have h := log_le_sub_one_of_pos (show 0 < u*n / (a*m) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul hu.ne' hn.ne',log_mul ha.ne' hm.ne'] at h
  have b := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a (u * n / (a * m)) 1, mul_one, show a * (u * n / (a * m)) = u*n/m by field_simp] at b
  linarith

lemma split_estimate {a b u r : ℝ} (ha : 0<a) (hb : 0<b) (hu : 0<u) (hr : 0<r) :
    splitCost a b + (a*log u + b*log r) ≤ (a+b)*log (u+r) := by
  have p := tangent ha hu (add_pos ha hb) (add_pos hu hr)
  have q := tangent hb hr (add_pos ha hb) (add_pos hu hr)
  have h : u*(a+b)/(u+r) + r*(a+b)/(u+r) = a+b := by
    field_simp
  unfold splitCost
  linarith

#print axioms split_nonneg
#print axioms tangent
#print axioms split_estimate
end Frankl208
