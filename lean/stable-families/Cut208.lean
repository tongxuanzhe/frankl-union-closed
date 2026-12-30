import Blocks208
noncomputable section
open Finset
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {J R : Type*} {v : Finset I} {s : Finset J} {r : Finset R}
variable {q : J → I → ℝ} {w : I → ℝ} {a y : J → ℝ} {h g b : R → ℝ} {e : J → R → ℝ}

def plateau (t z : ℝ) := min (z/(2*t)) (1 - z/(2*t))

theorem two_tests {x u v a b t : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 < t) (ha : 0 < a)
    (hb : 0 < b) (h1 : a < (2*u)*b) (h2 : a < v*b)
    (hc : x/2 ≤ plateau t b) :
    plateau t a < x * u + (1-x)*v := by
  have h3 := (hc.trans (min_le_right _ _))
  have h4 : b / (2*t) ≤ 1 - x/2 := by linarith
  have h5 := (div_le_iff₀ (by positivity : 0 < 2*t)).mp h4
  have h6 : (1-x/2)*a < (x * u + (1-x)*v)*b := by
    rcases eq_or_lt_of_le hx with rfl|hp
    · linarith
    · have h7 := mul_lt_mul_of_pos_left h1 hp
      have h8 := mul_le_mul_of_nonneg_left h2.le (sub_nonneg.mpr hx')
      linarith
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  rw [div_lt_iff₀ (by positivity : 0 < 2*t)]
  apply lt_of_mul_lt_mul_right _ hb.le
  have h9 := mul_le_mul_of_nonneg_left h5 ha.le
  have h10 := mul_lt_mul_of_pos_right h6 (show 0 < 2*t by positivity)
  linarith

lemma count_logs {m : ℕ} (hm : 0 < m) (he : m < 2^15) :
    0 ≤ log m ∧ log m < 15 * log 2 := by
  refine ⟨log_nonneg (by exact_mod_cast hm),?_⟩
  have h := log_lt_log (by exact_mod_cast hm : (0:ℝ) < m)
    (by exact_mod_cast he : (m:ℝ) < 2^15)
  rw [log_pow] at h
  exact_mod_cast h

theorem no_plateau {t x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 0 < t)
    (hc : x/2 ≤ plateau t (log (2^50))) :
    plateau t (log 29546) < x * (4607/29546) + (1-x)*(9484/29546) := by
  have ha : 0 < log 29546 := log_pos (by norm_num)
  have hb : 0 < log (2^50) := log_pos (by norm_num)
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have h3 := (count_logs (m:=29546) (by decide) (by decide)).2
  norm_num at h3
  apply two_tests hx hx' ht ha hb _ _ hc
  · rw [log_pow];norm_num;linarith
  · rw [log_pow];norm_num;linarith

#print axioms two_tests
#print axioms count_logs
#print axioms no_plateau
end Frankl208
