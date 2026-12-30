import Binary211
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

lemma tlog_line {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    tlog b + (a-b)*(1+log b) ≤ tlog a := by
  rcases ha.eq_or_lt with ha|ha
  · subst a
    rw [tlog_zero]
    unfold tlog
    linarith
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  have e := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a _ (1:ℝ),mul_div_cancel₀ _ ha.ne'] at e
  unfold tlog
  linarith

lemma chip_tangent {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 < b) :
    chip x a ≤ chip x b + (a-b) * (log (x+b) - log b) := by
  have ht : 0 < x+b := by linarith
  have h : (x+a) * (log (x+a) - log (x+b)) - a * (log a - log b) ≤ 0 := by
    rcases ha.eq_or_lt with ha|ha
    · subst a
      simp only [zero_mul,sub_zero,add_zero]
      rcases hx.eq_or_lt with hx|hx
      · subst x
        simp
      exact mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr (log_le_log hx (by linarith)))
    have h1 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < x+a) ht)
    rw [log_div (by linarith) ht.ne'] at h1
    have h2 := log_le_sub_one_of_pos (div_pos (mul_pos (by linarith : 0 < x+a) hb)
      (mul_pos ha ht))
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) hb.ne',
      log_mul ha.ne' ht.ne'] at h2
    have k1 := mul_le_mul_of_nonneg_left h1 hx
    have k2 := mul_le_mul_of_nonneg_left h2 ha.le
    have id : x*((x+a)/(x+b)-1)+a*((x+a)*b/(a*(x+b))-1) = 0 := by
      field_simp
      ring
    linarith only [k1,k2,id]
  unfold chip tlog
  linarith only [h]

lemma octave {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (h : u ≤ a) :
    (a+u)*(log (a+u)-log a) ≤ 2*u*log 2 := by
  have hed : (a+u)*(log (a+u)-log a) = a * tlog ((a+u)/a) := by
    unfold tlog
    rw [log_div (by positivity) ha.ne',← mul_assoc, mul_div_cancel₀ _ ha.ne']
  have ht := (strictConvexOn_mul_log.convexOn).2
      (show (1:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
      (show (2:ℝ) ∈ Set.Ici (0:ℝ) by norm_num)
      (show 0 ≤ (a-u)/a from div_nonneg (sub_nonneg.mpr h) ha.le)
      (div_nonneg hu ha.le) (by field_simp; ring)
  simp only [smul_eq_mul,log_one,mul_zero,mul_one,zero_add] at ht
  rw [show (a-u)/a+u/a*2=(a+u)/a by field_simp; ring] at ht
  rw [hed]
  refine (mul_le_mul_of_nonneg_left ht ha.le).trans_eq ?_
  field_simp

#print axioms tlog_line
#print axioms chip_tangent
#print axioms octave
end Frankl211
