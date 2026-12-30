import Least207
noncomputable section
open Finset
namespace Frankl207
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
variable {s y : Finset I} {A : Finset (Finset I)} {p : I → ℝ} {w : Finset I → ℝ}

/-- Logarithmic cost of requiring a zero, then of requiring a one in the meet table. -/
def bcost (t : ℝ) := -log t
def tcost (t : ℝ) := -log (1 - t)
def gap (t : ℝ) := t / (1 - t) * bcost t
def fee (t : ℝ) := gap t + tcost t
def ratio (t : ℝ) := tcost t / gap t
def rate (t : ℝ) := (1 + ratio t) * bcost t
def good (t : ℝ) := 0 < t ∧ t < 1

lemma bcost_pos {t : ℝ} (h : good t) : 0 < bcost t :=
  neg_pos.mpr (Real.log_neg h.1 h.2)

lemma tcost_pos {t : ℝ} (h : good t) : 0 < tcost t :=
  neg_pos.mpr (Real.log_neg (by linarith [h.2]) (by linarith [h.1]))

lemma gap_pos {t : ℝ} (h : good t) : 0 < gap t :=
  mul_pos (div_pos h.1 (sub_pos.mpr h.2)) (bcost_pos h)

lemma ratio_pos {t : ℝ} (h : good t) : 0 < ratio t :=
  div_pos (tcost_pos h) (gap_pos h)

lemma ratio_gap {t : ℝ} (h : good t) : ratio t * gap t = tcost t :=
  div_mul_cancel₀ _ (gap_pos h).ne'

lemma rate_form {t : ℝ} (h : good t) :
    rate t = bcost t + (1-t)/t * tcost t := by
  have hg := (gap_pos h).ne'
  have h1 := h.1.ne'
  have h2 := (sub_pos.mpr h.2).ne'
  have h3 := (bcost_pos h).ne'
  unfold rate ratio gap
  field_simp

theorem binary_lower {t a b : ℝ} (ht : good t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : t * b ≤ (1-t) * a) :
    a * log a + b * log b + fee t * b ≤ (a+b) * log (a+b) := by
  rcases hb.eq_or_lt with he|hb
  · rw [← he]; simp
  have ht1 := ht.1
  have ht2 := sub_pos.mpr ht.2
  have hpos := mul_pos ht1 hb
  have ha' : 0 < a := by
    rcases ha.eq_or_lt with he|he
    · rw [← he, mul_zero] at h
      exact False.elim ((not_lt_of_ge h) hpos)
    · exact he
  have hab := add_pos ha' hb
  have hl : log (b/(1-t)) ≤ log (a+b) :=
    Real.log_le_log (div_pos hb ht2) ((div_le_iff₀ ht2).mpr (by linarith))
  rw [log_div hb.ne' ht2.ne'] at hl
  let x := t*b/((1-t)*a)
  have hx : 0 ≤ x := (div_pos hpos (mul_pos ht2 ha')).le
  have hxl : x ≤ 1 := (div_le_iff₀ (mul_pos ht2 ha')).mpr (by simpa using h)
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 1/t ∈ Set.Ioi (0:ℝ) from one_div_pos.mpr ht1)
    (sub_nonneg.mpr hxl) hx (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hc
  rw [show (1-x)*1+x*(1/t)=(a+b)/a by unfold x; field_simp; ring,
    log_div hab.ne' ha'.ne', one_div, log_inv] at hc
  have hxa : a*x=t/(1-t)*b := by unfold x; field_simp
  have hc' := mul_le_mul_of_nonneg_left hc ha
  rw [← mul_assoc,hxa] at hc'
  unfold fee gap bcost tcost
  linarith only [hc', mul_le_mul_of_nonneg_left hl hb.le]

#print axioms bcost_pos
#print axioms tcost_pos
#print axioms gap_pos
#print axioms ratio_pos
#print axioms ratio_gap
#print axioms rate_form
#print axioms binary_lower
end Frankl207
