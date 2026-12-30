import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
noncomputable section
open Real
namespace Frankl187
set_option maxHeartbeats 1150000


/-- Contribution from increasing the free probability above the reference. -/
theorem fee {f t l : ℝ} (hf : 0 ≤ f) (_ht : 0 ≤ t)
    (hl : 0 ≤ l) (hu : 2*l ≤ 5*t) (h : f+t ≤ 1) :
    5*(f^2-t^2)+2*(1-l)*(f-t) ≤ 2*(f-t)+5*max (f-t) 0 := by
  rcases le_total f t with hft|htf
  · rw [max_eq_right (by linarith : f-t ≤ 0)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hft),
      mul_nonpos_of_nonneg_of_nonpos hf (sub_nonpos.mpr hft)]
  · rw [max_eq_left (sub_nonneg.mpr htf)]
    nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr htf),
      mul_nonneg hl (sub_nonneg.mpr htf)]

def total (b c f G I : ℝ) :=
  5*(f^2-b*c-(1-b)*G)+2*(c-I+f-b)

theorem low {b c f G I : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f)
    (h : f+b ≤ 1) :
    total b c f G I + (1-5*b)*(b-c)+2*I+5*(1-b)*G ≤
      b+c+2*(f-b)+5*max (f-b) 0 := by
  unfold total
  linarith [fee hf hb (le_refl (0:ℝ)) (by linarith) h]

def support (b c f G I t T l δ : ℝ) :=
  (5*t-1)/2*t+T*(b-t)+l*(f-t)+δ ≤ I+(5*t-1)/2*c+5/2*(1-t)*G

theorem middle {b c f G I T l δ : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f)
    (h : f+b ≤ 1) (hl : 0 ≤ l) (hu : 2*l ≤ 5*b)
    (hs : support b c f G I b T l δ) :
    total b c f G I + 2*δ ≤ b+c+2*(f-b)+5*max (f-b) 0 := by
  unfold total
  unfold support at hs
  linarith [fee hf hb hl hu h]

theorem high {b c f G I T l δ : ℝ} (hb : 1/2 ≤ b) (hf : 0 ≤ f)
    (h : f+b ≤ 1) (hu : l ≤ 1/10) (hT : 1 ≤ T) (hg : G-c ≤ 1)
    (hs : support b c f G I (1/2) T l δ) :
    total b c f G I + 2*δ ≤ b+c+2*(f-b)+5*max (f-b) 0 := by
  unfold total
  unfold support at hs
  have h1 := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hb)
  have h2 := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hb)
  have h3 : f-1/2 ≤ 0 := by linarith
  have h4 := mul_nonpos_of_nonneg_of_nonpos hf h3
  have h5 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h3
  rw [max_eq_right (by linarith : f-b ≤ 0)]
  linarith

theorem global_bound {D g Γ R Q B : ℝ} (h : 7*(D+Γ)+R+5*Q ≤ g-Γ+2*Γ+5*(Γ+B)) :
    D ≤ (g-Γ)/7+5/7*B-(5*Q+R)/7 := by linarith

theorem caps {u h g f δ : ℝ} 
    (hc : u ≤ g) (hd : u ≤ 7*max f 0+h) (hδ : 0 ≤ δ) :
    u ≤ 7*max (f-δ) 0+min (7*δ+h) g := by
  apply le_add_of_sub_left_le
  apply le_min
  · rcases le_total f 0 with h1|h1
    · rw [max_eq_right h1] at hd
      linarith [le_max_right (f-δ) 0]
    · rw [max_eq_left h1] at hd
      linarith [le_max_left (f-δ) 0]
  · linarith [le_max_right (f-δ) 0]

#print axioms Frankl187.fee
#print axioms Frankl187.low
#print axioms Frankl187.middle
#print axioms Frankl187.high
#print axioms Frankl187.global_bound
#print axioms Frankl187.caps
end Frankl187
