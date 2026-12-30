import Cost214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open Real

variable {a b c d p x z y : ℝ}

theorem step_fee (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : a ≤ p) (hx : 0 < x) (hz : 0 < z) (hy : d ≤ y)
    (m : p+x+z+y=1) :
    cost p x z y - cost a b c d ≤
    (p-a)*(log b + log c - log a - log d) +
    p*((x-b)/b) + p*((z-c)/c) + (a-p) + (1-p)*((y-d)/d) := by
  have hp' := lt_of_lt_of_le ha hp
  have hy' := lt_of_lt_of_le hd hy
  have g₁ := mul_le_mul_of_nonneg_left (log_touch hb hx) hp'.le
  have g₂ := mul_le_mul_of_nonneg_left (log_touch hc hz) hp'.le
  have g₃ := mul_le_mul_of_nonneg_left (log_touch hp' ha) hp'.le
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp'.ne'] at g₃
  have g₄ := mul_le_mul_of_nonneg_left (log_touch hd hy') (by linarith : 0 ≤ 1-p)
  unfold cost
  linarith only [g₁,g₂,g₃,g₄]

theorem pay_fee (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : b*c ≤ a*d) (m : a+b+c+d=1) :
    (1-a)/d ≤ 1 + a/b + a/c := by
  have f : (1-a)/d = 1 + b/d + c/d := by
    field_simp
    linarith
  have g : b/d ≤ a/c := (div_le_div_iff₀ hd hc).mpr h
  have k : c/d ≤ a/b := (div_le_div_iff₀ hd hb).mpr (by linarith)
  linarith

theorem two_fee {r t : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (e : r ≤ -t) (f : 0 ≤ t) (hp : a ≤ p) :
    p*(r/b) ≤ -(a/b)*t := by
  have g := mul_le_mul_of_nonneg_left e (le_trans ha hp)
  have k := mul_le_mul_of_nonneg_right hp f
  rw [← mul_div_assoc,neg_mul,div_mul_eq_mul_div,← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

#print axioms step_fee
#print axioms pay_fee
#print axioms two_fee
end Frankl214
