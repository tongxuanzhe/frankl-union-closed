import Tilt214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open Real

variable {a b c d p x z y : ℝ}

theorem pair_positive (ha : 0 < a) (hd : 0 < d)
    (hb : d ≤ b) (hc : d ≤ c) (hx : 0 < x) (hz : 0 < z)
    (hy : d < y) (m : a+b+c+d=1) (n : p+x+z+y=1)
    (e : x+y ≤ b+d) (f : z+y ≤ c+d) (r : b*c < a*d) :
    cost p x z y < ent a b c d + log b + log c := by
  have b0 := lt_of_lt_of_le hd hb
  have c0 := lt_of_lt_of_le hd hc
  have pa : a < p := by linarith
  have w := step_fee ha b0 c0 hd pa.le hx hz hy.le n
  have v := pay_fee b0 c0 hd r.le m
  have u := mul_neg_of_pos_of_neg (sub_pos.mpr pa) (corr_slope ha b0 c0 hd r)
  have h₁ := two_fee (r := x-b) b0 ha.le (by linarith : x-b ≤ -(y-d))
    (sub_nonneg.mpr hy.le) pa.le
  have h₂ := two_fee (r := z-c) c0 ha.le (by linarith : z-c ≤ -(y-d))
    (sub_nonneg.mpr hy.le) pa.le
  have h₃ := le_trans (div_le_div_of_nonneg_right (by linarith : 1-p ≤ 1-a) hd.le) v
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hy.le)
  rw [div_mul_eq_mul_div, mul_div_assoc] at h₄
  have w' : cost p x z y - cost a b c d < 0 := by
    linarith only [w,u,h₁,h₂,h₄,e,f,n,m]
  exact lt_of_lt_of_le (sub_neg.mp w') (cost_le m hd hb hc)

theorem min_entropy4 (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (ab : b ≤ a) (ac : c ≤ a) (ad : d ≤ a)
    (m : a+b+c+d = 1) : -log a ≤ ent a b c d := by
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log hb ab) hb.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log hc ac) hc.le
  have h₃ : d * log d ≤ d * log a := by
    rcases hd.eq_or_lt with u|u
    · simp [← u]
    · exact mul_le_mul_of_nonneg_left (log_le_log u ad) hd
  unfold ent
  linarith only [h₁,h₂,h₃,congrArg (fun x => x * log a) m]

theorem strict_min4 (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (ab : b ≤ a) (ac : c ≤ a) (ad : d < a)
    (m : a+b+c+d = 1) : -log a < ent a b c d := by
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log hb ab) hb.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log hc ac) hc.le
  have h₃ := mul_lt_mul_of_pos_left (log_lt_log hd ad) hd
  unfold ent
  linarith only [h₁,h₂,h₃,congrArg (fun x => x * log a) m]

#print axioms pair_positive
#print axioms min_entropy4
#print axioms strict_min4
end Frankl214
