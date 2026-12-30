import Corr214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open Real

variable {a b c d p x z y : ℝ}

theorem split_sign (m : a+b+c+d=1) :
    b*c - a*((b+d)*(c+d)) = (1-a)*(b*c-a*d) := by
  linear_combination -(a*d)*m

theorem negative_pair (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (ab : b ≤ a) (ac : c ≤ a) (ad : d < a)
    (m : a+b+c+d = 1) (r : a*d ≤ b*c) :
    log (b+d) + log (c+d) < ent a b c d + log b + log c := by
  have h := split_sign m
  have ha := hb.trans_le ab
  have sa : 0 < 1-a := by linarith
  have u : 0 < b+d := by linarith
  have v : 0 < c+d := by linarith
  have lp : log (a*((b+d)*(c+d))) =
      log a + (log (b+d) + log (c+d)) := by
    rw [log_mul ha.ne' (mul_pos u v).ne',log_mul u.ne' v.ne']
  have lq := log_mul hb.ne' hc.ne'
  have pos := mul_pos ha (mul_pos u v)
  rcases r.eq_or_lt with e|e
  · have dd : 0 < d := by
      by_contra! hn
      have := mul_pos hb hc
      have := mul_nonpos_of_nonneg_of_nonpos ha.le hn
      linarith
    have st := strict_min4 hb hc dd ab ac ad m
    have hr : b*c = a*((b+d)*(c+d)) := by rw [← sub_eq_zero,h,← e]; ring
    rw [hr] at lq
    linarith
  · have z₀ := min_entropy4 hb hc hd ab ac ad.le m
    have hlt := mul_pos sa (sub_pos.mpr e)
    have hl := log_lt_log pos (by linarith : a*((b+d)*(c+d)) < b*c)
    linarith

theorem pair_contradiction (hb : 0 < b) (hc : 0 < c)
    (hd : 0 ≤ d) (ab : b ≤ a) (ac : c ≤ a)
    (bd : d ≤ b) (cd : d ≤ c) (ad : d < a) (m : a+b+c+d = 1)
    (n : p+x+z+y=1) (e : x+y ≤ b+d) (f : z+y ≤ c+d)
    (hx : 0 < x) (hz : 0 < z) (hy : 0 < y)
    (w : ent a b c d + log b + log c ≤ log (b+d) + log (c+d))
    (w' : ent a b c d + log b + log c ≤ cost p x z y)
    (g : 0 < d → ent a b c d + log a + log d ≤ log y) : False := by
  rcases le_or_gt (a*d) (b*c) with r|r
  · exact (negative_pair hb hc hd ab ac ad m r).not_ge w
  have u : 0 < d := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (hb.trans_le ab).le hn, mul_pos hb hc]
  have v : d < y := by
    by_contra! le
    linarith [log_le_log hy le,strict_min4 hb hc u ab ac ad m,g u]
  exact (pair_positive (hb.trans_le ab) u bd cd hx hz v m n e f r).not_ge w'

#print axioms split_sign
#print axioms negative_pair
#print axioms pair_contradiction
end Frankl214
