import Price213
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

def combine (a b : ℝ) := hlog (a+b) - hlog a - hlog b

theorem combine_scale (l x y : ℝ) :
    combine (l*x) (l*y) = l*combine x y := by
  unfold combine
  rw [←mul_add,hlog_mul,hlog_mul,hlog_mul]
  ring

theorem combine_unit {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (e : p+q=1) :
    combine a b ≤ -(a*log p + b*log q) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1,h2,combine,hlog]
  have l := hlog_tangent ha (mul_pos h hp)
  have k := hlog_tangent hb (mul_pos h hq)
  rw [log_mul h.ne' hp.ne'] at l
  rw [log_mul h.ne' hq.ne'] at k
  unfold combine hlog
  unfold hlog at l k
  linarith only [l,k,congrArg (fun z => (a+b)*z) e]

theorem combine_both {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    combine a b + combine c d ≤ combine (a+c) (b+d) := by
  rcases (add_nonneg ha hc).eq_or_lt with h|h
  · simp [show a = 0 by linarith,show c=0 by linarith,combine,hlog]
  rcases (add_nonneg hb hd).eq_or_lt with k|k
  · simp [show b = 0 by linarith,show d=0 by linarith,combine,hlog]
  have t := add_pos h k
  have e : (a+c)/(a+c+(b+d)) + (b+d)/(a+c+(b+d)) = 1 := by rw [←add_div,div_self t.ne']
  have r := combine_unit ha hb (div_pos h t) (div_pos k t) e
  have s := combine_unit hc hd (div_pos h t) (div_pos k t) e
  rw [log_div h.ne' t.ne',log_div k.ne' t.ne'] at r s
  unfold combine hlog at *
  linarith only [r,s]

theorem bend {a b p s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (ht : s ≤ 1) :
    (1-s)*(hlog (p+a)-hlog a)+s*(hlog (p+b)-hlog b) ≤
    hlog (p+((1-s)*a+s*b))-hlog ((1-s)*a+s*b) := by
  have r := combine_both (mul_nonneg (sub_nonneg.mpr ht) hp)
    (mul_nonneg (sub_nonneg.mpr ht) ha) (mul_nonneg hs hp) (mul_nonneg hs hb)
  rw [combine_scale,combine_scale,show (1-s)*p+s*p=p by ring] at r
  unfold combine at r
  linarith

#print axioms combine_scale
#print axioms combine_unit
#print axioms combine_both
#print axioms bend
end Frankl213
