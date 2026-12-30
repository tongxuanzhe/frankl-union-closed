import Noise213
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

theorem split_cost {b s p q : ℝ} (e : p+q=1) (u : b+s=1) :
    combine (p*b) (q*s) + combine (p*s) (q*b) =
      entropy2 b s + entropy2 p q - entropy2 (p*b+q*s) (q*b+p*s) := by
  unfold combine entropy2
  rw [add_comm (p*s) (q*b), hlog_mul p b,hlog_mul p s,hlog_mul q b,hlog_mul q s]
  linarith only [congrArg (fun z => z*(hlog b+hlog s)) e,
    congrArg (fun z => z*(hlog p+hlog q)) u]

theorem binary_cost {s p q a c : ℝ} (hp : 0 ≤ p) (ord : p ≤ q)
    (e : p+q=1) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (ha : 0 < a) (ha' : a < 1) (hc : 0 < c) (hc' : c < 1) :
    p*entropy2 s (1-s)+2*s*(entropy2 p q - p*log 2) ≤
      -(p*(1-s)*log a + q*s*log (1-a)) - (p*s*log c + q*(1-s)*log (1-c)) := by
  have hq := hp.trans ord
  have hb : 0 ≤ 1-s := by linarith
  have l := combine_unit (mul_nonneg hp hb) (mul_nonneg hq hs) ha
    (sub_pos.mpr ha') (by ring)
  have k := combine_unit (mul_nonneg hp hs) (mul_nonneg hq hb) hc
    (sub_pos.mpr hc') (by ring)
  have eq := split_cost e (show (1-s)+s=1 by ring)
  rw [show entropy2 (1-s) s = entropy2 s (1-s) by unfold entropy2;rw [add_comm]] at eq
  linarith only [l,k,eq,noise_small hp ord e hs hs']

theorem color_divergence {V : Finset I} {x u : I → ℝ} {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hx : ∀ i ∈ V, 0 ≤ x i) (hu : ∀ i ∈ V, 0 < u i)
    (nx : (∑ i ∈ V, x i) = s) (nu : (∑ i ∈ V, u i) = c) :
    hlog s - s*log c ≤ ∑ i ∈ V, (hlog (x i)-x i*log (u i)) := by
  have bound (i) (hi : i ∈ V) :
      (1+log (s/c))*x i - (s/c)*u i ≤ hlog (x i)-x i*log (u i) := by
    have t := hlog_tangent (hx i hi) (mul_pos (div_pos hs hc) (hu i hi))
    rw [log_mul (div_pos hs hc).ne' (hu i hi).ne'] at t
    linarith
  have h := sum_le_sum bound
  rw [sum_sub_distrib,←mul_sum,←mul_sum,nu,nx,div_mul_cancel₀ _ hc.ne', log_div hs.ne' hc.ne'] at h
  unfold hlog at *
  linarith

#print axioms split_cost
#print axioms binary_cost
#print axioms color_divergence
end Frankl213
