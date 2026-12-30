import Chord213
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

def loss (u : ℝ) := hlog u - u + 1
def entropy2 (p q : ℝ) := -(hlog p + hlog q)
def account (p q a : ℝ) := p * hlog a + (entropy2 p q-p) * a

lemma hlog_step {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    hlog (x+y) + hlog (x+z) ≤ hlog x + hlog (x+y+z) := by
  by_cases w : y+z=0
  · rw [show y = 0 by linarith,show z = 0 by linarith]
    simp
  have cv : ConvexOn ℝ (Set.Ici 0) hlog := Real.convexOn_mul_log
  have h0 : x ∈ Set.Ici (0:ℝ) := hx
  have h1 : x+y+z ∈ Set.Ici (0:ℝ) := by rw [Set.mem_Ici]; linarith
  have a := div_nonneg hy (add_nonneg hy hz)
  have b := div_nonneg hz (add_nonneg hy hz)
  have e : y/(y+z)+z/(y+z)=1 := by rw [←add_div,div_self w]
  have ca := cv.2 h0 h1 a b e
  have cb := cv.2 h0 h1 b a ((add_comm _ _).trans e)
  simp only [smul_eq_mul] at ca cb
  rw [show y/(y+z)*x+z/(y+z)*(x+y+z) = x+z by field_simp; ring] at ca
  rw [show z/(y+z)*x+y/(y+z)*(x+y+z) = x+y by field_simp; ring] at cb
  linarith [congrArg (fun t : ℝ => t*(hlog x + hlog (x+y+z))) e]

lemma loss_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    loss y + (x-y)*log y ≤ loss x := by
  unfold loss
  have h := hlog_tangent hx hy
  unfold hlog at *
  linarith

lemma loss_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ loss x := by
  have h := loss_tangent hx (show (0:ℝ)<1 by norm_num)
  simpa [loss,hlog] using h

lemma loss_anti {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    loss q ≤ loss p := by
  linarith [loss_tangent hp hq, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpq)
    (log_nonpos hq.le hq1)]

lemma hlog_nonpos {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    hlog s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs (log_nonpos hs hs')

lemma loss_mix {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)*loss q + p*hlog t ≤ loss (q+p*t) := by
  have h := hlog_step (mul_nonneg hq ht) (mul_nonneg hp ht)
    (mul_nonneg hq (sub_nonneg.mpr ht'))
  rw [show q*t+p*t+q*(1-t)=q+p*t by ring,
    show q*t+p*t=t by rw [←add_mul,add_comm,hs,one_mul],
    show q*t+q*(1-t)=q by ring,hlog_mul] at h
  unfold loss
  linarith [congrArg (fun s : ℝ => s*t) hs,congrArg (fun s : ℝ => s*hlog t) hs]

#print axioms hlog_step
#print axioms loss_tangent
#print axioms loss_nonneg
#print axioms loss_anti
#print axioms hlog_nonpos
#print axioms loss_mix
end Frankl213
