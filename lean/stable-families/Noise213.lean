import Mixture213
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

theorem noise_bend {p q s : ℝ} (hp : 0 ≤ p) (ord : p ≤ q)
    (e : p+q=1) (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    2*s*(entropy2 p q - 2*p*log 2) ≤
      (1-2*p)*entropy2 s (1-s) + entropy2 p q -
        entropy2 (p*(1-s)+q*s) (q*(1-s)+p*s) := by
  let l := q-p
  have hn : 0 ≤ l := sub_nonneg.mpr ord
  have half : hlog (1/2) = -(log 2)/2 := by
    unfold hlog
    rw [one_div,log_inv]
    ring
  have h1 := bend (show (0:ℝ) ≤ 0 by norm_num) (show 0 ≤ l/2 by linarith) hp (show 0 ≤ 2*s by linarith) (by linarith)
  have h2 := bend hn (show 0 ≤ l/2 by linarith) hp (show 0 ≤ 2*s by linarith) (by linarith)
  have a1 : (1-2*s)*0+2*s*(l/2)=l*s := by ring
  have a2 : (1-2*s)*l+2*s*(l/2)=l*(1-s) := by ring
  have b1 : p+l*s=p*(1-s)+q*s := by unfold l;ring
  have b2 : p+l*(1-s)=q*(1-s)+p*s := by unfold l;ring
  have c : p+l/2=1/2 := by unfold l;linarith
  have d : p+l=q := by unfold l;ring
  have t : hlog (l/2)=(1/2)*hlog l+l*(-(log 2)/2) := by
    rw [show l/2=l*(1/2) by ring,hlog_mul,half]
  rw [a1,b1,c,half,add_zero,hlog_zero,t,hlog_mul l s] at h1
  rw [a2,b2,c,half,d,t,hlog_mul l (1-s)] at h2
  unfold entropy2
  rw [show 1-2*p=l by unfold l; linarith]
  linarith only [h1,h2,congrArg (fun x => x*s*log 2) (show l=1-2*p by unfold l;linarith)]

theorem noise_small {p q s : ℝ} (hp : 0 ≤ p) (ord : p ≤ q)
    (e : p+q=1) (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    p*entropy2 s (1-s)+2*s*(entropy2 p q - p*log 2) ≤
      entropy2 s (1-s)+entropy2 p q -
        entropy2 (p*(1-s)+q*s) (q*(1-s)+p*s) := by
  have t := mul_le_mul_of_nonneg_left (half_chord hs hs') hp
  have m := noise_bend hp ord e hs hs'
  unfold entropy2 at *
  linarith

#print axioms noise_bend
#print axioms noise_small
end Frankl213
