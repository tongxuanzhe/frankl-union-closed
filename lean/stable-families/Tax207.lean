import Cube207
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

variable {x z b d y : Finset I} {a : I → ℝ} {i : I} {f g : Finset I → ℝ}

lemma tprob {b : ℝ} (h : 0 < b) : tcost (prob b) = log (1+b) := by
  unfold tcost
  rw [prob_diff h,one_div, log_inv, neg_neg]

lemma act_diff {b : ℝ} (h : 0 < b) :
    log b = tcost (prob b) - bcost (prob b) := by
  rw [tprob h,bcost,prob, log_div h.ne' (by linarith : 1+b ≠ 0)]
  ring

lemma ratio_identity {p : ℝ} (hp : good p) (u v : ℝ) :
    ratio p * (tcost p * (u+v) - (tcost p-bcost p) * v - fee p * u) =
    tcost p / p * v - tcost p * (u+v) := by
  have he := ratio_gap hp
  have he' : ratio p * bcost p = tcost p / p - tcost p := by
    have h1 := hp.1
    have h2 := sub_pos.mpr hp.2
    unfold gap at he
    field_simp at he ⊢
    linarith only [he]
  unfold fee
  linear_combination v * he' - u * he

lemma scalar_cost {b k u v : ℝ} (h : 0 < b) (hk : k ≤ ratio (prob b))
    (he : prob b * u ≤ (1-prob b) * v) :
    k * (log (1+b) * (u+v) - log b * v - fee (prob b) * u) ≤
    charge b * v - log (1+b) * (u+v) := by
  rw [charge,← tprob h,act_diff h,← ratio_identity (prob_good h)]
  apply mul_le_mul_of_nonneg_right hk
  let p := prob b
  have hp := prob_good h
  have hn := mul_nonneg (sub_nonneg.mpr he) (bcost_pos hp).le
  unfold fee gap
  have ht := sub_pos.mpr hp.2
  field_simp
  linarith only [hn]

#print axioms tprob
#print axioms act_diff
#print axioms ratio_identity
#print axioms scalar_cost
end Frankl207
