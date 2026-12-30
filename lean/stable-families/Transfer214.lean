import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open Real

variable {I : Type*} [Fintype I]

theorem peel_single (q Q f w : ℝ) (a : q ≤ Q) (b : q < Q → w ≤ 2*q)
    (d : 2*q ≤ f) :
    Q*w + f*(1-Q) ≤ q*w + f*(1-q) := by
  rcases a.eq_or_lt with e|e
  · rw [e]
  · linarith [mul_nonneg (sub_nonneg.mpr e.le) (sub_nonneg.mpr ((b e).trans d))]

theorem rear_sum (q f w d : I → ℝ) (Q : ℝ)
    (a : ∀ i, q i ≤ Q)
    (b : ∀ i, q i < Q → w i ≤ 2*q i)
    (c : ∀ i, 2*q i ≤ f i)
    (e : ∀ i, 1-q i ≤ d i) (n : ∀ i, 0 ≤ q i) :
    Q*(∑ i, w i) + (1-Q)*(∑ i, f i) ≤ ∑ i, (q i*w i + f i*d i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_comm (1-Q)]
  apply (peel_single _ _ _ _ (a i) (b i) (c i)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (e i)
    (by linarith [c i,n i]))

theorem rear_eq (q h k z : ℝ) (e : q < 1)
    (a : q*h+(1-q)*k ≤ z) (b : z ≤ h) (d : h ≤ k) : z = h ∧ h = k := by
  have hk : h = k := by
    rcases d.eq_or_lt with r|r
    · exact r
    · linarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr r)]
  rw [hk] at a b ⊢
  exact ⟨le_antisymm b (by linarith only [a]),rfl⟩

theorem paired_lower (g u v y h L s t a b : ℝ)
    (ea : g + u + y/2 + a - s ≤ h)
    (eb : g + v + y/2 + b - s ≤ L)
    (ec : t ≤ g + u + v + y) :
    t + g + (a + b) - 2*s ≤ h+L := by linarith

theorem pair_book (ell e s a b fee j t : ℝ)
    (ha : j + 2*ell + a + b - 2*s + t ≤ 2*j + fee)
    (hb : 2*s ≤ ell-e) (hc : j ≤ ell) :
    e + a + b + t ≤ fee := by linarith

theorem deficit (k w s e : ℝ) (a : w ≤ k) (b : e ≤ w)
    (c : w/2 + k - s ≤ e) (d : 2*s < k) : False := by linarith

#print axioms peel_single
#print axioms rear_sum
#print axioms rear_eq
#print axioms paired_lower
#print axioms pair_book
#print axioms deficit
end Frankl214
