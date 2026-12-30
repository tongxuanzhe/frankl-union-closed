import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
noncomputable section
open Finset
namespace Frankl211
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

def tlog (x : ℝ) := x * log x
def chip (a b : ℝ) := tlog (a+b) - tlog a - tlog b

@[simp] lemma tlog_zero : tlog 0 = 0 := by simp [tlog]
@[simp] lemma chip_zero (a : ℝ) : chip a 0 = 0 := by simp [chip]
lemma chip_swap (a b : ℝ) : chip a b = chip b a := by
  simp only [chip, add_comm a b]
  ring

lemma tlog_mul (x y : ℝ) : tlog (x*y) = x*tlog y + y*tlog x := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  unfold tlog
  rw [log_mul hx hy]
  ring

lemma chip_scale (a b r : ℝ) : chip (r*a) (r*b) = r * chip a b := by
  unfold chip
  rw [← mul_add, tlog_mul, tlog_mul, tlog_mul]
  ring

lemma chip_grows {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) :
    chip a c ≤ chip b c := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun u => chip u c)
      (log (x+c) - log x) x := by
    intro x hx
    have hp : 0 < x+c := by linarith
    have hi := hasDerivAt_id' x
    have hj := hi.add_const c
    have df := ((hj.mul (hj.log hp.ne')).sub (hi.mul (hi.log hx.ne'))).sub_const (tlog c)
    convert df using 1
    · rfl
    · simp [hx.ne', hp.ne', div_eq_mul_inv]
  have mono : MonotoneOn (fun u => chip u c) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => log (x+c) - log x) (convex_Ici 0)
    · have hf : Continuous tlog := Real.continuous_mul_log
      exact ((hf.comp (continuous_id.add continuous_const)).sub hf |>.sub continuous_const).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact sub_nonneg.mpr (log_le_log hx (by linarith))
  exact mono ha (ha.trans hab) hab

lemma chip_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ chip a b := by
  simpa [chip_swap 0 b] using chip_grows le_rfl ha hb

def saving (a b c r : ℝ) :=
  chip a ((1-r)*c) + chip b (r*c) - chip b c

theorem exact_chip (a b c r : ℝ) :
    chip (a+(1-r)*c) (b+r*c) + saving a b c r =
      chip a (b+c) + c * chip (1-r) r := by
  unfold saving
  rw [← chip_scale (1-r) r c, mul_comm c (1-r), mul_comm c r]
  unfold chip
  rw [show a+(1-r)*c+(b+r*c) = a+(b+c) by ring,
      show (1-r)*c+r*c=c by ring]
  ring

theorem saving_floor {a b c r : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (h1 : r ≤ 1) (ha : (1-r)*b ≤ a) :
    0 ≤ saving a b c r := by
  have hx := sub_nonneg.mpr h1
  have h := chip_grows (mul_nonneg hx hb) ha (mul_nonneg hx hc)
  have k := chip_grows (mul_nonneg hr hb) (mul_le_of_le_one_left hb h1) (mul_nonneg hr hc)
  rw [chip_scale] at h k
  unfold saving
  linarith

theorem saving_lower {a b c r : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (h1 : r ≤ 1) (ha : b ≤ a) :
    (1-r)*(chip a c-chip b c) ≤ saving a b c r := by
  have hx := sub_nonneg.mpr h1
  have h := chip_grows (mul_nonneg hx (hb.trans ha))
    (mul_le_of_le_one_left (hb.trans ha) (sub_le_self _ hr)) (mul_nonneg hx hc)
  have k := chip_grows (mul_nonneg hr hb) (mul_le_of_le_one_left hb h1) (mul_nonneg hr hc)
  rw [chip_scale] at h k
  unfold saving
  linarith

#print axioms tlog_zero
#print axioms chip_zero
#print axioms chip_swap
#print axioms tlog_mul
#print axioms chip_scale
#print axioms chip_grows
#print axioms chip_nonneg
#print axioms exact_chip
#print axioms saving_floor
#print axioms saving_lower
end Frankl211
