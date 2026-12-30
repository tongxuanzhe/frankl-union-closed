import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable (F : J → Finset (Finset I)) (D : Finset (Finset I))

theorem sliced_harris (d : IsLowerSet (D : Set (Finset I)))
    (f : ∀ j, IsLowerSet (F j : Set (Finset I))) :
    (∑ j, (F j).card) * D.card ≤ 2 ^ Fintype.card I * (∑ j, (F j ∩ D).card) := by
  rw [sum_mul,mul_sum]
  exact sum_le_sum (fun j _ => (f j).le_card_inter_finset d)

theorem after_trim {l w a r : ℕ} (h : 2*((l-a)+r) < l+1+w)
    (d : w ≤ l+1) : r ≤ a := by omega

theorem scaled_miss {l w a r : ℕ} (u : 2*a ≤ l)
    (h : 2*((l-a)+r) < l+1+w) (d : w ≤ l) : r*l ≤ a*w := by
  have g : 2*r+l ≤ w+2*a := by omega
  have v := Nat.mul_le_mul_left l g
  have hh : 2*a*(l-w) ≤ l*(l-w) := Nat.mul_le_mul_right _ u
  have hw : l-w+w=l := Nat.sub_add_cancel d
  have aux := congrArg (fun j => 2*a*j) hw
  have aux' := congrArg (fun j => l*j) hw
  linarith only [v,hh,aux,aux']

#print axioms sliced_harris
#print axioms after_trim
#print axioms scaled_miss
end Frankl214
