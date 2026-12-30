import Code214
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

def count {α : Type} [Fintype α] (b : α → Point → Bool) (x : Point) : ℕ :=
  ∑ a, (b a x).toNat

def reverseBits (I : Type) : (I → Bool) ≃ (I → Bool) where
  toFun f := fun i => !(f i)
  invFun f := fun i => !(f i)
  left_inv f := by simp
  right_inv f := by simp

theorem bool_count {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    2 * (∑ f : I → Bool, (f i).toNat) = 2 ^ (Fintype.card I) := by
  rw [two_mul]
  have e := (reverseBits I).sum_comp (fun f : I → Bool => (f i).toNat)
  conv_lhs => rhs; rw [← e]
  rw [← sum_add_distrib]
  have h (f : I → Bool) : (f i).toNat + ((reverseBits I f) i).toNat = 1 := by
    change (f i).toNat + (!(f i)).toNat = 1
    cases f i <;> rfl
  simp [h]

theorem c_count (x : C) : (∑ f : C → Bool, (f x).toNat) = 131072 := by
  have e := bool_count x
  norm_num [C] at e
  omega

theorem s_count (x : S) : (∑ f : S → Bool, (f x).toNat) = 512 := by
  have e := bool_count x
  norm_num [S] at e
  omega

theorem r_count (x : R × V) : (∑ f : R × V → Bool, (f x).toNat) = 524288 := by
  have e := bool_count x
  norm_num [R,V,Fintype.card_prod] at e
  omega

theorem v_count (x : V) : (∑ f : Word, (f x).toNat) = 16 := by
  have e := bool_count x
  norm_num [V] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e

theorem count_hc (x : C) : count hbit (.inl x) = 655361 := by
  simp only [count, Fintype.sum_sum_type, Fintype.sum_prod_type, hbit]
  simp [← mul_sum,c_count,R]

theorem count_hr (r : R) (z : Cell) : count hbit (.inr (r,z)) = 262145 := by
  have e : ∑ o : Option R, (selectH o r).toNat = 1 := by
    have t (o : Option R) :
        (selectH o r).toNat = if o = some r then 1 else 0 := by
      by_cases f : o = some r <;> simp [selectH,f]
    simp_rw [t]
    simp
  simp only [count, Fintype.sum_sum_type, Fintype.sum_prod_type, hbit,e]
  norm_num [Fintype.card_fun,C]

#print axioms bool_count
#print axioms c_count
#print axioms s_count
#print axioms r_count
#print axioms v_count
#print axioms count_hc
#print axioms count_hr
end Frankl214
