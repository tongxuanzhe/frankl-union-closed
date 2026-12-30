import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


structure Law (A : Type*) [Fintype A] where
  w : A → ℝ
  nn : ∀ a, 0 ≤ w a
  one : ∑ a, w a = 1

namespace Law
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def av (d : Law A) (f : A → ℝ) := ∑ a, d.w a * f a

theorem const_av (d : Law A) (x : ℝ) : d.av (fun _ => x) = x := by
  rw [av,← sum_mul,d.one,one_mul]

theorem av_mono (d : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : d.av f ≤ d.av g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (d.nn a)

theorem av_mono' (d : Law A) {f g : A → ℝ} (h : ∀ a, 0 < d.w a → f a ≤ g a) :
    d.av f ≤ d.av g := by
  apply sum_le_sum; intro a _
  rcases (d.nn a).eq_or_lt with k|k
  · simp [← k]
  exact mul_le_mul_of_nonneg_left (h a k) k.le

theorem av_congr (d : Law A) {f g : A → ℝ} (h : ∀ a, f a=g a) : d.av f=d.av g :=
  congrArg d.av (funext h)

theorem av_congr' (d : Law A) {f g : A → ℝ} (h : ∀ a, 0 < d.w a → f a=g a) :
    d.av f=d.av g :=
  le_antisymm (d.av_mono' fun a ha => (h a ha).le)
    (d.av_mono' fun a ha => (h a ha).ge)

theorem av_nn (d : Law A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ d.av f :=
  sum_nonneg fun a _ => mul_nonneg (d.nn a) (h a)

theorem av_le (d : Law A) {f : A → ℝ} {x : ℝ} (h : ∀ a, f a ≤ x) : d.av f ≤ x :=
  (d.av_mono h).trans_eq (d.const_av x)

theorem av_add (d : Law A) (f g : A → ℝ) :
    d.av (fun a => f a + g a) = d.av f + d.av g := by simp only [av,mul_add,sum_add_distrib]

theorem av_sub (d : Law A) (f g : A → ℝ) :
    d.av (fun a => f a - g a) = d.av f - d.av g := by simp only [av,mul_sub,sum_sub_distrib]

theorem av_mul (d : Law A) (x : ℝ) (f : A → ℝ) :
    d.av (fun a => x * f a) = x * d.av f := by
  simp only [av,Finset.mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem av_right (d : Law A) (f : A → ℝ) (x : ℝ) :
    d.av (fun a => f a * x) = d.av f * x := by simp only [av,← mul_assoc,Finset.sum_mul]

theorem av_flip (d : Law A) (e : Law B) (f : A → B → ℝ) :
    d.av (fun a => e.av (f a)) = e.av (fun b => d.av (fun a => f a b)) := by
  simp only [av,Finset.mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

omit [Fintype C] in
theorem av_sum (d : Law A) (s : Finset C) (f : A → C → ℝ) :
    d.av (fun a => ∑ c ∈ s, f a c) = ∑ c ∈ s, d.av (fun a => f a c) := by
  simp only [av,Finset.mul_sum]; rw [sum_comm]

theorem av_sq (d : Law A) (f : A → ℝ) : d.av f ^ 2 ≤ d.av (fun a => (f a)^2) := by
  have h : d.av (fun a => 2 * d.av f * f a - d.av f ^ 2) ≤ d.av (fun a => (f a)^2) :=
    d.av_mono fun a => by nlinarith [sq_nonneg (f a - d.av f)]
  rw [av_sub,av_mul,const_av] at h; nlinarith

def point [DecidableEq A] (x : A) : Law A where
  w := fun a => if x=a then 1 else 0
  nn a := by split <;> simp
  one := by simp

@[simp] theorem point_av [DecidableEq A] (x : A) (f : A → ℝ) :
    (point x).av f=f x := by simp [av,point]

def bind (d : Law A) (k : A → Law B) : Law B where
  w := fun b => d.av fun a => (k a).w b
  nn b := d.av_nn fun a => (k a).nn b
  one := by
    rw [← av_sum]; simp only [Law.one, const_av]

theorem bind_av (d : Law A) (k : A → Law B) (f : B → ℝ) :
    (d.bind k).av f=d.av (fun a => (k a).av f) := by
  simp only [av,bind,Finset.sum_mul,Finset.mul_sum, mul_assoc]
  rw [sum_comm]

def push [DecidableEq B] (d : Law A) (v : A → B) : Law B := d.bind fun a => point (v a)

theorem push_av [DecidableEq B] (d : Law A) (v : A → B) (f : B → ℝ) :
    (d.push v).av f=d.av (fun a => f (v a)) := by simp [push,bind_av]

theorem push_w [DecidableEq B] (d : Law A) (v : A → B) (b : B) :
    (d.push v).w b=d.av (fun a => if v a=b then 1 else 0) := rfl

theorem push_id [DecidableEq A] (d : Law A) : d.push id=d := by
  have h : (d.push id).w=d.w := by ext a; simp [push_w,av]
  generalize d.push id = e at *
  cases e; cases d; cases h; rfl
#print axioms point_av
#print axioms const_av
#print axioms av_mono'
#print axioms av_mono
#print axioms av_congr'
#print axioms av_congr
#print axioms av_nn
#print axioms av_le
#print axioms av_add
#print axioms av_sub
#print axioms av_mul
#print axioms av_right
#print axioms av_flip
#print axioms av_sum
#print axioms av_sq
#print axioms bind_av
#print axioms push_av
#print axioms push_w
#print axioms push_id
end Law
end Frankl204
