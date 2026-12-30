import Few213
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

theorem dual_local {V : Finset I} {x u : I → ℝ} {b : I}
    {p q r : ℝ} (hp : 0 < p) (ord : p ≤ q) (e : p+q=1)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ∀ i ∈ V, 0 ≤ x i) (hu : ∀ i ∈ V, 0 < u i)
    (nx : (∑ i ∈ V, x i) = 1) (nu : (∑ i ∈ V, u i) = 1)
    (hb : b ∈ V) (lo : x b < 1)
    (top : ∀ i ∈ V, u i ≤ u b)
    (pair : ∀ i ∈ V, i ≠ b → ∃ j ∈ V, b ≠ j ∧ u i ≤ u j ∧ x j ≤ x b) :
    -p*(∑ i ∈ V, hlog (x i)) + (1-x b)*entropy2 p q +
      min (x b) (1-x b)*(entropy2 p q-2*p*log 2) ≤
      -(∑ i ∈ V, x i*(p*log (r*u i) + q*log (1-r+r*u i))) := by
  rcases le_total (x b) (1/2) with hi|hi
  · rw [min_eq_left (by linarith : x b ≤ 1-x b)]
    linarith only [many_active hp (hp.trans_le ord) e hr hr' hx hu nx nu hb hi top pair]
  · rw [min_eq_right (by linarith : 1-x b ≤ x b)]
    have sum : (∑ i ∈ V, r*u i) = r := by rw [←mul_sum,nu,mul_one]
    have h := few_active (u := fun i => r*u i) hp ord e hr' hx
      (fun i hi => mul_pos hr (hu i hi)) nx sum hb hi lo
    linarith only [h]

theorem budget {e f v g t q w : ℝ} (eq : w = e-v) :
    e*q + f*(t-v/2) + (f-2*q)*(g+v/2) =
    w*q + f*t + (f-2*q)*g := by rw [eq]; ring

theorem cap_max {a b c d : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ b) (c0 : 0 ≤ c)
    (cd : c ≤ d) :
    a*d + b*c ≤ b*d + a*c ∧ a*d ≤ b*d ∧ b*c ≤ b*d := by
  have h1 := mul_le_mul_of_nonneg_right a1 (c0.trans cd)
  have h2 := mul_le_mul_of_nonneg_left cd (a0.trans a1)
  exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr cd)],h1,h2⟩

#print axioms dual_local
#print axioms budget
#print axioms cap_max
end Frankl213
