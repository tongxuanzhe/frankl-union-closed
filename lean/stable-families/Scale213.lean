import Vector213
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

theorem scale_terms (R : Finset I) (r : I → ℝ) (l : ℝ) :
    (∑ i ∈ R, hlog (l*r i)) =
    (∑ i ∈ R, r i)*hlog l + l*(∑ i ∈ R, hlog (r i)) := by
  simp only [hlog_mul,sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

theorem scale_identity {R : Finset I} {N : Finset J} {r : I → ℝ} {u : J → ℝ}
    {p q a t l : ℝ} (e : p+q=1) (tot : t = ∑ i ∈ N, u i)
    (norm : l*(R.card+t) = 1)
    (mass : a + (∑ i ∈ R, r i) + p*t = R.card + t) :
    -(hlog q + (∑ _i ∈ R, hlog (p*l)) + (∑ i ∈ N, hlog (p*l*u i))) +
       p * (hlog (l*a) + (∑ i ∈ R, hlog (l*r i)) + (∑ i ∈ N, hlog (p*l*u i))) -
       entropy2 p q * (1-l*a) =
    l * (account p q a + p * (∑ i ∈ R, loss (r i)) + p * loss p * t -
      p*q*(∑ i ∈ N, hlog (u i))) := by
  rw [scale_terms N u,scale_terms R r,←tot,sum_const,nsmul_eq_mul,
    hlog_mul p l,hlog_mul l a]
  unfold account entropy2 loss
  rw [sum_add_distrib, sum_sub_distrib, sum_const,nsmul_eq_mul,mul_one]
  linear_combination
    p * (hlog l + l) * mass - (hlog p) * norm +
      p*l*(∑ i ∈ N, hlog (u i)) * e

theorem scaled_bound {R : Finset I} {N : Finset J} {r : I → ℝ} {u : J → ℝ}
    {p q a t l : ℝ} {j : I} (hp : 0 < p) (e : p+q=1) (ord : p ≤ q)
    (hj : j ∈ R) (hr : ∀ i ∈ R, 0 ≤ r i)
    (hu : ∀ i ∈ N, 0 ≤ u i) (hu' : ∀ i ∈ N, u i ≤ 1)
    (tot : t = ∑ i ∈ N, u i) (caps : ∀ i ∈ R, p*r i ≤ a)
    (cap : p*r j ≤ q*a+p*p*t) (hl : 0 ≤ l) (norm : l*(R.card+t) = 1)
    (mass : a + (∑ i ∈ R, r i) + p*t = R.card + t) :
    p * (-(hlog (l*a) + (∑ i ∈ R, hlog (l*r i)) + (∑ i ∈ N, hlog (p*l*u i)))) +
       entropy2 p q * (1-l*a) ≤
    -(hlog q + (∑ _i ∈ R, hlog (p*l)) + (∑ i ∈ N, hlog (p*l*u i))) := by
  have b := mul_nonneg hl (vector_bound hp e ord hj hr hu hu' tot caps cap mass)
  rw [←scale_identity e tot norm mass] at b
  linarith only [b]

#print axioms scale_terms
#print axioms scale_identity
#print axioms scaled_bound
end Frankl213
