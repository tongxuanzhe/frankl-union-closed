import Abel211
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

lemma one_orientation (g : Finset I) (a e f q : I → ℝ) {A R : ℝ}
    (hk : A ≤ R)
    (hq : ∀ i ∈ g, 0 ≤ 2*q i ∧ 2*q i ≤ 1)
    (he : ∀ i ∈ g, 0 ≤ e i) (hf : ∀ i ∈ g, 2*q i ≤ f i)
    (hc : ∀ t : ℝ, (∑ i ∈ g with t < 2*q i, (a i - e i)) ≤ R-A) :
    A + 2*(∑ i ∈ g, a i*q i) ≤ R + ∑ i ∈ g, e i*f i := by
  have h := levels g (fun i => a i - e i) (fun i => 2*q i) (sub_nonneg.mpr hk) hq hc
  have h' : (∑ i ∈ g, (2*(a i*q i) - e i*f i)) ≤
      ∑ i ∈ g, (a i - e i)*(2*q i) := by
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (hf i hi) (he i hi)]
  rw [sum_sub_distrib,← mul_sum] at h'
  linarith only [h,h']

lemma ordinary_optional (a v q : ℝ) (ha : 2*q ≤ a) (hv : v ≤ 1) :
    a*((1+v)/2) + (1-v)*q ≤ a := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv)]

lemma common_optional (u v : ℝ) :
    (1-u)*((1+v)/2)+(1-v)*((1+u)/2) = 1-u*v := by ring

theorem product_bound (g P Q D : Finset I) (a a' p q u r : I → ℝ)
    {U V T T' M : ℝ}
    (ha : ∀ i ∈ Q, 2*p i ≤ a i) (hr : ∀ i ∈ Q, r i ≤ 1)
    (ha' : ∀ i ∈ P, 2*q i ≤ a' i) (hu : ∀ i ∈ P, u i ≤ 1)
    (hg : ∑ i ∈ Q, a i ≤ U) (hp : ∑ i ∈ P, a' i ≤ V)
    (h : (∑ i ∈ Q, a i) + 2*(∑ i ∈ g, a i*q i) ≤ U + T)
    (h' : (∑ i ∈ P, a' i) + 2*(∑ i ∈ g, a' i*p i) ≤ V + T')
    (h1 : U + V + T + ∑ i ∈ D, (1-u i*r i) ≤ M)
    (h2 : U + V + T' + ∑ i ∈ D, (1-u i*r i) ≤ M) :
    (∑ i ∈ g, (a i*q i + a' i*p i)) +
    (∑ i ∈ P, ((1-u i)*q i + a' i*((1+u i)/2))) +
    (∑ i ∈ Q, (a i*((1+r i)/2) + (1-r i)*p i)) +
    (∑ i ∈ D, ((1-u i)*((1+r i)/2)+(1-r i)*((1+u i)/2))) ≤ M := by
  have ht : ∑ i ∈ P, ((1-u i)*q i + a' i*((1+u i)/2)) ≤ ∑ i ∈ P, a' i := by
    refine sum_le_sum fun i hi => ?_
    rw [add_comm]
    exact ordinary_optional _ _ _ (ha' i hi) (hu i hi)
  have hs : ∑ i ∈ Q, (a i*((1+r i)/2) + (1-r i)*p i) ≤ ∑ i ∈ Q, a i :=
    sum_le_sum fun i hi => ordinary_optional _ _ _ (ha i hi) (hr i hi)
  simp_rw [common_optional]
  rw [sum_add_distrib]
  linarith only [ht,hs,h,h',hg,hp,h1,h2]

#print axioms one_orientation
#print axioms ordinary_optional
#print axioms common_optional
#print axioms product_bound
end Frankl211
