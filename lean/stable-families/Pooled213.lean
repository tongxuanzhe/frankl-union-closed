import Mean213
import Ratio213
import Pair213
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

theorem pool_pays {A : Finset I} {x : I → ℝ} {b : I} {m : ℝ}
    (form : (A = {b} ∧ m = x b) ∨
      (b ∈ A ∧ ∃ j ∈ A, b ≠ j ∧ x j ≤ x b))
    (hx : ∀ i ∈ A, 0 ≤ x i)
    (hm : 0 < m) (hi : m ≤ 1/2)
    (mass : (∑ i ∈ A, x i) = A.card*m) (atmost : (A.card:ℝ)*m ≤ 1) :
    -log (1-m) ≤ (∑ i ∈ A, hlog (x i)) - (A.card:ℝ)*hlog m +
      2*x b*log 2 := by
  rcases form with ⟨rfl,rfl⟩|⟨hb,j,hj,ne,h⟩
  · simpa using singleton_cost hm.le hi
  · exact pair_cost hb hj ne hx h hm (by linarith) rfl mass atmost

theorem price_kernel {V A : Finset I} {x u : I → ℝ} {b : I}
    {p q r m : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p+q=1)
    (hr : 0 < r) (hr' : r ≤ 1) (hm : 0 < m) (hi : m ≤ 1/2)
    (hx : ∀ i ∈ V, 0 ≤ x i) (hu : ∀ i ∈ V, 0 < u i)
    (nx : (∑ i ∈ V, x i) = 1) (nu : (∑ i ∈ V, u i) = 1)
    (sub : A ⊆ V) (mass : (∑ i ∈ A, x i) = A.card*m)
    (form : (A = {b} ∧ m = x b) ∨
      (b ∈ A ∧ ∃ j ∈ A, b ≠ j ∧ x j ≤ x b))
    (lev : ∀ t : ℝ, 0 ≤ t → (∑ i ∈ V with t < u i, (x i-m)) ≤ 0)
    (level : ∀ t : ℝ, (∑ i ∈ A with t < log (u i), (x i-m)) ≤ 0) :
    -p*(∑ i ∈ V, hlog (x i)) + entropy2 p q - 2*p*x b*log 2 ≤
      -(∑ i ∈ V, x i*(p*log (r*u i) + q*log (1-r+r*u i))) := by
  have le := sum_le_sum_of_subset_of_nonneg (f := x) sub (fun i hi _ => hx i hi)
  rw [mass,nx] at le
  have h1 := pool_pays form (fun i hi => hx _ (sub hi)) hm hi mass le
  have h2 := ratio_total sub hm hu hx nx nu mass level
  have h3 := log_mean hr hr' hm hx hu nx lev nu
  have h4 := two_log_cost hp hq e hm (by linarith) hr hr'
  have ex : (∑ i ∈ V, x i*(p*log (r*u i) + q*log (1-r+r*u i))) =
      p * log r + p * (∑ i ∈ V, x i * log (u i)) +
        q*(∑ i ∈ V, x i * log (1-r+r*u i)) := by
    conv_rhs =>
      lhs
      lhs
      rw [← one_mul (p*log r),←nx,sum_mul]
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [log_mul hr.ne' (hu _ hi).ne']
    ring
  rw [ex]
  rw [sum_sub_distrib] at h2
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le,mul_le_mul_of_nonneg_left h2 hp.le,
    mul_le_mul_of_nonneg_left h3 hq.le,h4]

#print axioms pool_pays
#print axioms price_kernel
end Frankl213
