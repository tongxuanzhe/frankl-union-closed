import Crown213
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

theorem many_active {V : Finset I} {x u : I → ℝ} {b : I}
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (e : p+q=1)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ∀ i ∈ V, 0 ≤ x i) (hu : ∀ i ∈ V, 0 < u i)
    (nx : (∑ i ∈ V, x i) = 1) (nu : (∑ i ∈ V, u i) = 1)
    (hb : b ∈ V) (hi : x b ≤ 1/2)
    (top : ∀ i ∈ V, u i ≤ u b)
    (pair : ∀ i ∈ V, i ≠ b → ∃ j ∈ V, b ≠ j ∧ u i ≤ u j ∧ x j ≤ x b) :
    -p*(∑ i ∈ V, hlog (x i)) + entropy2 p q - 2*p*x b*log 2 ≤
      -(∑ i ∈ V, x i*(p*log (r*u i) + q*log (1-r+r*u i))) := by
  obtain ⟨A,m,ne,sub,hm,mass,maximal⟩ := price_peak (u := u) hb nx
  obtain ⟨lim,form⟩ := peak_pair hb hi hx nx top pair ne sub hm mass
  refine price_kernel hp hq e hr hr' hm lim hx hu nx nu sub.1 mass form ?_ ?_
  · have all : upperSlice V u V := ⟨Subset.refl _,fun _ _ _ hj _ => hj⟩
    exact fun t _ => maximal _ (price_upper all (w := u) (fun _ _ _ _ eq => eq) t)
  · exact fun t => maximal _ (price_upper sub (w := fun i => log (u i))
      (fun i hi _ _ eq => log_le_log (hu i hi) eq) t)

theorem table_sum {D : Finset I} {f g v w : I → ℝ}
    (hf : ∀ i ∈ D, f i ≤ g i) (hv : ∀ i ∈ D, v i ≤ w i) :
    (∑ i ∈ D, f i*w i) + (∑ i ∈ D, g i*v i) ≤
    (∑ i ∈ D, g i*w i) + (∑ i ∈ D, f i*v i) := by
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun i hi => by
    linarith only [mul_nonneg (sub_nonneg.mpr (hf _ hi)) (sub_nonneg.mpr (hv _ hi))]

#print axioms many_active
#print axioms table_sum
end Frankl213
