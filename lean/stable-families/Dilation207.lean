import Adjoin207
noncomputable section
open Finset
namespace Frankl207
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
variable {s y : Finset I} {A : Finset (Finset I)} {p : I → ℝ} {w : Finset I → ℝ}

variable {x z b d y : Finset I} {a : I → ℝ} {i : I} {f g : Finset I → ℝ}

variable {r : I → ℝ} {u : ℝ}

theorem open_slope (hc : IC A) (hs : ∀ x ∈ A, x ⊆ s) (h : A.Nonempty) (hr : ∀ i, 0 < r i) (hu : 0 < u) :
    partZ s A r u * log (partZ s A r u) ≤ u * partSlope s A r u := by
  refine (partition_positive hc hs h (act_pos hr hu)).trans_eq ?_
  unfold partSlope
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [charge,show 1 + act r u i = exp (r i * u) by unfold act; ring,log_exp]
  ring

lemma open_deriv (h : A.Nonempty) (hr : ∀ i, 0 < r i) (hu : 0 < u) :
    HasDerivAt (pressure s A r)
      (((partSlope s A r u / partZ s A r u) * u - log (partZ s A r u) * 1) /
      u ^ 2) u := by
  have hd := part_deriv A (s:=s) (r:=r) (u:=u) (fun i _ => act_pos hr hu i)
  exact ((hd.log (partZ_pos h s r u).ne').div (hasDerivAt_id' u) hu.ne')

theorem open_pressure (hc : IC A) (hs : ∀ x ∈ A, x ⊆ s) (h : A.Nonempty) (hr : ∀ i, 0 < r i) :
    MonotoneOn (pressure s A r) (Set.Ioi 0) := by
  have hd := fun t (ht : t ∈ Set.Ioi (0:ℝ)) => open_deriv (s:=s) h hr (u:=t) ht
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht1 : 0 < t := interior_subset ht
    rw [(hd t ht1).deriv,mul_one]
    apply div_nonneg _ (sq_nonneg t)
    apply sub_nonneg.mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ (partZ_pos h _ _ _),mul_comm (log _),mul_comm _ t]
    exact open_slope hc hs h hr ht1

theorem power_positive (hc : IC A) (hs : ∀ x ∈ A, x ⊆ s) (h : A.Nonempty) (hr : ∀ i, 0 < r i) (hu : 1 ≤ u) :
    u * log (partZ s A r 1) ≤ log (partZ s A r u) := by
  have ht := lt_of_lt_of_le zero_lt_one hu
  have hm := open_pressure hc hs h hr (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr ht) hu
  unfold pressure at hm
  rw [div_one,le_div_iff₀ ht,mul_comm] at hm
  exact hm


def accept (s : Finset I) (A : Finset (Finset I)) (r : I → ℝ) (t : ℝ) :=
  partZ s A r t / fullSum s (act r t)

theorem full_log (s : Finset I) (hr : ∀ i, 0 < r i) (hu : 0 < u) :
    log (fullSum s (act r u)) = (∑ i ∈ s, r i) * u := by
  rw [full_prod (act_pos hr hu),log_prod (fun i _ => by linarith [act_pos hr hu i]),sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [show 1 + act r u i = exp (r i * u) by unfold act; ring,log_exp]

theorem acceptance_power (hc : IC A) (hs : ∀ x ∈ A, x ⊆ s) (h : A.Nonempty)
    (hr : ∀ i, 0 < r i) (hu : 1 ≤ u) :
    exp (log (accept s A r 1) * u) ≤ accept s A r u := by
  have ht := lt_of_lt_of_le zero_lt_one hu
  have hp : 0 < accept s A r u := div_pos (partZ_pos h s r u) (full_pos _ _)
  conv_rhs => rw [← exp_log hp]
  rw [exp_le_exp,accept,accept,log_div (partZ_pos h _ _ _).ne' (full_pos _ _).ne',
    log_div (partZ_pos h _ _ _).ne' (full_pos _ _).ne',full_log s hr zero_lt_one, full_log s hr ht]
  linarith only [power_positive hc hs h hr hu]

#print axioms open_slope
#print axioms open_deriv
#print axioms open_pressure
#print axioms power_positive
#print axioms full_log
#print axioms acceptance_power
end Frankl207
