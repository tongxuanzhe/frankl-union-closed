import Base207
import Power207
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

lemma act_pos (hr : ∀ i, 0 < r i) (hu : 0 < u) (i : I) :
    0 < act r u i := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hr i) hu))

theorem all_slope (h : table s A) (hr : ∀ i, 0 < r i) (hu : 0 < u) :
    partZ s A r u * log (partZ s A r u) ≤ u * partSlope s A r u := by
  refine (all_partition h (act_pos hr hu)).trans_eq ?_
  unfold partSlope
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [charge,show 1 + act r u i = exp (r i * u) by unfold act; ring,log_exp]
  ring

lemma all_deriv (h : table s A) (hr : ∀ i, 0 < r i) (hu : 0 < u) :
    HasDerivAt (pressure s A r)
      (((partSlope s A r u / partZ s A r u) * u - log (partZ s A r u) * 1) /
      u ^ 2) u := by
  have hd := part_deriv A (s:=s) (r:=r) (u:=u) (fun i _ => act_pos hr hu i)
  exact ((hd.log (partZ_pos ⟨s,h.top⟩ s r u).ne').div (hasDerivAt_id' u) hu.ne')

theorem all_pressure (h : table s A) (hr : ∀ i, 0 < r i) :
    MonotoneOn (pressure s A r) (Set.Ioi 0) := by
  have hd := fun t (ht : t ∈ Set.Ioi (0:ℝ)) => all_deriv h hr (u:=t) ht
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht1 : 0 < t := interior_subset ht
    rw [(hd t ht1).deriv,mul_one]
    apply div_nonneg _ (sq_nonneg t)
    apply sub_nonneg.mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ (partZ_pos ⟨s,h.top⟩ _ _ _),mul_comm (log _),mul_comm _ t]
    exact all_slope h hr ht1

theorem positive_dilation (h : table s A) (hr : ∀ i, 0 < r i) (hu : 1 ≤ u) :
    u * log (partZ s A r 1) ≤ log (partZ s A r u) := by
  have ht := lt_of_lt_of_le zero_lt_one hu
  have hm := all_pressure h hr (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr ht) hu
  unfold pressure at hm
  rw [div_one,le_div_iff₀ ht,mul_comm] at hm
  exact hm

#print axioms act_pos
#print axioms all_slope
#print axioms all_deriv
#print axioms all_pressure
#print axioms positive_dilation
end Frankl207
