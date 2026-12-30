import Path207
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

variable {r : I → ℝ} {u : ℝ}

def pressure (s : Finset I) (A : Finset (Finset I)) (r : I → ℝ) (u : ℝ) :=
  log (partZ s A r u) / u

lemma partZ_pos (h : A.Nonempty) (s : Finset I) (r : I → ℝ) (u : ℝ) :
    0 < partZ s A r u := sum_pos (fun _ _ => exp_pos _) h

lemma pressure_deriv (h : A.Nonempty) (hr : ∀ i ∈ s, log 2 ≤ r i)
    (hu : 1 ≤ u) :
    HasDerivAt (pressure s A r)
      (((partSlope s A r u / partZ s A r u) * u - log (partZ s A r u) * 1) /
      u ^ 2) u := by
  have h1 := part_deriv A (s:=s) (r:=r) (u:=u)
    (fun i hi => lt_of_lt_of_le zero_lt_one (act_ge hr hu i hi))
  have h0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu).ne'
  exact ((h1.log (partZ_pos h s r u).ne').div (hasDerivAt_id' u) h0)

theorem pressure_mono (h : A.Nonempty) (hc : IC A) (hs : spans s A)
    (hr : ∀ i ∈ s, log 2 ≤ r i) :
    MonotoneOn (pressure s A r) (Set.Ici 1) := by
  have hd := fun t (ht : t ∈ Set.Ici (1:ℝ)) => pressure_deriv h hr (u:=t) ht
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht1 : 1 ≤ t := interior_subset ht
    rw [(hd t ht1).deriv,mul_one]
    apply div_nonneg _ (sq_nonneg t)
    apply sub_nonneg.mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ (partZ_pos h _ _ _),mul_comm (log _),mul_comm _ t]
    exact slope_control (act_ge hr ht1) hc hs

theorem weight_dilation (h : A.Nonempty) (hc : IC A) (hs : spans s A)
    (hr : ∀ i ∈ s, log 2 ≤ r i) (hu : 1 ≤ u) :
    u * log (partZ s A r 1) ≤ log (partZ s A r u) := by
  have hm := pressure_mono h hc hs hr (show (1:ℝ) ∈ Set.Ici 1 from Set.mem_Ici.mpr le_rfl)
    (show u ∈ Set.Ici 1 from hu) hu
  unfold pressure at hm
  rw [div_one,le_div_iff₀ (lt_of_lt_of_le zero_lt_one hu),mul_comm] at hm
  exact hm

theorem explicit_dilation (h : A.Nonempty) (hc : IC A) (hs : ∀ x ∈ A, x ⊆ s)
    (a : I → ℝ) (ha : ∀ i ∈ s, 1 ≤ a i) (hu : 1 ≤ u) :
    u * log (∑ x ∈ A, ∏ i ∈ s, if i ∉ x then a i else 1) ≤
      log (∑ x ∈ A, ∏ i ∈ s, if i ∉ x then exp (log (1+a i)*u) - 1 else 1) := by
  let v : I → ℝ := fun i => log (1+a i)
  have hv : ∀ i ∈ s, log 2 ≤ v i := by
    intro i hi
    exact log_le_log (by norm_num) (by linarith [ha i hi] : (2:ℝ) ≤ 1+a i)
  have h0 : ∀ t : ℝ, 1 ≤ t → partZ s A v t =
      ∑ x ∈ A, ∏ i ∈ s, if i ∉ x then act v t i else 1 := by
    intro t ht
    exact sum_congr rfl (fun x _ => tilt_prod
      (fun i hi => lt_of_lt_of_le zero_lt_one (act_ge hv ht i hi)) x)
  have h1 : partZ s A v 1 = ∑ x ∈ A, ∏ i ∈ s, if i ∉ x then a i else 1 := by
    rw [h0 1 le_rfl]
    refine sum_congr rfl ?_
    intro x hx
    refine prod_congr rfl ?_
    intro i hi
    simp [act,v,exp_log (by linarith [ha i hi] : 0 < 1+a i)]
  have hm := weight_dilation h hc (fun x hx => gen_top A (hs x hx)) hv hu
  rw [h1,h0 u hu] at hm
  exact hm

#print axioms partZ_pos
#print axioms pressure_deriv
#print axioms pressure_mono
#print axioms weight_dilation
#print axioms explicit_dilation
end Frankl207
