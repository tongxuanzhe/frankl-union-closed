import Weights208
import Sharp208
noncomputable section
open Finset
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {u v x y z : Finset I} {a b t : Fin 3 → Finset I} {i j : Fin 3} {k l : ℕ}

variable {D E : Finset (Finset I)} {w : I → ℝ} {c : ℝ}

variable {A B : Finset (Finset I)} {d : I} {r : Finset I} {f g : I → ℝ}

lemma invoice_row (v : Finset I) (E : Finset (Finset I)) (f : I → ℝ) :
    invoice v E f = ∑ x ∈ E, ∑ d ∈ v ∩ x, f d := by
  unfold invoice
  calc
    _ = ∑ d ∈ v, ∑ x ∈ E, if d ∈ x then f d else 0 := by
      refine sum_congr rfl ?_
      intro d hd
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun x _ => sum_ite_mem v x f)

lemma sum_quot (u : Finset I) (f : I → ℝ) (a : ℝ) :
    ∑ d ∈ u, f d / a = (∑ d ∈ u, f d) / a := by
  simp only [div_eq_mul_inv,sum_mul]

lemma allocation (hD : D.Nonempty) (hi : ∀ x ∈ D, x ⊆ v) :
    ∃ w : I → ℝ, budget v D w ∧
      ∀ r, ∑ d ∈ v ∩ r, w d ≤ log (traceOf D r).card := by
  have he : reads v D := by
    intro x y hx hy h
    rwa [inter_eq_left.mpr (hi x hx),inter_eq_left.mpr (hi y hy)] at h
  obtain ⟨f,hf,h0,h1⟩ := allowance_exists he hD
  have hc : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr hD
  refine ⟨fun d => f d / D.card,⟨fun d hd => div_nonneg (hf d hd) hc.le,?_⟩,?_⟩
  · rw [sum_quot,h0,mul_comm]
    exact mul_div_cancel_right₀ _ hc.ne'
  intro r
  rw [sum_quot,div_le_iff₀ hc,mul_comm]
  exact h1 r

theorem trace_lower (hi : intersectionTable D) (hl : lower D E) (hr : r ∈ E) :
    traceOf D r ⊆ E := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hl.2 hr (hi hy (hl.1 hr)) inter_subset_right

theorem best_upper : uniformClaim 1 := by
  intro I h v D hv
  have hD : D.Nonempty := ⟨∅,hv.2.2.1⟩
  obtain ⟨w,hw,hw'⟩ := allocation hD hv.2.1
  refine ⟨w,hw,?_⟩
  intro E _ he
  unfold passes
  rw [invoice_row,one_mul]
  calc
    _ ≤ ∑ _ ∈ E, log E.card := by
      refine sum_le_sum ?_
      intro x hx
      refine (hw' x).trans (log_le_log ?_ ?_)
      · exact_mod_cast card_pos.mpr (hD.image _)
      · exact_mod_cast card_le_card (trace_lower hv.2.2.2.2 he hx)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem profile_characterization (hc : 0 ≤ c) : uniformClaim c ↔ 1 ≤ c := by
  refine ⟨fun h => best_lower h hc,?_⟩
  intro h I _ v D hD
  obtain ⟨w,hw,hw'⟩ := best_upper I v D hD
  refine ⟨w,hw,?_⟩
  intro E hn hi
  refine (hw' E hn hi).trans ?_
  have h1 : (1:ℝ) ≤ E.card := by exact_mod_cast card_pos.mpr hn
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
    (log_nonneg h1)

#print axioms invoice_row
#print axioms allocation
#print axioms trace_lower
#print axioms best_upper
#print axioms profile_characterization
end Frankl208
