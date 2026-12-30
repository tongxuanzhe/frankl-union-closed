import Ordered207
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

lemma rate_charge {t m r : ℝ} (h : good t) :
    bcost t * m + tcost t * r =
      rate t * m + (ratio t - 0) * (gap t * r - bcost t * m) := by
  have he := congrArg (fun v => v * r) (ratio_gap h)
  unfold rate
  change ratio t * gap t * r = tcost t * r at he
  linarith only [he]

/-- Entropy bound on a meet table with arbitrary weights satisfying the pairwise ratios. -/
theorem weighted_reimer (ha : IC A) (hs : spans s A)
    (hp : ∀ i ∈ s, good (p i)) (hw : ∀ x ∈ A, 0 < w x)
    (hr : balance s A p w) :
    entropyMass A w ≤ ∑ i ∈ s, rate (p i) * miss A w i := by
  obtain ⟨u,hu,h⟩ := ordered s hp
  obtain ⟨B,hB⟩ := choose_codes hu hs
  have hv := h A w B 0 ha hB hr hw (fun i hi => (ratio_pos (hp i hi)).le)
  refine (upper hB hp hw).trans ?_
  calc
    _ = (∑ i ∈ s, rate (p i) * miss A w i) +
        ∑ i ∈ s, (ratio (p i) - 0) * excess A p w B i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i hi => rate_charge (hp i hi))
    _ ≤ _ := by linarith only [hv]

theorem explicit_reimer (ha : IC A) (hs : ∀ x ∈ A, x ⊆ s)
    (hp : ∀ i ∈ s, 0 < p i ∧ p i < 1) (hw : ∀ x ∈ A, 0 < w x)
    (hr : ∀ x ∈ A, ∀ z ∈ A, z ⊆ x → ∀ i ∈ s, i ∈ x → i ∉ z →
      p i * w x ≤ (1-p i) * w z) :
    (∑ x ∈ A, w x) * log (∑ x ∈ A, w x) - ∑ x ∈ A, w x * log (w x) ≤
      ∑ i ∈ s, (-log (p i) + (1-p i) / p i * (-log (1-p i))) *
        ∑ x ∈ A with i ∉ x, w x := by
  have h := weighted_reimer ha (fun x hx => gen_top A (hs x hx)) hp hw hr
  refine h.trans_eq ?_
  exact sum_congr rfl (fun i hi => by rw [rate_form (hp i hi)]; rfl)

#print axioms rate_charge
#print axioms weighted_reimer
#print axioms explicit_reimer
end Frankl207
