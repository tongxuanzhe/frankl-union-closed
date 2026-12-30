import Delete207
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

variable {B : Finset I → Finset I} {i : I}

lemma miss_split (P : Finset I → Prop) [DecidablePred P] (i : I) :
    miss (A.filter P) w i + miss (A.filter fun x => ¬P x) w i = miss A w i := by
  unfold miss
  simp only [sum_filter (fun x : Finset I => i ∉ x)]
  apply sum_filter_add_sum_filter_not

lemma hit_split (P : Finset I → Prop) [DecidablePred P] (i : I) :
    hit (A.filter P) w B i + hit (A.filter fun x => ¬P x) w B i = hit A w B i := by
  unfold hit
  simp only [sum_filter (fun x : Finset I => i ∈ B x)]
  apply sum_filter_add_sum_filter_not

lemma empty_code (hB : decodes ∅ A B) (w : Finset I → ℝ) :
    entropyMass A w = 0 := by
  rcases A.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h,entropyMass]
  have he : A = {x} := by
    ext z
    rw [mem_singleton]
    exact ⟨fun hz => hB z hz x hx (by simp),fun e => e.symm ▸ hx⟩
  simp [he,entropyMass]

theorem code_entropy (hB : decodes s A B) (hE : canErase s A p w B)
    (hp : ∀ i ∈ s, good (p i)) (hw : ∀ x ∈ A, 0 ≤ w x) :
    (∑ i ∈ s, fee (p i) * hit A w B i) ≤ entropyMass A w := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [empty_code hB w]
  | @insert i s hi ih =>
    let U := A.filter (fun x => i ∈ B x)
    let D := A.filter (fun x => i ∉ B x)
    have hp' := hp i (mem_insert_self _ _)
    have hp0 : ∀ j ∈ s, good (p j) := fun j hj => hp j (mem_insert_of_mem hj)
    have hh := split_codes hi hB hE (fun x => i ∈ B x)
      (fun _ _ h => h) (fun _ _ h1 h2 => iff_of_true h1 h2)
    have hl := split_codes hi hB hE (fun x => i ∉ B x)
      (fun _ _ h => not_congr h) (fun _ _ h1 h2 => iff_of_false h1 h2)
    have hu := ih hh.1 hh.2 hp0 (fun x hx => hw x (mem_filter.mp hx).1)
    have hd := ih hl.1 hl.2 hp0 (fun x hx => hw x (mem_filter.mp hx).1)
    have hb := binary_lower hp'
      (sum_nonneg (fun x hx => hw x (mem_filter.mp hx).1) : 0 ≤ ∑ x ∈ D, w x)
      (sum_nonneg (fun x hx => hw x (mem_filter.mp hx).1) : 0 ≤ ∑ x ∈ U, w x)
      (erase_total hB hE (mem_insert_self _ _) hp' hw)
    have h0 : (∑ x ∈ D, w x) + (∑ x ∈ U, w x) = ∑ x ∈ A, w x := by
      rw [add_comm]
      exact sum_filter_add_sum_filter_not A _ _
    have h1 : (∑ x ∈ U, w x * log (w x)) + (∑ x ∈ D, w x * log (w x)) =
        ∑ x ∈ A, w x * log (w x) := sum_filter_add_sum_filter_not A _ _
    have he : (∑ j ∈ s, fee (p j) * hit A w B j) =
        (∑ j ∈ s, fee (p j) * hit U w B j) + ∑ j ∈ s, fee (p j) * hit D w B j := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j hj
      rw [← mul_add]
      exact congrArg _ (hit_split (fun x => i ∈ B x) j).symm
    rw [h0] at hb
    rw [sum_insert hi,he,show hit A w B i = ∑ x ∈ U, w x from rfl]
    unfold entropyMass at hu hd ⊢
    unfold D U at h1 hb ⊢
    linarith only [hu,hd,hb,h1]

#print axioms miss_split
#print axioms hit_split
#print axioms empty_code
#print axioms code_entropy
end Frankl207
