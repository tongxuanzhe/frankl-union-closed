import Lower207
import Slice207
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

variable {u : I → ℕ} {i : I} {B : Finset I → Finset I}
variable {D : Finset (Finset I)}

/-- Excess of the cost of a compulsory code position over the charge on omitted columns. -/
def excess (A : Finset (Finset I)) (p : I → ℝ) (w : Finset I → ℝ)
    (B : Finset I → Finset I) (i : I) :=
  gap (p i) * hit A w B i - bcost (p i) * miss A w i

lemma section_bal (hs : balance (insert i s) A p w) (hd : sectionAt i A D) :
    balance s D p w := by
  intro x hx z hz h j hj
  exact hs x (hd.1 hx) z (hd.1 hz) h j (mem_insert_of_mem hj)

lemma erase_hit {j : I} (hne : i ≠ j) :
    hit A w (fun x => (B x).erase i) j = hit A w B j := by
  simp [hit,hne.symm]

lemma sum_excess_cut (i : I) {j : I} (hj : j ≠ i) :
    excess (A.filter (fun x => i ∈ x)) p w (fun x => (B x).erase i) j +
    excess (A.filter (fun x => i ∉ x)) p w (fun x => (B x).erase i) j =
    excess A p w B j := by
  unfold excess
  rw [erase_hit hj.symm, erase_hit hj.symm, sub_add_sub_comm, ← mul_add, ← mul_add,
    hit_split (fun x => i ∈ x), miss_split (fun x => i ∈ x)]

def boundAt (s : Finset I) (u : I → ℕ) (p : I → ℝ) : Prop :=
  ∀ (A : Finset (Finset I)) (w : Finset I → ℝ) (B : Finset I → Finset I) (c : ℝ),
  IC A → choices s u A B → balance s A p w → (∀ x ∈ A, 0 < w x) →
  (∀ j ∈ s, c ≤ ratio (p j)) →
  (∑ j ∈ s, (ratio (p j) - c) * excess A p w B j) ≤ 0

lemma boundStep (hi : i ∉ s) (hu : uniqueCost s u) (ha : IC A)
    (hb : choices (insert i s) (cheap i u) A B)
    (hr : balance (insert i s) A p w) (hw : ∀ x ∈ A, 0 < w x)
    (hm : ∀ j ∈ s, ratio (p i) ≤ ratio (p j)) (h : boundAt s u p) :
    (∑ j ∈ insert i s, (ratio (p j) - ratio (p i)) * excess A p w B j) ≤ 0 := by
  have step : ∀ D, sectionAt i A D →
      (∑ j ∈ s, (ratio (p j) - ratio (p i)) *
        excess D p w (fun x => (B x).erase i) j) ≤ 0 := by
    intro D hd
    exact h D w _ _ (ic_section ha hd) (cut_codes hi hu ha hd hb)
      (section_bal hr hd) (fun x hx => hw x (hd.1 hx)) hm
  have ht := add_nonpos (step _ (high_section A i)) (step _ (low_section A i))
  rw [sum_insert hi,sub_self,zero_mul,zero_add]
  rw [← sum_add_distrib] at ht
  refine le_trans (le_of_eq ?_) ht
  refine sum_congr rfl ?_
  intro j hj
  have hn : j ≠ i := by rintro rfl; exact hi hj
  rw [← mul_add, sum_excess_cut i hn]

#print axioms section_bal
#print axioms erase_hit
#print axioms sum_excess_cut
#print axioms boundStep
end Frankl207
