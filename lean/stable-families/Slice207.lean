import Priority207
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

def sectionAt (i : I) (A D : Finset (Finset I)) :=
  D ⊆ A ∧ ∀ x ∈ D, ∀ z ∈ A, (z ∈ D ↔ (i ∈ z ↔ i ∈ x))

lemma high_section (A : Finset (Finset I)) (i : I) :
    sectionAt i A (A.filter (fun x => i ∈ x)) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro x hx z hz
  simp [hz,(mem_filter.mp hx).2]

lemma low_section (A : Finset (Finset I)) (i : I) :
    sectionAt i A (A.filter (fun x => i ∉ x)) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro x hx z hz
  simp [hz,(mem_filter.mp hx).2]

lemma ic_section (ha : IC A) (hd : sectionAt i A D) : IC D := by
  intro x hx z hz
  apply (hd.2 x hx _ (ha x (hd.1 hx) z (hd.1 hz))).mpr
  have he := (hd.2 x hx z (hd.1 hz)).mp hz
  simp [he]

lemma lift_gen {x k : Finset I} (ha : IC A) (hd : sectionAt i A D)
    (hx : x ∈ D) (hg : Gen D x k) : Gen A x (insert i k) := by
  intro z hz h
  have hv := ha x (hd.1 hx) z hz
  have ht : i ∈ x ∩ z ↔ i ∈ x :=
    ⟨fun he => (mem_inter.mp he).1,fun he => mem_inter.mpr
      ⟨he,h (mem_inter.mpr ⟨he,mem_insert_self _ _⟩)⟩⟩
  refine (hg (x ∩ z) ((hd.2 x hx _ hv).mpr ht) ?_).trans inter_subset_right
  intro j hj
  obtain ⟨h1,h2⟩ := mem_inter.mp hj
  exact mem_inter.mpr ⟨h1,h (mem_inter.mpr ⟨h1,mem_insert_of_mem h2⟩)⟩

lemma cut_gen {x k : Finset I} (hd : sectionAt i A D)
    (hx : x ∈ D) (hg : Gen A x k) : Gen D x (k.erase i) := by
  intro z hz h
  apply hg z (hd.1 hz)
  intro j hj
  obtain ⟨h1,h2⟩ := mem_inter.mp hj
  by_cases he : j = i
  · subst j
    exact ((hd.2 x hx z (hd.1 hz)).mp hz).mpr h1
  · exact h (mem_inter.mpr ⟨h1,mem_erase.mpr ⟨he,h2⟩⟩)

theorem cut_codes (hi : i ∉ s) (hu : uniqueCost s u) (ha : IC A)
    (hd : sectionAt i A D) (hb : choices (insert i s) (cheap i u) A B) :
    choices s u D (fun x => (B x).erase i) := by
  intro x hx
  have h := hb x (hd.1 hx)
  have hg : Gen A x (B x) := by simpa using h.2.1
  have hx' := rem_subset h.1
  refine ⟨hx',by simpa using cut_gen hd hx hg,?_⟩
  intro k hk hk'
  have hg' := lift_gen ha hd hx (show Gen D x k by simpa using hk')
  have hc := opt_min h (insert_subset_insert i hk)
    (show Gen A x (∅ ∪ insert i k) by simpa using hg')
  have hin : i ∉ k := fun hm => hi (hk hm)
  rw [cost_form, cost_form, erase_insert hin, ite_eq_left (mem_insert_self _ _)] at hc
  have hle : cost u ((B x).erase i) ≤ cost u k := by split_ifs at hc <;> omega
  exact hle.eq_or_lt.imp (fun he => hu k hk _ hx' he.symm) id

#print axioms high_section
#print axioms low_section
#print axioms ic_section
#print axioms lift_gen
#print axioms cut_gen
#print axioms cut_codes
end Frankl207
