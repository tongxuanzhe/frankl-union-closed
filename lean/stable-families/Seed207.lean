import Product207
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

def minrow (A : Finset (Finset I)) (y x : Finset I) :=
  x ∈ A ∧ y ⊆ x ∧ ∀ z ∈ A, y ⊆ z → x ⊆ z

def close (A : Finset (Finset I)) (y : Finset I) :=
  if h : ∃ x, minrow A y x then Classical.choose h else ∅

lemma close_spec (hc : IC A) (hx : x ∈ A) (hy : y ⊆ x) :
    minrow A y (close A y) := by
  obtain ⟨v,hv,h1,_,hm⟩ := minimal_row hc hx hy
  have h : ∃ v, minrow A y v := ⟨v,hv,h1,hm⟩
  rw [close,dite_eq_left h]
  exact Classical.choose_spec h

lemma close_self (hc : IC A) (hx : x ∈ A) : close A x = x := by
  have h := close_spec hc hx (Subset.refl _)
  exact Subset.antisymm (h.2.2 x hx (Subset.refl _)) h.2.1

lemma close_le (hc : IC A) (hx : x ∈ A) (h : y ⊆ z) (hz : z ⊆ x) :
    close A y ⊆ close A z := by
  have h1 := close_spec hc hx (h.trans hz)
  have h2 := close_spec hc hx hz
  exact h1.2.2 _ h2.1 (h.trans h2.2.1)

def drops (A : Finset (Finset I)) (x : Finset I) :=
  x.powerset.filter (fun d => close A (x \ d) = x)

lemma drops_iff : d ∈ drops A x ↔ d ⊆ x ∧ close A (x \ d) = x := by
  simp [drops]

lemma drops_down (hc : IC A) (hx : x ∈ A) (hd : d ∈ drops A x) (hb : b ⊆ d) :
    b ∈ drops A x := by
  obtain ⟨h1,h2⟩ := drops_iff.mp hd
  refine drops_iff.mpr ⟨hb.trans h1,Subset.antisymm
    ((close_spec hc hx sdiff_subset).2.2 x hx sdiff_subset) ?_⟩
  have h := close_le hc hx (show x \ d ⊆ x \ b by
    intro j hj
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨ht,fun h => hn (hb h)⟩) sdiff_subset
  rwa [h2] at h

lemma drops_mono (hc : IC A) (hz : z ∈ A) (h : x ⊆ z) :
    drops A x ⊆ drops A z := by
  intro d hd
  obtain ⟨h1,h2⟩ := drops_iff.mp hd
  have hz' := close_spec hc hz (show z \ d ⊆ z from sdiff_subset)
  refine drops_iff.mpr ⟨h1.trans h,Subset.antisymm (hz'.2.2 _ hz sdiff_subset) ?_⟩
  have hl := close_le hc hz (show x \ d ⊆ z \ d by
    intro j hj
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨h ht,hn⟩) sdiff_subset
  rw [h2] at hl
  intro j hj
  by_cases hm : j ∈ d
  · exact hl (h1 hm)
  · exact hz'.2.1 (mem_sdiff.mpr ⟨hj,hm⟩)

#print axioms close_spec
#print axioms close_self
#print axioms close_le
#print axioms drops_iff
#print axioms drops_down
#print axioms drops_mono
end Frankl207
