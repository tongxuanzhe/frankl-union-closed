import Down207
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

def balance (s : Finset I) (A : Finset (Finset I)) (p : I → ℝ) (w : Finset I → ℝ) :=
  ∀ x ∈ A, ∀ z ∈ A, z ⊆ x → ∀ i ∈ s, i ∈ x → i ∉ z →
    p i * w x ≤ (1-p i) * w z

lemma hereditary_decode (hb : choices s u A B) : decodes s A B := by
  intro x hx z hz h
  apply code_inj hx hz hb (by simp)
  ext i
  exact ⟨fun hi => (h i ((hb x hx).1 hi)).mp hi,
         fun hi => (h i ((hb z hz).1 hi)).mpr hi⟩

lemma hereditary_erase (ha : IC A) (hb : choices s u A B) (hr : balance s A p w) :
    canErase s A p w B := by
  intro x hx i hi hix
  obtain ⟨z,hz,hsub,_,he⟩ := hered ha hx hb (erase_subset i (B x))
  have hxi := opt_sub (hb x hx) hix
  have hzi : i ∉ z := by
    intro h
    have hg : Gen A x (B x) := by simpa using (hb x hx).2.1
    have hxz : x ⊆ z := by
      apply hg z hz
      intro j hj
      by_cases hj' : j = i
      · exact hj'.symm ▸ h
      · apply opt_sub (hb z hz)
        rw [he]
        exact mem_erase.mpr ⟨hj',(mem_inter.mp hj).2⟩
    have hxze := Subset.antisymm hxz hsub
    have hi' : i ∈ B z := hxze ▸ hix
    exact notMem_erase i (B x) (he ▸ hi')
  exact ⟨z,hz,he,hr x hx z hz hsub i hi hxi hzi⟩

theorem lower (ha : IC A) (hb : choices s u A B) (hr : balance s A p w)
    (hp : ∀ i ∈ s, good (p i)) (hw : ∀ x ∈ A, 0 < w x) :
    (∑ i ∈ s, fee (p i) * hit A w B i) ≤ entropyMass A w :=
  code_entropy (hereditary_decode hb) (hereditary_erase ha hb hr) hp
    (fun x hx => (hw x hx).le)

#print axioms hereditary_decode
#print axioms hereditary_erase
#print axioms lower
end Frankl207
