import Priority207
import Binary207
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

def hitBit (p : I → ℝ) (x : Finset I) (i : I) : ℝ :=
  if i ∈ x then 1-p i else 0

def missBit (p : I → ℝ) (b : Finset I) (i : I) : ℝ :=
  if i ∈ b then 0 else p i

def box (s : Finset I) (p : I → ℝ) (x b : Finset I) :=
  ∏ i ∈ s, (hitBit p x i + missBit p b i)

def part (s : Finset I) (p : I → ℝ) (x b z : Finset I) :=
  (∏ i ∈ z, hitBit p x i) * ∏ i ∈ s \ z, missBit p b i

lemma part_mem {x b z : Finset I} (hb : b ⊆ s)
    (h : part s p x b z ≠ 0) : b ⊆ z ∧ z ⊆ x := by
  constructor
  · intro i hi
    by_contra hn
    have hv : i ∈ s \ z := mem_sdiff.mpr ⟨hb hi,hn⟩
    apply h
    unfold part
    rw [prod_eq_zero hv (show missBit p b i = 0 by simp [missBit,hi]), mul_zero]
  · intro i hi
    by_contra hn
    apply h
    unfold part
    rw [prod_eq_zero hi (show hitBit p x i = 0 by simp [hitBit,hn]), zero_mul]

lemma part_unique {x y z : Finset I} (hb : choices s u A B)
    (hx : x ∈ A) (hy : y ∈ A)
    (h1 : part s p x (B x) z ≠ 0) (h2 : part s p y (B y) z ≠ 0) :
    x = y := by
  obtain ⟨hx1,hx2⟩ := part_mem (hb x hx).1 h1
  obtain ⟨hy1,hy2⟩ := part_mem (hb y hy).1 h2
  have hgx : Gen A x (B x) := by simpa using (hb x hx).2.1
  have hgy : Gen A y (B y) := by simpa using (hb y hy).2.1
  exact Subset.antisymm (hgx _ hy (inter_subset_right.trans (hx1.trans hy2)))
    (hgy _ hx (inter_subset_right.trans (hy1.trans hx2)))

lemma part_le {x b z : Finset I} (hp : ∀ i ∈ s, good (p i)) (hz : z ⊆ s) :
    part s p x b z ≤ (∏ i ∈ z, (1-p i)) * ∏ i ∈ s \ z, p i := by
  have hv : ∀ i ∈ z, 0 ≤ 1-p i := fun i hi => sub_nonneg.mpr (hp i (hz hi)).2.le
  have hw : ∀ i ∈ s \ z, 0 ≤ p i := fun i hi => (hp i (mem_sdiff.mp hi).1).1.le
  apply mul_le_mul
  · exact prod_le_prod₀ (fun i hi => by unfold hitBit; split <;> simp [hv i hi])
      (fun i hi => by unfold hitBit; split <;> simp [hv i hi])
  · exact prod_le_prod₀ (fun i hi => by unfold missBit; split <;> simp [hw i hi])
      (fun i hi => by unfold missBit; split <;> simp [hw i hi])
  · exact prod_nonneg (fun i hi => by unfold missBit; split <;> simp [hw i hi])
  · exact prod_nonneg hv

theorem total_boxes (hp : ∀ i ∈ s, good (p i)) (hb : choices s u A B) :
    (∑ x ∈ A, box s p x (B x)) ≤ 1 := by
  have h1 : (1:ℝ) = ∑ z ∈ s.powerset, (∏ i ∈ z, (1-p i)) * ∏ i ∈ s \ z, p i := by
    rw [← prod_add]
    simp
  simp only [box,prod_add]
  rw [h1,sum_comm]
  refine sum_le_sum ?_
  intro z hz
  have hz' := mem_powerset.mp hz
  change (∑ x ∈ A, part s p x (B x) z) ≤ _
  by_cases h : ∃ x ∈ A, part s p x (B x) z ≠ 0
  · obtain ⟨x,hx,hn⟩ := h
    rw [sum_eq_single_of_mem x hx]
    · exact part_le hp hz'
    · intro y hy hne
      by_contra he
      exact hne (part_unique hb hy hx he hn)
  · rw [sum_eq_zero (fun x hx => not_not.mp (fun he => h ⟨x,hx,he⟩))]
    exact mul_nonneg (prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (hz' hi)).2.le))
      (prod_nonneg (fun i hi => (hp i (mem_sdiff.mp hi).1).1.le))

#print axioms part_mem
#print axioms part_unique
#print axioms part_le
#print axioms total_boxes
end Frankl207
