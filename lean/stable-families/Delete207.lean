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

variable {B : Finset I → Finset I} {i : I}

def entropyMass (A : Finset (Finset I)) (w : Finset I → ℝ) :=
  (∑ x ∈ A, w x) * log (∑ x ∈ A, w x) - ∑ x ∈ A, w x * log (w x)

def hit (A : Finset (Finset I)) (w : Finset I → ℝ)
    (B : Finset I → Finset I) (i : I) := ∑ x ∈ A with i ∈ B x, w x

def miss (A : Finset (Finset I)) (w : Finset I → ℝ)
    (i : I) := ∑ x ∈ A with i ∉ x, w x

def decodes (s : Finset I) (A : Finset (Finset I)) (B : Finset I → Finset I) :=
  ∀ x ∈ A, ∀ z ∈ A, (∀ i ∈ s, i ∈ B x ↔ i ∈ B z) → x = z

def canErase (s : Finset I) (A : Finset (Finset I)) (p : I → ℝ)
    (w : Finset I → ℝ) (B : Finset I → Finset I) :=
  ∀ x ∈ A, ∀ i ∈ s, i ∈ B x →
    ∃ z ∈ A, B z = (B x).erase i ∧ p i * w x ≤ (1-p i) * w z

lemma erase_total (hB : decodes s A B) (hE : canErase s A p w B)
    (hi : i ∈ s) (hp : good (p i)) (hw : ∀ x ∈ A, 0 ≤ w x) :
    p i * (∑ x ∈ A with i ∈ B x, w x) ≤
      (1-p i) * ∑ x ∈ A with i ∉ B x, w x := by
  let U := A.filter (fun x => i ∈ B x)
  let D := A.filter (fun x => i ∉ B x)
  have he : ∀ x : Finset I, ∃ z, x ∈ U →
      z ∈ D ∧ B z = (B x).erase i ∧ p i * w x ≤ (1-p i) * w z := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨h1,h2⟩ := mem_filter.mp hx
      obtain ⟨z,hz,hf,hm⟩ := hE x h1 i hi h2
      exact ⟨z,fun _ => ⟨mem_filter.mpr ⟨hz,by rw [hf]; exact notMem_erase _ _⟩,hf,hm⟩⟩
    · exact ⟨x,fun h => False.elim (hx h)⟩
  choose f hf using he
  have hinj : Set.InjOn f ↑U := by
    intro x hx y hy h
    obtain ⟨hx1,hx2⟩ := mem_filter.mp (show x ∈ U from hx)
    obtain ⟨hy1,hy2⟩ := mem_filter.mp (show y ∈ U from hy)
    have heq : B x = B y := by
      rw [← insert_erase hx2,← insert_erase hy2,← (hf x hx).2.1,← (hf y hy).2.1,h]
    exact hB x hx1 y hy1 (fun j _ => by rw [heq])
  rw [mul_sum,mul_sum]
  refine sum_le_sum_of_injOn f hinj ?_ (fun x hx => (hf x hx).2.2) ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (hf x hx).1
  · exact fun z hz _ => mul_nonneg (sub_nonneg.mpr hp.2.le) (hw z (mem_filter.mp hz).1)

lemma split_codes (hi : i ∉ s) (hB : decodes (insert i s) A B)
    (hE : canErase (insert i s) A p w B)
    (P : Finset I → Prop) [DecidablePred P]
    (ht : ∀ x z, (i ∈ B x ↔ i ∈ B z) → (P x ↔ P z))
    (hc : ∀ x z, P x → P z → (i ∈ B x ↔ i ∈ B z)) :
    decodes s (A.filter P) B ∧ canErase s (A.filter P) p w B := by
  constructor
  · intro x hx z hz hd
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
    apply hB x hx1 z hz1
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hc _ _ hx2 hz2
    · exact hd j hj
  · intro x hx j hj hjx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨z,hz,he,hl⟩ := hE x hx1 j (mem_insert_of_mem hj) hjx
    have hne : i ≠ j := by rintro rfl; contradiction
    refine ⟨z,mem_filter.mpr ⟨hz,(ht x z ?_).mp hx2⟩,he,hl⟩
    simp [he,hne]

#print axioms erase_total
#print axioms split_codes
end Frankl207
