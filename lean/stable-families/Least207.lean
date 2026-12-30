import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Frankl207
open Real

variable {α : Type*} [DecidableEq α] {s x y z b k : Finset α} {i j : α}
variable {w : α → ℕ} {E D : Finset α → Prop} {A : Finset (Finset α)}

def cost (w : α → ℕ) (s : Finset α) : ℕ := ∑ i ∈ s, w i

def Opt (s : Finset α) (w : α → ℕ) (E : Finset α → Prop) (y b : Finset α) : Prop :=
  b ⊆ s ∧ E (y ∪ b) ∧ ∀ k ⊆ s, E (y ∪ k) → k = b ∨ cost w b < cost w k

def slice1 (i : α) (E : Finset α → Prop) (x : Finset α) : Prop :=
  E (insert i x)

lemma slice1_mono (i : α) (h : Monotone E) : Monotone (slice1 i E) := by
  intro x y hxy
  exact h (insert_subset_insert i hxy)

lemma cost_mono (w : α → ℕ) (h : b ⊆ s) : cost w b ≤ cost w s :=
  sum_le_sum_of_subset h

lemma opt_disjoint (ho : Opt s w E y b) : Disjoint y b := by
  rw [disjoint_left]
  intro j hj hj'
  have hh : y ∪ b.erase j = y ∪ b := by
    ext k
    by_cases he : k = j
    · subst k; simp [hj]
    · simp [he]
  have he : E (y ∪ b.erase j) := hh.symm ▸ ho.2.1
  rcases ho.2.2 _ ((erase_subset j b).trans ho.1) he with h|h
  · exact notMem_erase j b (h.symm ▸ hj')
  · exact not_lt_of_ge (cost_mono w (erase_subset j b)) h


def IC (A : Finset (Finset α)) : Prop :=
  ∀ x ∈ A, ∀ z ∈ A, x ∩ z ∈ A

def Gen (A : Finset (Finset α)) (x y : Finset α) : Prop :=
  ∀ z ∈ A, x ∩ y ⊆ z → x ⊆ z

lemma gen_mono (A : Finset (Finset α)) (x : Finset α) : Monotone (Gen A x) := by
  intro u v huv hu z hz ht
  exact hu z hz (fun _ hi =>
    ht (mem_inter.mpr ⟨(mem_inter.mp hi).1, huv (mem_inter.mp hi).2⟩))

lemma gen_top (A : Finset (Finset α)) (hx : x ⊆ s) : Gen A x s := by
  intro z _ h
  rwa [inter_eq_left.mpr hx] at h

lemma opt_sub (ho : Opt s w (Gen A x) y b) : b ⊆ x := by
  have hh : Gen A x (y ∪ (b ∩ x)) := by
    intro z hz ht
    apply ho.2.1 z hz
    intro j hj
    have h := mem_inter.mp hj
    exact ht (mem_inter.mpr ⟨h.1, mem_union.mpr ((mem_union.mp h.2).imp id
      (fun hb => mem_inter.mpr ⟨hb,h.1⟩))⟩)
  rcases ho.2.2 _ (inter_subset_left.trans ho.1) hh with he|hl
  · exact inter_eq_left.mp he
  · exact False.elim ((not_lt_of_ge (cost_mono w inter_subset_left)) hl)

lemma minimal_row (ha : IC A) (hx : x ∈ A) (hk : k ⊆ x) :
    ∃ v ∈ A, k ⊆ v ∧ v ⊆ x ∧ ∀ z ∈ A, k ⊆ z → v ⊆ z := by
  let T := A.filter (fun z => k ⊆ z)
  obtain ⟨v,hv,hm⟩ := T.exists_min_image Finset.card
    (show T.Nonempty from ⟨x,mem_filter.mpr ⟨hx,hk⟩⟩)
  obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
  have h : ∀ z ∈ A, k ⊆ z → v ⊆ z := by
    intro z hz ht
    have hi : v ∩ z ∈ T := mem_filter.mpr ⟨ha v hv1 z hz, subset_inter hv2 ht⟩
    have he : v ∩ z = v := eq_of_subset_of_card_le inter_subset_left (hm _ hi)
    exact inter_eq_left.mp he
  exact ⟨v,hv1,hv2,h x hx hk,h⟩

lemma cost_split (w : α → ℕ) (hk : k ⊆ b) :
    cost w (b \ k) + cost w k = cost w b := sum_sdiff hk

lemma cost_union (w : α → ℕ) (b k : Finset α) :
    cost w (b ∪ k) ≤ cost w b + cost w k := by
  unfold cost
  have h : cost w (b ∪ k) + cost w (b ∩ k) = cost w b + cost w k := sum_union_inter
  unfold cost at h
  omega

lemma opt_min (ho : Opt s w E y b) (hk : k ⊆ s) (he : E (y ∪ k)) :
    cost w b ≤ cost w k := by
  rcases ho.2.2 k hk he with rfl|hh
  · exact le_rfl
  · exact hh.le

variable {B : Finset α → Finset α}

theorem hered (ha : IC A) (hx : x ∈ A)
    (hb : ∀ r ∈ A, Opt s w (Gen A r) y (B r)) (hk : k ⊆ B x) :
    ∃ v ∈ A, v ⊆ x ∧ v ∩ y = x ∩ y ∧ B v = k := by
  have hox := hb x hx
  have hkx := hk.trans (opt_sub hox)
  obtain ⟨v,hv,hd,hvx,hm⟩ := minimal_row ha hx (union_subset
    (show x ∩ y ⊆ x from inter_subset_left) hkx)
  have he : v ∩ y = x ∩ y := by
    apply Subset.antisymm
    · intro j hj
      exact mem_inter.mpr ⟨hvx (mem_inter.mp hj).1,(mem_inter.mp hj).2⟩
    · intro j hj
      exact mem_inter.mpr ⟨hd (mem_union_left _ hj),(mem_inter.mp hj).2⟩
  have hkv : k ⊆ v := fun _ h => hd (mem_union_right _ h)
  have hvgen : Gen A v (y ∪ k) := by
    intro z hz ht
    apply hm z hz
    intro j hj
    rcases mem_union.mp hj with h|h
    · rw [← he] at h
      exact ht (mem_inter.mpr ⟨(mem_inter.mp h).1,mem_union_left _ (mem_inter.mp h).2⟩)
    · exact ht (mem_inter.mpr ⟨hkv h,mem_union_right _ h⟩)
  let r := B x \ k
  have hgen : Gen A x (y ∪ (r ∪ B v)) := by
    intro z hz ht
    have hvz : v ⊆ z := by
      apply (hb v hv).2.1 z hz
      intro j hj
      obtain ⟨hjv, hj'⟩ := mem_inter.mp hj
      exact ht (mem_inter.mpr ⟨hvx hjv, mem_union.mpr ((mem_union.mp hj').imp id
        (fun h => mem_union_right r h))⟩)
    apply hox.2.1 z hz
    intro j hj
    obtain ⟨hjx,hj'⟩ := mem_inter.mp hj
    rcases mem_union.mp hj' with h|h
    · exact ht (mem_inter.mpr ⟨hjx,mem_union_left _ h⟩)
    · by_cases h1 : j ∈ k
      · exact hvz (hkv h1)
      · exact ht (mem_inter.mpr ⟨hjx,mem_union_right _ (mem_union_left _
          (show j ∈ r from mem_sdiff.mpr ⟨h,h1⟩))⟩)
  refine ⟨v,hv,hvx,he,?_⟩
  rcases (hb v hv).2.2 k (hk.trans hox.1) hvgen with h|h
  · exact h.symm
  · have hh : r ⊆ s := fun _ hr => hox.1 (mem_sdiff.mp hr).1
    have hle := opt_min hox (union_subset hh (hb v hv).1) hgen
    have hsum : cost w r + cost w k = cost w (B x) := cost_split w hk
    have htt := cost_union w r (B v)
    omega

lemma code_inj (hx : x ∈ A) (hz : z ∈ A)
    (hb : ∀ r ∈ A, Opt s w (Gen A r) y (B r)) (he : x ∩ y = z ∩ y)
    (he' : B x = B z) : x = z := by
  have h : ∀ u ∈ A, ∀ v ∈ A, u ∩ y = v ∩ y → B u = B v → u ⊆ v := by
    intro u hu v hv ht h' 
    apply (hb u hu).2.1 v hv
    intro j hj
    obtain ⟨hju, hj'⟩ := mem_inter.mp hj
    rcases mem_union.mp hj' with h|h
    · have h0 : j ∈ v ∩ y := ht ▸ (show j ∈ u ∩ y from mem_inter.mpr ⟨hju,h⟩)
      exact (mem_inter.mp h0).1
    · rw [h'] at h
      exact opt_sub (hb v hv) h
  exact Subset.antisymm (h x hx z hz he he') (h z hz x hx he.symm he'.symm)

#print axioms slice1_mono
#print axioms cost_mono
#print axioms opt_disjoint
#print axioms gen_mono
#print axioms gen_top
#print axioms opt_sub
#print axioms minimal_row
#print axioms cost_split
#print axioms cost_union
#print axioms opt_min
#print axioms hered
#print axioms code_inj
end Frankl207
