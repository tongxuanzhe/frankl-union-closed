import Clip213
noncomputable section
open Finset
namespace Frankl213
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

variable {c : Finset I → Finset I} {s t : Finset I}
  {B P T : J → Finset I} {p : J → ℝ} {D : Finset J} {i : J}

def goodRow (c : Finset I → Finset I) (B : J → Finset I) (s : Finset I) : Prop :=
  s ⊆ c s ∧ ∀ i, s ∩ B i ≠ ∅ → c s ∩ B i = s ∩ B i

def scanFree (c : Finset I → Finset I) (B P T : J → Finset I)
    (s : Finset I) (i : J) : Prop :=
  c s ∩ B i ≠ ∅ ∧ c s ∩ B i ⊆ c ((s ∩ P i) ∪ (c s ∩ T i))

theorem hidden_free (mono : Monotone c) (good : goodRow c B s)
    (split : s ⊆ P i ∪ T i ∪ B i) (hid : s ∩ B i = ∅)
    (forced : c s ∩ B i ≠ ∅) : scanFree c B P T s i := by
  refine ⟨forced, inter_subset_left.trans (mono ?_)⟩
  intro j hj
  rcases mem_union.mp (split hj) with g|g
  · rcases mem_union.mp g with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hj,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨good.1 hj,h⟩)
  · have h : j ∈ s ∩ B i := mem_inter.mpr ⟨hj,g⟩
    simp [hid] at h

theorem free_grows (mono : Monotone c)
    (gs : goodRow c B s) (gt : goodRow c B t) (st : s ⊆ t)
    (same : s ∩ B i = t ∩ B i) (split : t ⊆ P i ∪ T i ∪ B i)
    (f : scanFree c B P T s i) : scanFree c B P T t i := by
  have su : c s ∩ B i ⊆ c t ∩ B i := inter_subset_inter (mono st) (Subset.refl _)
  have nz : c t ∩ B i ≠ ∅ := by
    intro h
    exact f.1 (subset_empty.mp (h ▸ su))
  by_cases h : s ∩ B i = ∅
  · exact hidden_free mono gt split (same.symm.trans h) nz
  have eq : c t ∩ B i = c s ∩ B i := by
    rw [gs.2 i h,gt.2 i (by rwa [←same]),same]
  refine ⟨nz,?_⟩
  rw [eq]
  exact f.2.trans (mono (union_subset_union (inter_subset_inter st (Subset.refl _))
    (inter_subset_inter (mono st) (Subset.refl _))))

open scoped Classical in
def piece (c : Finset I → Finset I) (B P T : J → Finset I) (p : J → ℝ)
    (s : Finset I) (i : J) : ℝ :=
  if scanFree c B P T s i then (if s ∩ B i = ∅ then p i else 1-p i) else 1

theorem piece_bounds (hp : 0 ≤ p i) (hp' : p i ≤ 1) :
    0 ≤ piece c B P T p s i ∧ piece c B P T p s i ≤ 1 := by
  unfold piece
  split_ifs <;> constructor <;> linarith

theorem piece_decreases (mono : Monotone c) (gs : goodRow c B s)
    (gt : goodRow c B t) (st : s ⊆ t) (same : s ∩ B i = t ∩ B i)
    (split : t ⊆ P i ∪ T i ∪ B i) (hp : 0 ≤ p i) (hp' : p i ≤ 1) :
    piece c B P T p t i ≤ piece c B P T p s i := by
  by_cases f : scanFree c B P T s i
  · unfold piece
    rw [ite_eq_left f, ite_eq_left (free_grows mono gs gt st same split f),same]
  · exact (piece_bounds (s := t) (c := c) (B := B) (P := P) (T := T) hp hp').2.trans
      (by simp [piece,f])

theorem outside_weight (mono : Monotone c)
    (gs : goodRow c B s) (gt : goodRow c B t) (st : s ⊆ t)
    (same : ∀ j ∈ D, s ∩ B j = t ∩ B j)
    (split : ∀ j ∈ D, t ⊆ P j ∪ T j ∪ B j)
    (hp : ∀ j ∈ D, 0 ≤ p j) (hp' : ∀ j ∈ D, p j ≤ 1)
    {m : Finset I → ℝ} (hm : m (c t) ≤ m (c s)) (pos : 0 ≤ m (c t)) :
    m (c t) * (∏ j ∈ D, piece c B P T p t j) ≤
    m (c s) * (∏ j ∈ D, piece c B P T p s j) := by
  have pos' (j) (hj : j ∈ D) : 0 ≤ piece c B P T p t j := (piece_bounds (hp j hj) (hp' j hj)).1
  refine mul_le_mul hm (prod_le_prod₀ pos' ?_) (prod_nonneg pos') (pos.trans hm)
  exact fun j hj => piece_decreases mono gs gt st (same j hj) (split j hj) (hp j hj) (hp' j hj)

#print axioms hidden_free
#print axioms free_grows
#print axioms piece_bounds
#print axioms piece_decreases
#print axioms outside_weight
end Frankl213
