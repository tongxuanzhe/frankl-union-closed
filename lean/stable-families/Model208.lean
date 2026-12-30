import Counts208
noncomputable section
open Finset
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {u v x y z : Finset I} {a b t : Fin 3 → Finset I} {i j : Fin 3} {k l : ℕ}

abbrev Point (k l : ℕ) := (Fin 3 × Fin k) ⊕ (Fin 3 × Fin l)
def core (k l : ℕ) : Finset (Point k l) :=
  univ.image (Sum.inl : Fin 3 × Fin k → Point k l)
def mainBlock (k l : ℕ) (i : Fin 3) : Finset (Point k l) :=
  univ.image (fun d : Fin k => Sum.inl (i,d))
def auxBlock (k l : ℕ) (i : Fin 3) : Finset (Point k l) :=
  univ.image (fun d : Fin l => Sum.inr (i,d))
def movable (k l : ℕ) (i : Fin 3) : Finset (Point k l) :=
  ((univ.erase i) ×ˢ univ).image (Sum.inr : Fin 3 × Fin l → Point k l)

lemma main_mem {d : Fin k} :
    (Sum.inl (i,d) : Point k l) ∈ mainBlock k l j ↔ i = j := by
  simp [mainBlock,eq_comm]

lemma aux_mem {d : Fin l} :
    (Sum.inr (i,d) : Point k l) ∈ auxBlock k l j ↔ i = j := by
  simp [auxBlock,eq_comm]

lemma move_mem {d : Fin l} :
    (Sum.inr (i,d) : Point k l) ∈ movable k l j ↔ i ≠ j := by
  simp [movable]

lemma left_core {d : Fin k} :
    (Sum.inl (i,d) : Point k l) ∈ core k l := by simp [core]

lemma third (h : i ≠ j) : ∃ r : Fin 3, ∀ m : Fin 3, m ≠ i → m ≠ j → m = r := by
  revert i j
  decide

lemma two_more (i : Fin 3) : ∃ a b : Fin 3, a ≠ b ∧ i ≠ a ∧ i ≠ b := by
  revert i
  decide

theorem model_parts (k l : ℕ) :
    parts (core k l) univ (mainBlock k l) (auxBlock k l) (movable k l) := by
  refine ⟨subset_univ _,?_,fun i => subset_univ _,fun i => subset_univ _,?_,?_,?_,?_⟩
  · intro i p hp
    obtain ⟨d,_,rfl⟩ := mem_image.mp hp
    exact left_core
  · intro i
    refine disjoint_left.mpr ?_
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    simp [auxBlock]
  · intro i
    refine disjoint_left.mpr ?_
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    simp [movable]
  · intro i j h
    refine disjoint_left.mpr ?_
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact fun he => h (main_mem.mp he)
  · intro i j h
    obtain ⟨r,hr⟩ := third h
    refine ⟨r,?_⟩
    intro p hp
    obtain ⟨h1,h2⟩ := mem_inter.mp hp
    obtain ⟨⟨m,d⟩,hq,rfl⟩ := mem_image.mp h1
    exact aux_mem.mpr (hr m (mem_erase.mp (mem_product.mp hq).1).1 (move_mem.mp h2))

theorem model_sizes (l : ℕ) (hk : 0 < k) :
    sizes (core k l) univ (mainBlock k l) (auxBlock k l) (movable k l) k l := by
  refine ⟨model_parts k l,?_,?_,?_,?_,hk,?_⟩
  · unfold core
    rw [card_image_of_injective _ Sum.inl_injective]
    simp [Fintype.card_prod]
  · intro i
    unfold mainBlock
    rw [card_image_of_injective _ (by intro x y h;simpa using h)]
    simp
  · intro i
    unfold auxBlock
    rw [card_image_of_injective _ (by intro x y h;simpa using h)]
    simp
  · intro i
    unfold movable
    rw [card_image_of_injective _ Sum.inr_injective,card_product,
      card_erase_of_mem (mem_univ _)]
    simp
  · intro d _
    rcases d with ⟨i,r⟩|⟨i,r⟩
    · exact .inl ⟨i,main_mem.mpr rfl⟩
    · obtain ⟨j,h,h1,h2,h3⟩ := two_more i
      exact .inr ⟨j,h,h1,move_mem.mpr h2,move_mem.mpr h3⟩

#print axioms main_mem
#print axioms aux_mem
#print axioms move_mem
#print axioms left_core
#print axioms third
#print axioms two_more
#print axioms model_parts
#print axioms model_sizes
end Frankl208
