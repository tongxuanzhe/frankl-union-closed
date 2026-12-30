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
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {u v x y z : Finset I} {a b t : Fin 3 → Finset I} {i j : Fin 3} {k l : ℕ}

def lower (D E : Finset (Finset I)) : Prop :=
  E ⊆ D ∧ ∀ ⦃x y⦄, x ∈ E → y ∈ D → y ⊆ x → y ∈ E

def intersectionTable (D : Finset (Finset I)) : Prop :=
  ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ∩ y ∈ D

def band (x y : Finset I) := y.powerset.image (fun r => x ∪ r)

def strips (a : Fin 3 → Finset I) := univ.biUnion (fun i => (a i).powerset)

def small (a b t : Fin 3 → Finset I) :=
  strips a ∪ strips b ∪ univ.biUnion (fun i => band (a i) (t i))

def big (u v : Finset I) (a b t : Fin 3 → Finset I) :=
  insert v (u.powerset ∪ small a b t)

structure parts (u v : Finset I) (a b t : Fin 3 → Finset I) : Prop where
  sub : u ⊆ v
  aa : ∀ i, a i ⊆ u
  bb : ∀ i, b i ⊆ v
  tt : ∀ i, t i ⊆ v
  abu : ∀ i, Disjoint u (b i)
  atu : ∀ i, Disjoint u (t i)
  pair : ∀ ⦃i j⦄, i ≠ j → Disjoint (a i) (a j)
  meet : ∀ ⦃i j⦄, i ≠ j → ∃ k, t i ∩ t j ⊆ b k

lemma in_band : z ∈ band x y ↔ ∃ r ⊆ y, x ∪ r = z := by
  simp [band]

lemma in_strips : x ∈ strips a ↔ ∃ i, x ⊆ a i := by
  simp [strips]

lemma in_small : x ∈ small a b t ↔ (∃ i, x ⊆ a i) ∨ (∃ i, x ⊆ b i) ∨
    ∃ i, ∃ r ⊆ t i, a i ∪ r = x := by
  simp [small,in_strips,in_band]

lemma in_big : x ∈ big u v a b t ↔ x = v ∨ x ⊆ u ∨ x ∈ small a b t := by
  simp [big]

lemma band_sub (i : Fin 3) : band (a i) (t i) ⊆ small a b t :=
  fun _ h => in_small.mpr (.inr (.inr ⟨i,in_band.mp h⟩))

lemma small_sub : small a b t ⊆ big u v a b t :=
  fun _ h => in_big.mpr (.inr (.inr h))

lemma small_inside (g : parts u v a b t) (h : x ∈ small a b t) : x ⊆ v := by
  rcases in_small.mp h with ⟨i,hi⟩|⟨i,hi⟩|⟨i,r,hr,rfl⟩
  · exact (hi.trans (g.aa i)).trans g.sub
  · exact hi.trans (g.bb i)
  · exact union_subset ((g.aa i).trans g.sub) (hr.trans (g.tt i))

lemma big_inside (g : parts u v a b t) (h : x ∈ big u v a b t) : x ⊆ v := by
  rcases in_big.mp h with rfl|h|h
  · exact Subset.rfl
  · exact h.trans g.sub
  · exact small_inside g h

lemma small_ne (a b t : Fin 3 → Finset I) : (small a b t).Nonempty :=
  ⟨∅,in_small.mpr (.inl ⟨0,empty_subset _⟩)⟩

#print axioms in_band
#print axioms in_strips
#print axioms in_small
#print axioms in_big
#print axioms band_sub
#print axioms small_sub
#print axioms small_inside
#print axioms big_inside
#print axioms small_ne
end Frankl208
