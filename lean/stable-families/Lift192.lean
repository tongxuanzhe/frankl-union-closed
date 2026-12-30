import Mathlib.Data.Set.Lattice.Bounded

namespace Frankl192
variable {α : Type*}
  {C : Set α → Set α}
  {J w v z z' x : Set α}
  {F : Set α → Set α}

def seed (J w z : Set α) := (J ∩ w) ∪ (z \ J)
def Lift (C F : Set α → Set α) (J w z : Set α) :=
  C (seed J w z) \ J = z \ J ∧ F (seed J w z) ⊆ z

structure Closure (C : Set α → Set α) : Prop where
  ext : ∀ x, x ⊆ C x
  mono : Monotone C
  idemp : ∀ x, C (C x) = C x

theorem seed_mono (hw : v ⊆ w) (hz : z' ⊆ z) :
    seed J v z' ⊆ seed J w z := by
  rintro i (hi|hi)
  · exact Or.inl ⟨hi.1, hw hi.2⟩
  · exact Or.inr ⟨hz hi.1, hi.2⟩

theorem binary_lift (c : Closure C) (m : Monotone F)
    (a : Lift C F J v z') (b : Lift C F J w z) :
    Lift C F J (v ∩ w) (z' ∩ z) := by
  have h₁ : seed J (v ∩ w) (z' ∩ z) ⊆ seed J v z' :=
    seed_mono Set.inter_subset_left Set.inter_subset_left
  have h₂ : seed J (v ∩ w) (z' ∩ z) ⊆ seed J w z :=
    seed_mono Set.inter_subset_right Set.inter_subset_right
  constructor
  · apply Set.Subset.antisymm
    · intro i hi
      have l : i ∈ C (seed J v z') \ J := ⟨c.mono h₁ hi.1,hi.2⟩
      have r : i ∈ C (seed J w z) \ J := ⟨c.mono h₂ hi.1,hi.2⟩
      rw [a.1] at l
      rw [b.1] at r
      exact ⟨⟨l.1,r.1⟩,hi.2⟩
    · intro i hi
      exact ⟨c.ext _ (Or.inr hi),hi.2⟩
  · intro i hi
    exact ⟨a.2 (m h₁ hi), b.2 (m h₂ hi)⟩

theorem ic_lift (c : Closure C) (m : Monotone F)
    (a : Lift C F J w z') (b : Lift C F J w z) :
    Lift C F J w (z' ∩ z) := by
  simpa only [Set.inter_self] using binary_lift c m a b

theorem pullback_order (c : Closure C) (hw : v ⊆ w) (hz : z' ⊆ z) :
    C (seed J v z') ⊆ C (seed J w z) :=
  c.mono (seed_mono hw hz)

def available (C : Set α → Set α) (J P y : Set α) :=
  {i | i ∈ J ∧ i ∈ C ((seed P y (C y)) \ {i})}

theorem avail_mono (c : Closure C) (J P : Set α) : Monotone (available C J P) := by
  intro u v huv i hi
  refine ⟨hi.1,c.mono ?_ hi.2⟩
  intro a ha
  exact ⟨seed_mono huv (c.mono huv) ha.1,ha.2⟩

theorem avail_bad (c : Closure C) {P y : Set α} {i : α}
    (hi : i ∈ available C J P y) :
    i ∈ C y ∧ C (C y \ {i}) ≠ C y \ {i} := by
  have u : seed P y (C y) ⊆ C y := by
    rintro j (hj|hj)
    · exact c.ext _ hj.2
    · exact hj.1
  have w : i ∈ C (C y \ {i}) :=
    c.mono (show seed P y (C y) \ {i} ⊆ C y \ {i} from fun _ h => ⟨u h.1,h.2⟩) hi.2
  constructor
  · rw [← c.idemp y]
    exact c.mono (show C y \ {i} ⊆ C y from fun _ h => h.1) w
  · intro e
    rw [e] at w
    exact w.2 rfl

theorem lift_recovers_rest (c : Closure C) (h : Lift C F J w z) :
    C (C (seed J w z)) = C (seed J w z) ∧ C (seed J w z) \ J = z \ J :=
  ⟨c.idemp _,h.1⟩
#print axioms seed_mono
#print axioms binary_lift
#print axioms ic_lift
#print axioms pullback_order
#print axioms avail_mono
#print axioms avail_bad
#print axioms lift_recovers_rest
end Frankl192
