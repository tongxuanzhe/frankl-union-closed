import Blocks208
noncomputable section
open Finset
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {u v x y z : Finset I} {a b t : Fin 3 → Finset I} {i j : Fin 3} {k l : ℕ}

lemma in_cube_small (g : parts u v a b t) (h : x ∈ small a b t)
    (hy : y ⊆ u) (hs : y ⊆ x) : y ∈ small a b t := by
  rcases in_small.mp h with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,r,hr,rfl⟩
  · exact in_small.mpr (.inl ⟨i,hs.trans hi⟩)
  · exact in_small.mpr (.inr (.inl ⟨i,hs.trans hi⟩))
  · refine in_small.mpr (.inl ⟨i,?_⟩)
    intro d hd
    exact (mem_union.mp (hs hd)).resolve_right
      (fun hj => disjoint_left.mp (g.atu i) (hy hd) (hr hj))

theorem is_lower (g : parts u v a b t) : lower (big u v a b t) (small a b t) := by
  refine ⟨small_sub,?_⟩
  intro x y hx hy h
  rcases in_big.mp hy with rfl|hs|hs
  · rwa [Subset.antisymm h (small_inside g hx)]
  · exact in_cube_small g hx hs h
  · exact hs

lemma two_bands (g : parts u v a b t) (hx : x ⊆ t i) (hy : y ⊆ t j) :
    (a i ∪ x) ∩ (a j ∪ y) ∈ small a b t := by
  by_cases h : i = j
  · subst j
    have he : (a i ∪ x) ∩ (a i ∪ y) = a i ∪ (x ∩ y) := by
      ext d
      simp only [mem_inter,mem_union]
      tauto
    rw [he]
    exact in_small.mpr (.inr (.inr ⟨i,x ∩ y,inter_subset_left.trans hx,rfl⟩))
  · obtain ⟨k,hk⟩ := g.meet h
    refine in_small.mpr (.inr (.inl ⟨k,fun _ he => ?_⟩))
    rcases mem_inter.mp he with ⟨h1,h2⟩
    rcases mem_union.mp h1 with ha | ha <;> rcases mem_union.mp h2 with hb | hb
    · exact False.elim (disjoint_left.mp (g.pair h) ha hb)
    · exact False.elim (disjoint_left.mp (g.atu j) (g.aa i ha) (hy hb))
    · exact False.elim (disjoint_left.mp (g.atu i) (g.aa j hb) (hx ha))
    · exact hk (mem_inter.mpr ⟨hx ha,hy hb⟩)

theorem small_closed (g : parts u v a b t) : intersectionTable (small a b t) := by
  intro x y hx hy
  rcases in_small.mp hx with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,r,hr,rfl⟩
  · exact in_small.mpr (.inl ⟨i,inter_subset_left.trans hi⟩)
  · exact in_small.mpr (.inr (.inl ⟨i,inter_subset_left.trans hi⟩))
  rcases in_small.mp hy with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,s,hs,rfl⟩
  · exact in_small.mpr (.inl ⟨j,inter_subset_right.trans hj⟩)
  · exact in_small.mpr (.inr (.inl ⟨j,inter_subset_right.trans hj⟩))
  exact two_bands g hr hs

theorem big_closed (g : parts u v a b t) : intersectionTable (big u v a b t) := by
  intro x y hx hy
  rcases in_big.mp hx with rfl|h1|h1
  · rwa [inter_eq_right.mpr (big_inside g hy)]
  · exact in_big.mpr (.inr (.inl (inter_subset_left.trans h1)))
  rcases in_big.mp hy with rfl|h2|h2
  · rw [inter_eq_left.mpr (small_inside g h1)]
    exact small_sub h1
  · exact in_big.mpr (.inr (.inl (inter_subset_right.trans h2)))
  exact small_sub (small_closed g h1 h2)

#print axioms in_cube_small
#print axioms is_lower
#print axioms two_bands
#print axioms small_closed
#print axioms big_closed
end Frankl208
