import Pooled213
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

def upperSlice (V : Finset I) (u : I → ℝ) (A : Finset I) : Prop :=
  A ⊆ V ∧ ∀ i ∈ A, ∀ j ∈ V, u i ≤ u j → j ∈ A

theorem price_peak {V : Finset I} {x u : I → ℝ} {b : I}
    (hb : b ∈ V) (nx : (∑ i ∈ V, x i) = 1) :
    ∃ (A : Finset I) (m : ℝ), A.Nonempty ∧ upperSlice V u A ∧ 0 < m ∧
      (∑ i ∈ A, x i) = A.card*m ∧
      ∀ S, upperSlice V u S → (∑ i ∈ S, (x i-m)) ≤ 0 := by
  classical
  let P := V.powerset.filter (fun S => S.Nonempty ∧ upperSlice V u S)
  let avg := fun S : Finset I => (∑ i ∈ S, x i)/(S.card:ℝ)
  have top : V ∈ P := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),⟨b,hb⟩,Subset.refl _,fun _ _ _ hj _ => hj⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image _ avg (show P.Nonempty from ⟨V,top⟩)
  have good := (mem_filter.mp hA).2
  have ca : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr good.1
  have cv : 0 < (V.card:ℝ) := by exact_mod_cast card_pos.mpr (show V.Nonempty from ⟨b,hb⟩)
  refine ⟨A,avg A,good.1,good.2,lt_of_lt_of_le ?_ (hmax V top),?_,?_⟩
  · unfold avg; rw [nx]; positivity
  · unfold avg; rw [mul_div_cancel₀ _ ca.ne']
  · intro S sub
    by_cases em : S.Nonempty
    · have hS : S ∈ P := mem_filter.mpr ⟨mem_powerset.mpr sub.1,em,sub⟩
      have cS : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr em
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      exact sub_nonpos.mpr (by rw [mul_comm]; exact (div_le_iff₀ cS).mp (hmax S hS))
    · simp [not_nonempty_iff_eq_empty.mp em]

theorem price_upper {V A : Finset I} {u : I → ℝ} (sub : upperSlice V u A)
    {w : I → ℝ} (mono : ∀ i ∈ V, ∀ j ∈ V, u i ≤ u j → w i ≤ w j) (t : ℝ) :
    upperSlice V u (A.filter (fun i => t < w i)) := by
  refine ⟨(filter_subset _ _).trans sub.1,?_⟩
  intro i hi j hj ij
  obtain ⟨hia,hiw⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨sub.2 i hia j hj ij,hiw.trans_le (mono _ (sub.1 hia) _ hj ij)⟩

theorem peak_pair {V A : Finset I} {x u : I → ℝ} {b : I} {m : ℝ}
    (hb : b ∈ V) (hi : x b ≤ 1/2) (hx : ∀ i ∈ V, 0 ≤ x i)
    (nx : (∑ i ∈ V, x i) = 1) (top : ∀ i ∈ V, u i ≤ u b)
    (pair : ∀ i ∈ V, i ≠ b → ∃ j ∈ V, b ≠ j ∧ u i ≤ u j ∧ x j ≤ x b)
    (ne : A.Nonempty) (sub : upperSlice V u A) (hm : 0 < m)
    (mass : (∑ i ∈ A, x i) = A.card*m) :
    m ≤ 1/2 ∧ ((A = {b} ∧ m = x b) ∨
      (b ∈ A ∧ ∃ j ∈ A, b ≠ j ∧ x j ≤ x b)) := by
  obtain ⟨k,hk⟩ := ne
  have hba := sub.2 _ hk _ hb (top k (sub.1 hk))
  by_cases h : ∃ i ∈ A, i ≠ b
  · obtain ⟨i,hai,ib⟩ := h
    obtain ⟨j,hvj,bj,ij,jb⟩ := pair i (sub.1 hai) ib
    have two : ({i,b} : Finset I) ⊆ A := by
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact hai
      · exact hba
    have ca : (2:ℝ) ≤ A.card := by
      exact_mod_cast (show 2 ≤ A.card by simpa [ib] using card_le_card two)
    have le := sum_le_sum_of_subset_of_nonneg (f := x) sub.1 (fun i hi _ => hx i hi)
    rw [mass,nx] at le
    exact ⟨by nlinarith,Or.inr ⟨hba,j,sub.2 _ hai _ hvj ij,bj,jb⟩⟩
  · have e : A = {b} := by
      ext i
      simp only [mem_singleton]
      exact ⟨fun hia => Classical.byContradiction fun ne => h ⟨i,hia,ne⟩, fun eq => eq.symm ▸ hba⟩
    simp only [e,sum_singleton,card_singleton,Nat.cast_one,one_mul] at mass
    exact ⟨mass ▸ hi,Or.inl ⟨e,mass.symm⟩⟩

#print axioms price_peak
#print axioms price_upper
#print axioms peak_pair
end Frankl213
