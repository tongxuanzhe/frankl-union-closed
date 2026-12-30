import Poster211
noncomputable section
open Finset
namespace Frankl211
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

lemma wt_witness (x : I → J) (a : J) (h : 0 < wt v w x a) :
    ∃ i ∈ v, x i = a := by
  by_contra! ht
  have hu : v.filter (fun i => x i = a) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun i hi =>
      ht i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  simp [wt,hu] at h

lemma score_slice (hw : ∀ i ∈ v, 0 < w i) (y : I → J) (z : I → K)
    {r : J → K → ℝ} (hr : ∀ a b, 0 ≤ r a b)
    (hu : ∀ a, ∑ b ∈ v.image z, r a b ≤ 1)
    (hs : ∀ i ∈ v, 0 < r (y i) (z i))
    {a : J} (ha : a ∈ v.image y) :
    (∑ b ∈ v.image z, wt v w (pair y z) (a,b) *
      (log (r a b) - log (post v w y z a b))) ≤ 0 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hm := wt_pos hw y hi
  refine (sum_le_sum (g := fun b => wt v w y (y i) * r (y i) b -
    wt v w (pair y z) (y i,b)) ?_).trans ?_
  · intro b _
    refine score_bound (wt_nonneg (fun j hj => (hw j hj).le) _ _) hm (hr _ _) ?_
    intro hp
    obtain ⟨j,hj,he⟩ := wt_witness _ _ hp
    simp only [pair,Prod.mk.injEq] at he
    rw [← he.1, ← he.2]
    exact hs j hj
  · rw [sum_sub_distrib,← mul_sum,marginal (fun j hj => mem_image_of_mem z hj)]
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (hu (y i)) hm.le).trans_eq
      (mul_one _))

lemma score_gibbs (hw : ∀ i ∈ v, 0 < w i) (y : I → J) (z : I → K)
    {r : J → K → ℝ} (hr : ∀ a b, 0 ≤ r a b)
    (hu : ∀ a, ∑ b ∈ v.image z, r a b ≤ 1)
    (hs : ∀ i ∈ v, 0 < r (y i) (z i)) :
    (∑ i ∈ v, w i * log (r (y i) (z i))) ≤ E v w y - E v w (pair y z) := by
  rw [← post_ent hw y z, ← sub_nonpos, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  have hx : ∀ i ∈ v, pair y z i ∈ (v.image y) ×ˢ (v.image z) :=
    fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
  let f : J × K → ℝ := fun a => log (r a.1 a.2) - log (post v w y z a.1 a.2)
  change (∑ i ∈ v, w i * f (pair y z i)) ≤ 0
  rw [grouped hx w f, sum_product]
  exact sum_nonpos fun _ ha => score_slice hw y z hr hu hs ha

#print axioms wt_witness
#print axioms score_slice
#print axioms score_gibbs
end Frankl211
