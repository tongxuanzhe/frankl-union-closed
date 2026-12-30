import Slope204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

theorem quota_induction (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (q : I → ℝ) (E R : ℝ) (he : 0 ≤ E)
    (hq : ∀ i, 2*(R-frozen w flag i) ≤ q i)
    (hcut : ∀ t, 0 ≤ t → t < 1 → ∑ i ∈ Upper q t, q i ≤ meanH w M (Upper q t)+E)
    (S : Finset I) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hl : ∀ i ∈ S, r ≤ slope (q i)) (hg : ∀ i ∉ S, slope (q i) ≤ r) :
    ∃ d : Ensemble B I, Matches M S d ∧
      2*R*meanH w M S + r*(meanH w M S+E-∑ i ∈ S, q i) ≤ objective w d S + E := by
  induction S using Finset.induction_on_min_value (fun i => slope (q i)) generalizing r with
  | empty =>
    obtain ⟨d,hd,h0⟩ := empty_table w M
    refine ⟨d,hd,?_⟩
    have hz : meanH w M ∅=0 := by
      have hf : cut (∅ : Finset I) = fun _ _ => false := by funext x i; simp [cut]
      simp [meanH,hf,H_const, Law.const_av]
    rw [h0,hz,sum_empty,mul_zero,zero_add,zero_add,sub_zero]
    exact mul_le_of_le_one_left he hr'
  | insert i S hi hlo ih =>
    have e := hl i (mem_insert_self ..)
    have g : ∀ j ∉ S, slope (q j) ≤ slope (q i) := by
      intro j hj; by_cases h : j=i
      · rw [h]
      exact (hg j (by simp [h,hj])).trans e
    obtain ⟨d,hd,ht⟩ := ih _ (slope_bd _).1 (slope_bd _).2 hlo g
    obtain ⟨e',he',hc⟩ := advance w M flag hp S i hi d hd
    refine ⟨e',he',?_⟩
    have A : r*(meanH w M (insert i S)+E-∑ j ∈ insert i S, q j) ≤
        slope (q i)*(meanH w M (insert i S)+E-∑ j ∈ insert i S, q j) := by
      rcases e.eq_or_lt with h|h
      · rw [h]
      have ht' := strict_cut q (insert i S) r _ h (by
        intro j hj; rcases mem_insert.mp hj with rfl|hj
        · exact le_rfl
        exact hlo _ hj) hg
      apply mul_le_mul_of_nonneg_right h.le
      rw [ht']; exact sub_nonneg.mpr (hcut r hr (h.trans_le (slope_bd _).2))
    rw [sum_insert hi] at A ⊢
    have B' := clipped_bound _ _ _ _ (delta_bd w M S i).1 (delta_bd w M S i).2 (hq i)
    linarith

theorem threshold_bound (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (q : I → ℝ) (E R : ℝ) (he : 0 ≤ E)
    (hq : ∀ i, 2*(R-frozen w flag i) ≤ q i)
    (hcut : ∀ t, 0 ≤ t → t < 1 → ∑ i ∈ Upper q t, q i ≤ meanH w M (Upper q t)+E) :
    ∃ d : Ensemble B I, Full M d ∧ 2*R*meanH w M univ ≤ J w d+E := by
  obtain ⟨d,hd,h⟩ := quota_induction w M flag hp q E R he hq hcut univ 0
    le_rfl zero_le_one (fun i _ => (slope_bd _).1) (by simp)
  obtain ⟨hl,e⟩ := finish_ordered w M d hd
  exact ⟨d,hl,by simpa [e] using h⟩

#print axioms quota_induction
#print axioms threshold_bound
end Frankl204
