import Allocate204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I]

def shortfall (x : ℝ) (t : Bool) := max 0 (2*(x - mark t)-bh x)

theorem law_max {A : Type*} [Fintype A] (d : Law A) (x : A) : d.w x ≤ 1 := by
  exact (single_le_sum (f:=d.w) (s:=univ) (fun a _ => d.nn a) (mem_univ x)).trans_eq d.one

theorem branch (s : Finset I) (flag : I → Bool) (i : I) (hi : i ∉ s)
    (d : Law Bool) (k : Bool → Law (Row I)) (h : Answers i k)
    (a e : Bool → I → ℝ) (D : Bool → ℝ) (hc : ∀ z, Account s (k z) flag (a z) (e z) (D z)) :
    Account (insert i s) (d.bind k) flag (grow i (bh (d.w true)) d a)
      (grow i (shortfall (d.w true) (flag i)) d e)
      ((shortfall (d.w true) (flag i))^2+d.av D) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [grow,update_self]
      exact ⟨bh_nn (d.nn _) (law_max d _),bh_max _⟩
    have hn : j ≠ i := fun he => hi (he ▸ hj)
    rw [grow,update_of_ne hn]
    exact ⟨d.av_nn (fun z => ((hc z).range j hj).1),d.av_le (fun z => ((hc z).range j hj).2)⟩
  · intro j hj
    rcases mem_insert.mp hj with h0|hj
    · subst j; rw [grow,grow,update_self,update_self,branch_rate _ _ _ h]
      unfold shortfall
      linarith [le_max_right (0 : ℝ) (2*(d.w true-mark (flag i))-bh (d.w true))]
    have hn : j ≠ i := fun he => hi (he ▸ hj)
    rw [grow,grow,update_of_ne hn,update_of_ne hn]
    have hv := d.av_mono fun z => (hc z).cover j hj
    simp only [Law.av_mul,Law.av_sub,Law.const_av,Law.av_add] at hv
    simpa only [rate,Law.bind_av] using hv
  · rw [grow_insert _ _ _ _ _ hi,branch_entropy i d k h]
    exact congrArg (bh (d.w true) + ·) (d.av_congr fun z => (hc z).total)
  · intro t ht
    by_cases h0 : i ∈ t
    · have ht' : t.erase i ⊆ s := by
        intro j hj
        exact (mem_insert.mp (ht (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      conv_lhs => rw [←insert_erase h0]
      conv_rhs => rw [←insert_erase h0]
      rw [grow_insert _ _ _ _ _ (notMem_erase _ _),branch_entropy i d k h]
      exact add_le_add le_rfl (d.av_mono fun z => (hc z).feasible _ ht')
    have ht' : t ⊆ s := by
      intro j hj
      exact (mem_insert.mp (ht hj)).resolve_left (fun he => h0 (he ▸ hj))
    rw [grow_sum _ _ _ _ _ h0]
    exact (d.av_mono fun z => (hc z).feasible _ ht').trans (H_mix d k (cut t))
  exact (grow_sq _ _ _ _ _ hi).trans
    (add_le_add le_rfl (d.av_mono fun z => (hc z).paid))

#print axioms law_max
#print axioms branch
end Frankl204
