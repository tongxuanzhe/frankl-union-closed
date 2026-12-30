import Payments204
import Tree204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

theorem adaptive_union (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (D : B → ℝ) (R : ℝ) (hr : ∀ i, R ≤ w.av (fun b => rate (M b) i))
    (ht : ∀ b, Queries (flag b) univ (M b) (D b)) :
    ∃ d : Ensemble B I, Full M d ∧
      2*R*meanH w M univ ≤ J w d + √(meanH w M univ * w.av D) := by
  choose a e hv using fun b => account_of_tree (ht b)
  apply robust w M flag hp (fun i => w.av fun b => a b i) (fun i => w.av fun b => e b i)
  · rw [←Law.av_sum]; exact w.av_congr fun b => (hv b).total
  · apply le_trans _ (w.av_mono (fun b => (hv b).paid))
    rw [Law.av_sum]; exact sum_le_sum fun i _ => w.av_sq (fun b => e b i)
  · intro i
    exact ⟨w.av_nn (fun b => ((hv b).range i (mem_univ _)).1),
      w.av_le fun b => ((hv b).range i (mem_univ _)).2⟩
  · intro i
    have h := w.av_mono (fun b => (hv b).cover i (mem_univ _))
    rw [Law.av_mul,Law.av_sub,Law.av_add] at h
    unfold frozen
    linarith [hr i]
  intro s; rw [←Law.av_sum]
  exact w.av_mono fun b => (hv b).feasible s (subset_univ s)

theorem adaptive_cap (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (F : Finset (Row I)) (hn : F.Nonempty) (hc : Closed F) (hm : InFamily M F)
    (D : B → ℝ) (R : ℝ) (hr : ∀ i, R ≤ w.av (fun b => rate (M b) i))
    (ht : ∀ b, Queries (flag b) univ (M b) (D b)) :
    2*R*meanH w M univ ≤ log (F.card : ℝ)/log 2 + √(meanH w M univ * w.av D) := by
  obtain ⟨d,hd,h⟩ := adaptive_union w M flag hp D R hr ht
  exact h.trans (add_le_add (support_bound w M d hd F hn hc hm) le_rfl)

theorem free_cap (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (F : Finset (Row I)) (hn : F.Nonempty) (hc : Closed F) (hm : InFamily M F)
    (R : ℝ) (hr : ∀ i, R ≤ w.av (fun b => rate (M b) i))
    (ht : ∀ b, Queries (flag b) univ (M b) 0) :
    2*R*meanH w M univ ≤ log (F.card : ℝ)/log 2 := by
  simpa [Law.const_av] using adaptive_cap w M flag hp F hn hc hm (fun _ => 0) R hr ht

#print axioms adaptive_union
#print axioms adaptive_cap
#print axioms free_cap
end Frankl204
