import HalfArc204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


def bad (x : ℝ) (t : Bool) :=
  if t=true ∨ x ≤ 1/2 then (0:ℝ) else 1-bh x

theorem bad_nn (x : ℝ) (t : Bool) : 0 ≤ bad x t := by
  unfold bad; split
  · exact le_rfl
  exact sub_nonneg.mpr (bh_max x)

theorem bh_flip (x : ℝ) : bh (1-x) = bh x := by rw [bh,bh,binEntropy_one_sub]

theorem bad_pay {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) (t : Bool) :
    (shortfall x t)^2 ≤ 4 * bad x t := by
  unfold bad
  split
  · rename_i h; simp [free_bit hx hy h]
  rename_i h
  have he : 1/2 < x := lt_of_not_ge (fun hf => h (.inr hf))
  have hg := arc_bound (sub_nonneg.mpr hy) (show 1-x ≤ 1/2 by linarith)
  rw [bh_flip] at hg
  have hp := bh_nn hx hy
  have g := pow_le_pow_left₀ (show 0 ≤ bh x + 2*(1-x) by linarith) hg 2
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ 2*(1-x) by linarith)] at g
  have hh : t=false := Bool.eq_false_iff.mpr fun ht => h (.inl ht)
  rw [shortfall,hh,show mark false=0 by rfl, sub_zero,max_eq_right (by linarith [bh_max x])]
  linarith only [g]

variable {I : Type*} [Fintype I] [DecidableEq I]

inductive ReadCost (flag : I → Bool) : Finset I → Law (Row I) → ℝ → Prop where
  | done (m : Law (Row I)) : ReadCost flag ∅ m 0
  | node (s : Finset I) (i : I) (hi : i ∉ s) (d : Law Bool)
      (k : Bool → Law (Row I)) (h : Answers i k) (D : Bool → ℝ)
      (tail : ∀ z, ReadCost flag s (k z) (D z)) :
      ReadCost flag (insert i s) (d.bind k) (bad (d.w true) (flag i)+d.av D)

theorem cost_query {flag : I → Bool} {s : Finset I} {m : Law (Row I)} {D : ℝ}
    (h : ReadCost flag s m D) : ∃ C, Queries flag s m C ∧ C ≤ 4*D := by
  induction h with
  | done m => exact ⟨0,.done m,by simp⟩
  | node s i hi d k h D _ ih =>
    choose C hv hc using ih
    refine ⟨_,.node s i hi d k h C hv,?_⟩
    have h1 := d.av_mono hc
    rw [Law.av_mul] at h1
    rw [mul_add]; exact add_le_add (bad_pay (d.nn _) (law_max d _) _) h1

#print axioms bad_nn
#print axioms bh_flip
#print axioms bad_pay
#print axioms cost_query
end Frankl204
