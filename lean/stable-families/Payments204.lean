import Support204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem pay (a e : I → ℝ) (L D : ℝ) (hl : ∑ i, a i=L)
    (hd : ∑ i, e i ^ 2 ≤ D) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∑ i, a i * e i ≤ √(L*D) := by
  have h : (∑ i, a i^2) ≤ L := by
    apply le_trans _ hl.le
    apply sum_le_sum; intro i _
    rw [sq]; exact mul_le_of_le_one_right (ha i).1 (ha i).2
  have h0 : 0 ≤ L := (sum_nonneg (s:=univ) (fun i _ => (ha i).1)).trans_eq hl
  have g := (sum_mul_sq_le_sq_mul_sq univ a e).trans
    (mul_le_mul h hd (sum_nonneg (fun i _ => sq_nonneg _)) h0)
  exact (le_abs_self _).trans (by rw [←Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt g)

omit [DecidableEq I] in
theorem enough (c a e : I → ℝ) (L D R : ℝ) (hl : ∑ i, a i=L)
    (hd : ∑ i, e i ^ 2 ≤ D) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (he : ∀ i, 2*(R-c i) ≤ a i+e i) :
    2*R*L ≤ (∑ i, term (c i) (a i)) + √(L*D) := by
  apply le_trans _ (add_le_add le_rfl (pay a e L D hl hd ha))
  rw [←hl,mul_sum,←sum_add_distrib]
  apply sum_le_sum; intro i _
  unfold term
  nlinarith [mul_le_mul_of_nonneg_right (he i) (ha i).1]

variable {B : Type*} [Fintype B] [DecidableEq B]

theorem robust (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (a e : I → ℝ) (D R : ℝ) (hl : ∑ i, a i=meanH w M univ)
    (hd : ∑ i, e i ^ 2 ≤ D) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (he : ∀ i, 2*(R-frozen w flag i) ≤ a i+e i)
    (hbase : ∀ S, ∑ i ∈ S, a i ≤ meanH w M S) :
    ∃ d : Ensemble B I, Full M d ∧
      2*R*meanH w M univ ≤ J w d+ √(meanH w M univ*D) := by
  have hg (i) : 0 ≤ a i+frozen w flag i :=
    add_nonneg (ha i).1 (w.av_nn fun _ => mark_nn _)
  have hu (i) : a i+frozen w flag i ≤ 2 := by
    have h : frozen w flag i ≤ 1 := w.av_le fun _ => mark_le _
    linarith [(ha i).2]
  obtain ⟨d,hd',h⟩ := lower_bound w M flag hp a 0 2 le_rfl (by norm_num)
    (fun S => by simpa using hbase S) hg hu
  simp only [mul_zero,add_zero] at h
  exact ⟨d,hd',(enough _ a e _ D R hl hd ha he).trans (add_le_add h le_rfl)⟩

#print axioms pay
#print axioms enough
#print axioms robust
end Frankl204
