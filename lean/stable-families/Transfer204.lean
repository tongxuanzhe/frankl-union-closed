import Loss204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


theorem gap_algebra (H0 L D k : ℝ) (hk : 0 ≤ k) (hm : k ≤ 1/2) (hd : 0 ≤ D)
    (hl : 0 ≤ L) (hh : L ≤ H0) (h : 2*(1/2+k)*L ≤ H0 + 2*√(L*D)) :
    k^2*H0 ≤ H0-L+D := by
  have hp : 0 ≤ H0 := hl.trans hh
  rcases hp.eq_or_lt with he|he
  · rw [←he] at hh ⊢; nlinarith
  let a := H0-L
  have hn : 0 ≤ a := sub_nonneg.mpr hh
  have g : k*H0 ≤ a+√(L*D) := by
    dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr hm) hn]
  have gg := pow_le_pow_left₀ (mul_nonneg hk hp) g 2
  have cs : (a+√(L*D))^2 ≤ (a+L)*(a+D) := by
    have hy : 2*√(L*D) ≤ L+D := by
      rw [Real.sqrt_mul hl]
      nlinarith [sq_nonneg (√L-√D),Real.sq_sqrt hl,Real.sq_sqrt hd]
    nlinarith [mul_le_mul_of_nonneg_left hy hn,Real.sq_sqrt (mul_nonneg hl hd)]
  rw [show a+L=H0 by unfold a; ring] at cs
  apply le_of_mul_le_mul_right _ he
  change (k^2*H0)*H0 ≤ (a+D)*H0
  nlinarith

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

theorem transfer (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (F : Finset (Row I)) (hn : F.Nonempty) (hc : Closed F) (hm : InFamily M F)
    (D : B → ℝ) (R : ℝ) (hr : ∀ i, R ≤ w.av (fun b => rate (M b) i))
    (ht : ∀ b, ReadCost (flag b) univ (M b) (D b)) :
    2*R*meanH w M univ ≤ log (F.card : ℝ)/log 2 + 2 * √(meanH w M univ * w.av D) := by
  choose C hv hq using (fun b => cost_query (ht b))
  have hs := adaptive_cap w M flag hp F hn hc hm C R hr hv
  have hu := w.av_mono hq
  rw [Law.av_mul] at hu
  have hg : 0 ≤ meanH w M univ := by
    apply w.av_nn; intro b
    rw [H_self]
    apply Law.av_nn; intro a
    apply div_nonneg _ log2p.le; apply neg_nonneg.mpr
    exact Real.log_nonpos (Law.nn ..) (law_max ..)
  apply hs.trans; apply add_le_add le_rfl
  apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu hg)).trans_eq
  rw [mul_left_comm _ 4, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [show √(4:ℝ)=2 by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 4 by norm_num),Real.sqrt_nonneg (4:ℝ)]]

theorem barrier (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (F : Finset (Row I)) (hn : F.Nonempty) (hc : Closed F) (hm : InFamily M F)
    (D : B → ℝ) (k : ℝ) (hr : ∀ i, 1/2+k ≤ w.av (fun b => rate (M b) i))
    (ht : ∀ b, ReadCost (flag b) univ (M b) (D b)) (hk : 0 ≤ k) (hmax : k ≤ 1/2) :
    k^2*(log (F.card : ℝ)/log 2) ≤ log (F.card : ℝ)/log 2-meanH w M univ+w.av D := by
  have hd (b) : 0 ≤ D b := by
    obtain ⟨C,hq,hc'⟩ := cost_query (ht b)
    obtain ⟨a,e,h⟩ := account_of_tree hq
    have h1 := (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (e i))).trans h.paid
    linarith
  apply gap_algebra _ _ _ _ hk hmax (w.av_nn hd) _ _
    (transfer w M flag hp F hn hc hm D (1/2+k) hr ht)
  · apply w.av_nn; intro b; rw [H_self]
    apply Law.av_nn; intro a
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (Law.nn ..) (law_max ..))) log2p.le
  apply w.av_le; intro b; rw [full_cut]
  exact H_bd _ _ _ hn (hm b)

#print axioms gap_algebra
#print axioms transfer
#print axioms barrier
end Frankl204
