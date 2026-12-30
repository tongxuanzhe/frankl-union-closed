import Water213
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

theorem entropy_slope {p q s : ℝ} (hp : 0 < p) (e : p+q=1)
    (ord : p ≤ q) (hs : 0 ≤ s) (hs' : s ≤ p) :
    entropy2 p q * s ≤ q*entropy2 s (1-s) := by
  have cv : ConvexOn ℝ (Set.Ici 0) hlog := Real.convexOn_mul_log
  have hz : (0:ℝ) ∈ Set.Ici (0:ℝ) := by simp
  have ho : (1:ℝ) ∈ Set.Ici (0:ℝ) := by simp
  have h1 : p ∈ Set.Ici (0:ℝ) := hp.le
  have h2 : q ∈ Set.Ici (0:ℝ) := hp.le.trans ord
  have a := div_nonneg hs hp.le
  have b : 0 ≤ 1-s/p := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have u : s/p + (1-s/p) = 1 := by ring
  have c := cv.2 h1 hz a b u
  have d := cv.2 h2 ho a b u
  have one : hlog 1 = 0 := by simp [hlog]
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one,one,hlog_zero,div_mul_cancel₀ _ hp.ne'] at c d
  rw [show s/p*q+(1-s/p) = 1-s by rw [show q=1-p by linarith]; field_simp; ring] at d
  have h := mul_le_mul_of_nonneg_left (add_le_add c d) hp.le
  rw [←mul_add, ←mul_assoc, mul_div_cancel₀ _ hp.ne'] at h
  have r : hlog s + hlog (1-s) ≤ 0 := add_nonpos (hlog_nonpos hs (by linarith))
    (hlog_nonpos (by linarith) (by linarith))
  unfold entropy2
  linarith only [h,mul_le_mul_of_nonpos_right ord r]

theorem below_level {x : I → ℝ} {V : Finset I} {p q b : ℝ}
    (hp : 0 < p) (e : p+q=1) (ord : p ≤ q) (hx : ∀ i ∈ V, 0 ≤ x i)
    (mass : b + (∑ i ∈ V, x i) = 1) (low : (∑ i ∈ V, x i) ≤ p) :
    p * (-(hlog b + ∑ i ∈ V, hlog (x i))) + entropy2 p q * (1-b) ≤
      -(hlog b + ∑ i ∈ V, hlog (x i)) := by
  have h := entropy_slope hp e ord (sum_nonneg hx) low
  rw [show 1 - (∑ i ∈ V, x i) = b by linarith,
    show (∑ i ∈ V, x i) = 1-b by linarith] at h
  have m := total_hlog hx
  rw [show (∑ i ∈ V, x i) = 1-b by linarith] at m
  unfold entropy2 at *
  linarith only [h,mul_le_mul_of_nonneg_left m (hp.le.trans ord),
    congrArg (fun t => t*(hlog b + ∑ i ∈ V, hlog (x i))) e]

#print axioms entropy_slope
#print axioms below_level
end Frankl213
