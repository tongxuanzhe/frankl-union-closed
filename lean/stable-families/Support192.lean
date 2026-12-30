import Slope192
noncomputable section
open Real Set Filter Topology
namespace Frankl192
set_option maxHeartbeats 1500000


variable {n : ℕ} {x y q r : ℝ}

lemma between (h : x ∈ Ioo (0:ℝ) 1) (h' : y ∈ Ioo (0:ℝ) 1) :
    Icc x y ⊆ Ioo (0:ℝ) 1 := fun _ hx => ⟨h.1.trans_le hx.1, hx.2.trans_lt h'.2⟩

lemma growth_point {a b : ℝ} {f : ℝ → ℝ} (ha : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ c, HasDerivAt f c t ∧ 0 ≤ c) : f a ≤ f b := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt f (deriv f t) t := by
    intro t ht
    obtain ⟨c,hc,_⟩ := h t ht
    rw [hc.deriv]
    exact hc
  apply mon_segment (d := deriv f) ha
  · exact fun _ ht => (hd _ ht).continuousAt.continuousWithinAt
  · exact fun _ ht => hd _ (Ioo_subset_Icc_self ht)
  · intro t ht
    obtain ⟨c,hc,hc'⟩ := h t (Ioo_subset_Icc_self ht)
    rw [hc.deriv]
    exact hc'

lemma descent_point {a b : ℝ} {f : ℝ → ℝ} (ha : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ c, HasDerivAt f c t ∧ c ≤ 0) : f b ≤ f a := by
  apply neg_le_neg_iff.mp
  apply growth_point (f := -f) ha
  intro t ht
  obtain ⟨c,hc,hc'⟩ := h t ht
  exact ⟨_,hc.neg,neg_nonneg.mpr hc'⟩

lemma below_power (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) : x^n ≤ x := by
  cases n with
  | zero => omega
  | succ m =>
    rw [pow_succ]
    exact mul_le_of_le_one_left hx.1.le (pow_le_one₀ hx.1.le hx.2.le)

theorem slope_decreasing (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (hxy : x ≤ y) (hu : y^n ≤ 1-y) :
    powerSlope n y ≤ powerSlope n x := by
  apply descent_point hxy
  intro t ht
  have a := between hx hy ht
  have b : t^n ≤ 1-t := by
    have h := pow_le_pow_left₀ a.1.le ht.2 n
    linarith [ht.2]
  have c := speed_order (pow_ok hn a).1 (below_power hn a) b
  refine ⟨_,slope_deriv_scaled hn a, div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.mpr c)) (mul_pos a.1 (left_pos a)).le⟩
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (logMean_pos a).le)
    (logMean_pos (pow_ok hn a)).le

theorem ratio_increasing (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (hxy : x ≤ y) (hu : 1-x ≤ x^n) :
    powerRatio n x ≤ powerRatio n y := by
  apply growth_point hxy
  intro t ht
  have a := between hx hy ht
  have b : 1-t ≤ t^n := by
    have h := pow_le_pow_left₀ hx.1.le ht.1 n
    linarith [ht.1]
  have c := sym_order (sub_pos.mpr a.2) b (by linarith [below_power hn a])
  rw [show symMean (1-t) = symMean t by rw [symMean,symMean,sub_sub_cancel,add_comm]] at c
  have e := (pow_ok hn a)
  refine ⟨_,ratio_deriv hn a, div_nonneg (mul_nonneg ?_ (sub_nonneg.mpr c)) ?_⟩
  · exact (mul_pos (mul_pos (tail_pos a) (tail_pos e)) (left_pos e)).le
  · exact mul_nonneg (mul_nonneg e.1.le (sq_nonneg _)) (sq_nonneg _)

theorem tangent_left (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (h : q ≤ x) (hx' : x^n ≤ 1-x) :
    powerRate n q + powerSlope n q * (rate x - rate q) ≤ powerRate n x := by
  let f := fun t => powerRate n t - powerSlope n q * rate t
  have u : f q ≤ f x := by
    apply growth_point h
    intro t ht
    have a := between hq hx ht
    have b : t^n ≤ 1-t := (pow_le_pow_left₀ a.1.le ht.2 n).trans (by linarith [ht.2])
    have m := slope_decreasing hn hq a ht.1 b
    refine ⟨_, (power_deriv hn a).sub ((rate_deriv a).const_mul (powerSlope n q)),?_⟩
    have j : -(tailLog t)/t^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (tail_pos a).le) (sq_nonneg _)
    exact sub_nonneg.mpr (mul_le_mul_of_nonpos_right m j)
  dsimp [f] at u
  linarith

theorem tangent_right (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (h : x ≤ q) (hq' : q^n ≤ 1-q) :
    powerRate n q + powerSlope n q * (rate x - rate q) ≤ powerRate n x := by
  let f := fun t => powerRate n t - powerSlope n q * rate t
  have u : f q ≤ f x := by
    apply descent_point h
    intro t ht
    have a := between hx hq ht
    have m := slope_decreasing hn a hq ht.2 hq'
    refine ⟨_, (power_deriv hn a).sub ((rate_deriv a).const_mul (powerSlope n q)),?_⟩
    have j : -(tailLog t)/t^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (tail_pos a).le) (sq_nonneg _)
    exact sub_nonpos.mpr (mul_le_mul_of_nonpos_right m j)
  dsimp [f] at u
  linarith

theorem threshold_slope (hn : 0 < n) (hr : r ∈ Ioo (0:ℝ) 1) (he : r^n = 1-r) :
    powerSlope n r * rate r = powerRate n r := by
  have l : tailLog r = n * leftLog r := by
    rw [tailLog,← he,log_pow,leftLog]; ring
  have u := hr.1
  have v := sub_pos.mpr hr.2
  have w := tail_pos hr
  rw [scaled_slope hn hr]
  simp only [powerRate,rate,he,binEntropy_one_sub,
      show tailLog (1-r) = leftLog r from by rw [tailLog,sub_sub_cancel,leftLog]]
  field_simp
  rw [l]

theorem support (hn : 0 < n) (hr : r ∈ Ioo (0:ℝ) 1) (he : r^n = 1-r)
    (hq : q ∈ Ioo (0:ℝ) 1) (h : q ≤ r) (hx : x ∈ Ioo (0:ℝ) 1) :
    powerRate n q + powerSlope n q * (rate x - rate q) ≤ powerRate n x := by
  rcases le_total x q with e|e
  · exact tangent_right hn hx hq e ((pow_le_pow_left₀ hq.1.le h n).trans (by linarith))
  rcases le_total x r with b|b
  · exact tangent_left hn hx hq e ((pow_le_pow_left₀ hx.1.le b n).trans (by linarith))
  have jt := tangent_left hn hr hq h he.le
  have rat := ratio_increasing hn hr hx b he.ge
  have ss : powerSlope n r = powerRatio n r :=
    (eq_div_iff (rate_pos hr).ne').mpr (threshold_slope hn hr he)
  have j : powerSlope n r * rate x ≤ powerRate n x := by
    rw [ss]
    exact (le_div_iff₀ (rate_pos hx)).mp rat
  have m := slope_decreasing hn hq hr h he.le
  have rt : rate x ≤ rate r := by
    apply descent_point b
    intro t ht
    have a := between hr hx ht
    exact ⟨_,rate_deriv a, div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (tail_pos a).le) (sq_nonneg _)⟩
  nlinarith only [jt,j,threshold_slope hn hr he,
    mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr rt)]

#print axioms slope_decreasing
#print axioms ratio_increasing
#print axioms tangent_left
#print axioms tangent_right
#print axioms threshold_slope
#print axioms support
end Frankl192
