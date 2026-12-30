import Support192
noncomputable section
open Real Set Filter Topology
namespace Frankl192
set_option maxHeartbeats 1500000


def channelSlope (c x : ℝ) := logMean x / logMean (c*x)

variable {x y t c : ℝ}

lemma scale_ok (hc : c ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    c*x ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos hc.1 hx.1,(mul_le_of_le_one_left hx.1.le hc.2.le).trans_lt hx.2⟩

theorem mean_decreasing (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (hxy : x ≤ y) : logMean y ≤ logMean x := by
  apply descent_point hxy
  intro t ht
  have a := between hx hy ht
  exact ⟨_,mean_deriv a,neg_nonpos.mpr (slope_nn a)⟩

theorem channel_decreasing (hc : c ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (hxy : x ≤ y) :
    channelSlope c y ≤ channelSlope c x := by
  apply descent_point hxy
  intro t ht
  have a := between hx hy ht
  have h := scale_ok hc a
  have k : c*t ≤ t := mul_le_of_le_one_left a.1.le hc.2.le
  refine ⟨_,(mean_deriv a).div ((mean_deriv h).comp t
    ((hasDerivAt_id' t).const_mul c)) (logMean_pos h).ne',?_⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have s : negSlope (c*t)*c ≤ negSlope t :=
    (mul_le_of_le_one_right (slope_nn h) hc.2.le).trans (slope_mono h a k)
  have m := mul_le_mul (mean_decreasing h a k) s
    (mul_nonneg (slope_nn h) hc.1.le) (logMean_pos h).le
  change -negSlope t * logMean (c*t) - logMean t * (-negSlope (c*t) * (c*1)) ≤ 0
  linarith

theorem channel_deriv (hc : c ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => rate (c*t)) (channelSlope c x * (-(tailLog x)/x^2)) x := by
  have p := tail_pos hx
  have u := hx.1
  have v := hc.1
  have w := tail_pos (scale_ok hc hx)
  convert (rate_deriv (scale_ok hc hx)).comp x ((hasDerivAt_id' x).const_mul c) using 1
  · rfl
  simp only [channelSlope,logMean,mul_one]
  field_simp

theorem channel_tangent (hc : c ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    rate (c*t) + channelSlope c t * (rate x - rate t) ≤ rate (c*x) := by
  let f := fun y => rate (c*y) - channelSlope c t * rate y
  let d := fun y => (channelSlope c y - channelSlope c t)*(-(tailLog y)/y^2)
  have hd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt f (d y) y := by
    intro y hy
    convert (channel_deriv hc hy).sub ((rate_deriv hy).const_mul (channelSlope c t)) using 1
    dsimp [d]
    ring
  have u : f t ≤ f x := by
    rcases le_total x t with h|h
    · apply descent_point h
      intro y hy
      have a := between (show x ∈ Ioo (0:ℝ) 1 from ⟨hx.1,h.trans_lt ht.2⟩) ht hy
      have b := channel_decreasing hc a ht hy.2
      exact ⟨_,hd y a, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (tail_pos a).le) (sq_nonneg _))⟩
    · apply mon_segment (d := d) h
      · intro y hy
        have v : 0 < y := ht.1.trans_le hy.1
        have w := hc.1
        exact ((binEntropy_continuous.continuousAt.comp
          (continuousAt_const.mul continuousAt_id)).div
          (continuousAt_const.mul continuousAt_id) (mul_pos w v).ne' |>.sub
          (continuousAt_const.mul (binEntropy_continuous.continuousAt.div
            continuousAt_id v.ne'))).continuousWithinAt
      · exact fun y hy => hd y ⟨ht.1.trans hy.1,hy.2.trans_le hx.2⟩
      · intro y hy
        have a : y ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hy.1,hy.2.trans_le hx.2⟩
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (channel_decreasing hc ht a hy.1.le))
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (tail_pos a).le) (sq_nonneg _))
  dsimp [f] at u
  linarith

lemma entropy_rate (x : ℝ) : x*rate x = binEntropy x := by
  by_cases h : x = 0
  · simp [h]
  · unfold rate
    field_simp

theorem channel_linear (hc : c ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    (c*rate (c*t) - c*channelSlope c t*rate t)*x +
     c*channelSlope c t*binEntropy x ≤ binEntropy (c*x) := by
  rcases eq_or_lt_of_le hx.1 with j|j
  · simp [← j]
  · have w := mul_le_mul_of_nonneg_left
      (channel_tangent hc ht ⟨j,hx.2⟩) (mul_pos hc.1 j).le
    rw [entropy_rate] at w
    rw [← entropy_rate x]
    linarith

#print axioms channel_decreasing
#print axioms channel_deriv
#print axioms channel_tangent
#print axioms channel_linear
end Frankl192
