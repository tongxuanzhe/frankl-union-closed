import Ratio215

noncomputable section
namespace Frankl215
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
open Real Set

def gap (a z x : ℝ) := gh (a*x) - (el (a*z) / (a*el z)) * gh x

lemma d_gap {a z x : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (gap a z) ((el (a*z)/el z - el (a*x)/el x) * el x / (a*x^2)) x := by
  have he := el_pos hx
  have hx0 := hx.1
  have ha0 := ha.1
  unfold gap
  convert ((d_gh (small_mul ha hx)).comp x ((hasDerivAt_id' x).const_mul a)).sub
    ((d_gh hx).const_mul (el (a*z) / (a*el z))) using 1
  · rfl
  field_simp
  ring

lemma gap_min {a z x : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioc (0 : ℝ) 1) :
    gap a z z ≤ gap a z x := by
  have cont (w : ℝ) (hw : 0 < w) : ContinuousAt (gap a z) w :=
    ((gh_cont (mul_pos ha.1 hw)).comp (continuousAt_id.const_mul a)).sub
      ((gh_cont hw).const_mul (el (a*z) / (a*el z)))
  rcases le_total z x with h | h
  · refine deriv_inc h (fun w hw => (cont w (hz.1.trans_le hw.1)).continuousWithinAt) ?_
    intro w hw
    have h' : w ∈ Ioo (0 : ℝ) 1 := ⟨hz.1.trans hw.1, hw.2.trans_le hx.2⟩
    exact ⟨_, d_gap ha h', div_nonneg
      (mul_nonneg (sub_nonneg.mpr (ratio_fall ha hz h' hw.1.le)) (el_pos h').le)
      (mul_nonneg ha.1.le (sq_nonneg _))⟩
  · refine deriv_dec h (fun w hw => (cont w (hx.1.trans_le hw.1)).continuousWithinAt) ?_
    intro w hw
    have h' : w ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hw.1, hw.2.trans hz.2⟩
    exact ⟨_, d_gap ha h', div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ratio_fall ha h' hz hw.2.le))
        (el_pos h').le) (mul_nonneg ha.1.le (sq_nonneg _))⟩

lemma support_line {a z : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    ∃ b d : ℝ, binEntropy (a*z) = b * binEntropy z + d*z ∧
      ∀ x ∈ Icc (0 : ℝ) 1, b * binEntropy x + d*x ≤ binEntropy (a*x) := by
  rcases ha.1.eq_or_lt with h|h
  · subst a; exact ⟨0,0,by simp,fun _ _ => by simp⟩
  refine ⟨el (a*z) / el z, a * gap a z z, ?_, ?_⟩
  · have hp := hz.1
    have he := el_pos hz
    unfold gap gh
    field_simp
    ring
  intro x hx
  rcases hx.1.eq_or_lt with h0|h0
  · subst x; simp
  have l := gap_min (a := a) (x := x) ⟨h,ha.2⟩ hz ⟨h0,hx.2⟩
  have he := el_pos hz
  calc
    _ ≤ el (a*z)/el z * binEntropy x + a * gap a z x * x := by
      gcongr
    _ = _ := by
      unfold gap gh
      field_simp
      ring

def logmean (x : ℝ) := x / el x
def logmeanD (x : ℝ) := (el x - x / (1-x)) / (el x)^2

lemma el_lower {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    2*x ≤ (2-x)*el x := by
  have h0 := hx.1
  have h1 := hx.2
  have h : (fun t => el t - 2*t/(2-t)) 0 ≤ (fun t => el t - 2*t/(2-t)) x := by
    refine deriv_inc (f := fun t => el t - 2*t/(2-t)) h0.le ?_ ?_
    · intro y hy
      have hy' : y < 1 := hy.2.trans_lt h1
      exact (((d_el hy').continuousAt).sub ((continuousAt_id.const_mul (2:ℝ)).div
        (continuousAt_id.const_sub (2:ℝ)) (show (2:ℝ) - y ≠ 0 by linarith))).continuousWithinAt
    · intro t ht
      have ht' := ht.2.trans h1
      have h2 : 0 < 2-t := by linarith
      have h3 : 0 < 1-t := by linarith
      refine ⟨_, (d_el ht').sub (((hasDerivAt_id' t).const_mul (2:ℝ)).div
        ((hasDerivAt_id' t).const_sub (2:ℝ)) h2.ne'), ?_⟩
      field_simp
      nlinarith [sq_nonneg t]
  have hel : el 0 = 0 := by simp [el]
  simp only [hel, mul_zero, zero_div, sub_zero] at h
  have h' := (div_le_iff₀ (by linarith : 0 < 2-x)).mp (sub_nonneg.mp h)
  linarith

lemma d_logmean {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt logmean (logmeanD x) x := by
  unfold logmean logmeanD
  convert (hasDerivAt_id' x).div (d_el h.2) (el_pos h).ne' using 1
  ring

def logmeanDD (x : ℝ) := (2*x - (2-x)*el x) / ((1-x)^2 * (el x)^3)

lemma d2_logmean {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt logmeanD (logmeanDD x) x := by
  have hp := el_pos h
  have ha := sub_pos.mpr h.2
  unfold logmeanD logmeanDD
  convert ((d_el h.2).sub ((hasDerivAt_id' x).div
    ((hasDerivAt_id' x).const_sub (1:ℝ)) ha.ne')).div
    ((d_el h.2).pow 2) (sq_pos_of_pos hp).ne' using 1
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.div_apply]
  field_simp
  ring

theorem logmean_concave : ConcaveOn ℝ (Ioo (0:ℝ) 1) logmean := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := logmeanD)
    (f'' := logmeanDD) (convex_Ioo _ _) (fun _ h =>
      (d_logmean h).continuousAt.continuousWithinAt)
    (fun _ h => (d_logmean (interior_subset h)).hasDerivWithinAt)
    (fun _ h => (d2_logmean (interior_subset h)).hasDerivWithinAt) ?_
  intro x hx
  have h := interior_subset hx
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (el_lower h))
    (mul_nonneg (sq_nonneg _) (pow_nonneg (el_pos h).le 3))

def scaleK (x : ℝ) := logmean x + logmean (1-x)

lemma inward {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (h0 : 1-x ≤ y)
    (h1 : y ≤ x) : scaleK x ≤ scaleK y := by
  by_cases he : x = 1-x
  · rw [show y=x by linarith]
  have hp : 0 < 2*x-1 := by rcases ne_iff_lt_or_gt.mp he with h|h <;> linarith
  let a := (y-(1-x))/(2*x-1)
  let b := (x-y)/(2*x-1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h0) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h1) hp.le
  have ha' : a*(2*x-1)=y-(1-x) := div_mul_cancel₀ _ hp.ne'
  have hb' : b*(2*x-1)=x-y := div_mul_cancel₀ _ hp.ne'
  have heq : a+b=1 := by
    apply mul_right_cancel₀ hp.ne'
    rw [add_mul,ha',hb']; ring
  have h2 : 1-x ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  have h3 := logmean_concave.2 hx h2 ha hb heq
  have h4 := logmean_concave.2 h2 hx ha hb heq
  simp only [smul_eq_mul] at h3 h4
  rw [show a*x+b*(1-x)=y by nlinarith only [ha',heq,congrArg (fun t => t*x) heq]] at h3
  rw [show a*(1-x)+b*x=1-y by nlinarith only [ha',heq,congrArg (fun t => t*x) heq]] at h4
  unfold scaleK
  linarith only [h3, h4, congrArg (fun t => t*(logmean x + logmean (1-x))) heq]

lemma K_id {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    binEntropy x = (-log x) * el x * scaleK x := by
  have h0 := el_pos hx
  have h1 : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
  have hl : log x ≠ 0 := (log_neg hx.1 hx.2).ne
  have ee : el (1-x) = -log x := by simp [el]
  rw [entropy_write, scaleK, logmean, logmean, ee]
  field_simp
  ring

def rho (x : ℝ) := binEntropy (x*x) / (x * binEntropy x)

lemma sign_rho {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hs : 1-x ≤ x*x) :
    2 * el (x*x) * binEntropy x ≤ el x * binEntropy (x*x) := by
  have h2 := small_mul (a := x) ⟨hx.1,hx.2.le⟩ hx
  have h := inward hx hs (mul_le_of_le_one_right hx.1.le hx.2.le)
  have ht : 0 < -log x := neg_pos.mpr (log_neg hx.1 hx.2)
  rw [K_id hx, K_id h2, Real.log_mul hx.1.ne' hx.1.ne']
  have hu := el_pos hx
  have hv := el_pos h2
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2 * (-log x) * el x * el (x*x) by positivity)]

lemma d_rho {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt rho
      ((el x * binEntropy (x*x) - 2 * el (x*x) * binEntropy x) /
         (x * binEntropy x)^2) x := by
  have h2 := small_mul (a := x) ⟨hx.1,hx.2.le⟩ hx
  have h := binEntropy_pos hx.1 hx.2
  unfold rho
  have hs : HasDerivAt (fun t : ℝ => t*t) (1*x+x*1) x :=
    (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  have hf : HasDerivAt (fun t : ℝ => binEntropy (t*t))
      ((log (1-x*x)-log (x*x))*(1*x+x*1)) x := by
    have he : HasDerivAt binEntropy (log (1-x*x)-log (x*x)) ((fun t : ℝ => t*t) x) :=
      hasDerivAt_binEntropy h2.1.ne' h2.2.ne
    exact he.comp (h := fun t : ℝ => t*t) x hs
  convert hf.div
    ((hasDerivAt_id' x).mul (hasDerivAt_binEntropy hx.1.ne' hx.2.ne))
    (mul_pos hx.1 h).ne' using 1
  simp only [Pi.mul_apply]
  rw [entropy_write x, entropy_write (x*x), el, el, Real.log_mul hx.1.ne' hx.1.ne']
  ring

theorem rho_mono {x y : ℝ} (hx : 0 < x) (hy : y < 1)
    (hs : 1-x ≤ x*x) (hxy : x ≤ y) : rho x ≤ rho y := by
  have sub : Icc x y ⊆ Ioo (0:ℝ) 1 :=
    fun _ hz => ⟨hx.trans_le hz.1, hz.2.trans_lt hy⟩
  refine deriv_inc hxy
    (fun z hz => (d_rho (sub hz)).continuousAt.continuousWithinAt) ?_
  intro z hz'
  have hz := sub (Ioo_subset_Icc_self hz')
  refine ⟨_, d_rho hz, div_nonneg (sub_nonneg.mpr (sign_rho hz ?_)) (sq_nonneg _)⟩
  nlinarith [hz'.1, hz.1]

theorem entropy_ratio {x y : ℝ} (hx : 0 < x) (hy : y < 1)
    (hs : 1-x ≤ x*x) (hxy : x ≤ y) :
    rho x * y * binEntropy y ≤ binEntropy (y*y) := by
  have hy0 := hx.trans_le hxy
  have he := (le_div_iff₀ (mul_pos hy0 (binEntropy_pos hy0 hy))).mp
    (rho_mono hx hy hs hxy)
  rwa [mul_assoc]

variable {ι : Type*} [Fintype ι]

lemma average_line {w X : ι → ℝ} {q z a : ℝ}
    (hp : ∀ i, 0 ≤ w i) (hx : ∀ i, X i ∈ Icc (0:ℝ) 1)
    (hm : ∑ i, w i*X i = q) (hz : z ∈ Ioo (0:ℝ) 1)
    (he : ∑ i, w i*binEntropy (X i) = q * gh z)
    (ha : a ∈ Icc (0:ℝ) 1) :
    (q/z)*binEntropy (a*z) ≤ ∑ i, w i * binEntropy (a * X i) := by
  obtain ⟨b,d,hz',hd⟩ := support_line ha hz
  calc
    _ = b*(∑ i, w i*binEntropy (X i)) + d*(∑ i, w i*X i) := by
      rw [hz', he, hm, gh]
      have h0 := hz.1
      field_simp
    _ = ∑ i, w i*(b*binEntropy (X i)+d*X i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hd _ (hx i)) (hp i)

lemma average_twice {w X : ι → ℝ} {q z : ℝ}
    (hp : ∀ i, 0 ≤ w i) (hx : ∀ i, X i ∈ Icc (0:ℝ) 1)
    (hm : ∑ i, w i*X i = q) (hz : z ∈ Ioo (0:ℝ) 1)
    (hq : 0 < q) (he : ∑ i, w i*binEntropy (X i) = q * gh z) :
    (q/z)^2*binEntropy (z*z) ≤ ∑ i, w i*(∑ j, w j * binEntropy (X i * X j)) := by
  have h0 := hz.1
  have h1 := average_line hp hx hm hz he (show z ∈ Icc (0:ℝ) 1 from ⟨hz.1.le,hz.2.le⟩)
  calc
    _ = (q/z)*((q/z)*binEntropy (z*z)) := by ring
    _ ≤ (q/z)*(∑ i, w i*binEntropy (z*X i)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm, mul_comm z (X i)]
      exact mul_le_mul_of_nonneg_left (average_line hp hx hm hz he (hx i)) (hp i)

theorem sharp_independent {w X : ι → ℝ} {q : ℝ}
    (hp : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) (hm : ∑ i, w i*X i = q)
    (hq : q ∈ Ioo (0:ℝ) 1) (ht : 1-q ≤ q*q) :
    (binEntropy (q*q) / binEntropy q) * (∑ i, w i * binEntropy (X i)) ≤
      ∑ i, w i*(∑ j, w j * binEntropy (X i * X j)) := by
  let m := ∑ i, w i * binEntropy (X i)
  have hq0 := hq.1
  have hnon : 0 ≤ m := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i) (binEntropy_nonneg (hx i).1 (hx i).2)
  have hc := strictConcave_binEntropy.concaveOn.le_map_sum
    (fun i _ => hp i) hn (fun i _ => hx i)
  simp only [smul_eq_mul, hm] at hc
  rcases hnon.eq_or_lt with h | h
  · change 0 = ∑ i, w i * binEntropy (X i) at h
    rw [← h, mul_zero]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hp i) ?_
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (binEntropy_nonneg
      (mul_nonneg (hx i).1 (hx j).1)
      ((mul_le_of_le_one_right (hx i).1 (hx j).2).trans (hx i).2))
  have hcont : ContinuousOn gh (Icc q 1) :=
    fun _ ht' => (gh_cont (hq0.trans_le ht'.1)).continuousWithinAt
  have he0 : gh 1 = 0 := by simp [gh]
  have hpos : 0 < m/q := div_pos h hq0
  have hh : m/q ∈ Icc (gh 1) (gh q) :=
    ⟨he0.le.trans hpos.le, div_le_div_of_nonneg_right hc hq0.le⟩
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hq.2.le hcont hh
  have hz0 := hq0.trans_le hz.1
  have hz1 : z < 1 := lt_of_le_of_ne hz.2 (by
    intro h'
    subst z
    linarith only [he,he0,hpos])
  have he' : m = q * gh z := by rw [he]; field_simp
  refine le_trans ?_ (average_twice hp hx hm ⟨hz0,hz1⟩ hq0 he')
  have ha := entropy_ratio hq0 hz1 ht hz.1
  have hb := binEntropy_pos hq0 hq.2
  calc
    _ = (q/z)^2*(rho q * z * binEntropy z) := by
      change (binEntropy (q*q) / binEntropy q) * m = _
      rw [he',gh,rho]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (sq_nonneg _)

#print axioms d_gap
#print axioms gap_min
#print axioms support_line
#print axioms el_lower
#print axioms d_logmean
#print axioms d2_logmean
#print axioms logmean_concave
#print axioms inward
#print axioms K_id
#print axioms sign_rho
#print axioms d_rho
#print axioms rho_mono
#print axioms entropy_ratio
#print axioms average_line
#print axioms average_twice
#print axioms sharp_independent
end Frankl215
