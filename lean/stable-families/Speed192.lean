import LogMean192
noncomputable section
open Real Set Filter Topology
namespace Frankl192
set_option maxHeartbeats 1500000

def asym (x : ℝ) := negMulLog x - negMulLog (1-x)

lemma asym_deriv {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt asym (-log x - log (1-x) - 2) x := by
  have a := hasDerivAt_negMulLog h.1.ne'
  have b := (hasDerivAt_negMulLog (sub_pos.mpr h.2).ne').comp x
    ((hasDerivAt_id' x).const_sub 1)
  convert a.sub b using 1
  · rfl
  ring

theorem asym_sign {x : ℝ} (h : x ∈ Icc (0:ℝ) (1/2)) : 0 ≤ asym x := by
  have inner : Ioo (0:ℝ) (1/2) ⊆ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩
  have hd : ∀ t ∈ Ioo (0:ℝ) (1/2), HasDerivAt (deriv asym)
      ((2*t-1)/(t*(1-t))) t := by
    intro t ht
    have u := (inner ht).1
    have v := sub_pos.mpr (inner ht).2
    have ev : deriv asym =ᶠ[𝓝 t] fun y => -log y - log (1-y) - 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds (inner ht)] with y hy
      exact (asym_deriv hy).deriv
    apply HasDerivAt.congr_of_eventuallyEq _ ev
    convert (((hasDerivAt_log u.ne').neg.sub
      (((hasDerivAt_id' t).const_sub 1).log v.ne')).sub_const 2) using 1
    field_simp
    ring
  have hc : ConcaveOn ℝ (Icc (0:ℝ) (1/2)) asym := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    · exact (continuous_negMulLog.sub (continuous_negMulLog.comp
        (continuous_const.sub continuous_id))).continuousOn
    · rw [interior_Icc]
      exact fun _ ht => (asym_deriv (inner ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [Function.iterate_succ_apply',Function.iterate_one,(hd t ht).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2])
        (mul_nonneg ht.1.le (sub_nonneg.mpr (inner ht).2.le))
  have h0 : asym 0 = 0 := by simp [asym,negMulLog]
  have h1 : asym (1/2) = 0 := by rw [asym,show (1:ℝ)-1/2=1/2 by norm_num, sub_self]
  have j := hc.2 (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2))
    (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2))
    (by linarith [h.2] : 0 ≤ 1-2*x) (by linarith [h.1] : 0 ≤ 2*x) (by ring)
  rw [h0,h1] at j
  simp [smul_eq_mul] at j
  rwa [show 2*x*(2:ℝ)⁻¹ = x by ring] at j

theorem prod_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt prodLog (asym x / (x*(1-x))) x := by
  have u := hx.1
  have v := sub_pos.mpr hx.2
  convert (hasDerivAt_log u.ne').neg.mul (tail_deriv hx.2) using 1
  · rfl
  simp only [asym,negMulLog,Pi.neg_apply,tailLog]
  field_simp
  ring

theorem prod_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    prodLog x ≤ prodLog y := by
  have inc : Icc x y ⊆ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨lt_of_lt_of_le hx h.1,by linarith [h.2]⟩
  apply mon_segment (d := fun t => asym t / (t*(1-t))) hxy
  · exact fun _ ht => (prod_deriv (inc ht)).continuousAt.continuousWithinAt
  · exact fun _ ht => prod_deriv (inc (Ioo_subset_Icc_self ht))
  · intro t ht
    have i := inc (Ioo_subset_Icc_self ht)
    exact div_nonneg (asym_sign ⟨i.1.le,ht.2.le.trans hy⟩)
      (mul_nonneg i.1.le (sub_nonneg.mpr i.2.le))

theorem speed_order {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (h : y ≤ 1-x) :
    speed y ≤ speed x := by
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨hy.trans_le hxy,by linarith⟩
  have uy : y ∈ Ioo (0:ℝ) 1 := ⟨hy,hxy.trans_lt hx.2⟩
  have p : prodLog y ≤ prodLog x := by
    by_cases ht : x ≤ 1/2
    · exact prod_mono _ _ hy hxy ht
    · have e : prodLog (1-x) = prodLog x := by
        simp only [prodLog,leftLog,tailLog,sub_sub_cancel]
        ring
      rw [← e]
      exact prod_mono _ _ hy h (by linarith)
  exact mul_le_mul p (slope_mono uy hx hxy) (slope_nn uy)
    (mul_pos (left_pos hx) (tail_pos hx)).le

def symMean (x : ℝ) := logMean x + logMean (1-x)
lemma reflect {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 1-x ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩

theorem sym_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt symMean (negSlope (1-x) - negSlope x) x := by
  convert (mean_deriv hx).add ((mean_deriv (reflect hx)).comp x
      ((hasDerivAt_id' x).const_sub 1)) using 1
  · rfl
  ring

theorem sym_order {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (h : y ≤ 1-x) :
    symMean y ≤ symMean x := by
  have s : ∀ t : ℝ, y ≤ t → t ≤ 1/2 → symMean y ≤ symMean t := by
    intro t ht hu
    have inc : Icc y t ⊆ Ioo (0:ℝ) 1 :=
      fun _ g => ⟨hy.trans_le g.1,by linarith [g.2]⟩
    apply mon_segment (d := fun x => negSlope (1-x) - negSlope x) ht
    · exact fun _ g => (sym_deriv (inc g)).continuousAt.continuousWithinAt
    · exact fun _ g => sym_deriv (inc (Ioo_subset_Icc_self g))
    · intro z hz
      have j := inc (Ioo_subset_Icc_self hz)
      exact sub_nonneg.mpr (slope_mono j (reflect j) (by linarith [hz.2]))
  by_cases hu : x ≤ 1/2
  · exact s x hxy hu
  · have h' := s (1-x) h (by linarith)
    simpa only [symMean,sub_sub_cancel,add_comm] using h'

#print axioms asym_sign
#print axioms prod_deriv
#print axioms prod_mono
#print axioms speed_order
#print axioms sym_deriv
#print axioms sym_order
end Frankl192
