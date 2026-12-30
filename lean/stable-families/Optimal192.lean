import Mathlib.Analysis.Convex.Jensen
import Tensor192
noncomputable section
open Real Set Filter Topology
namespace Frankl192
set_option maxHeartbeats 1500000


theorem root_over {n : ℕ} (_hn : 0 < n) {q : ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) (hb : q^n ≤ 1-q) :
    ∃ r ∈ Ioo (0:ℝ) 1, r^n = 1-r ∧ q ≤ r := by
  let f := fun t : ℝ => t^n + t
  have hc : ContinuousOn f (Icc q 1) := by unfold f; fun_prop
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc hq.2.le hc
    (show (1:ℝ) ∈ Icc (f q) (f 1) from ⟨by dsimp [f]; linarith,by simp [f]⟩)
  have u := hq.1.trans_le hr.1
  dsimp [f] at er
  exact ⟨r,⟨u,by linarith [pow_pos u n]⟩,by linarith,hr.1⟩

theorem limited_intercept {n : ℕ} (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) (hb : q^n ≤ 1-q) :
    binEntropy (q^n) ≤ (n:ℝ)*tailLog (q^n)/tailLog q * binEntropy q := by
  obtain ⟨r,hr,e,j⟩ := root_over hn hq hb
  have h := support hn hr e hq j hr
  have a := slope_decreasing hn hq hr j e.le
  have v : powerRate n q ≤ powerSlope n q * rate q := by
    linarith [threshold_slope hn hr e,mul_le_mul_of_nonneg_right a (rate_pos hr).le]
  have k := mul_le_mul_of_nonneg_left v (pow_pos hq.1 n).le
  rw [scaled_slope hn hq] at k
  have w := hq.1
  have b := tail_pos hq
  unfold powerRate rate at k
  field_simp at k ⊢
  linarith

namespace Data
open Finset
variable {ι : Type*} (d : Data ι)

theorem ent_le (h : ∑ i ∈ d.s, d.w i = 1) :
    d.ent ≤ binEntropy d.mean := by
  simpa only [ent,mean,smul_eq_mul] using
    (Real.strictConcave_binEntropy.concaveOn.le_map_sum d.wnn h d.legal)

theorem ent_nn : 0 ≤ d.ent :=
  sum_nonneg fun i hi => mul_nonneg (d.wnn i hi)
    (binEntropy_nonneg (d.legal i hi).1 (d.legal i hi).2)

theorem joint_nn (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    0 ≤ d.joint n a := by
  induction n generalizing a with
  | zero => exact binEntropy_nonneg ha.1 ha.2
  | succ n ih =>
    rw [joint]
    apply sum_nonneg
    intro i hi
    have u := d.legal i hi
    exact mul_nonneg (d.wnn i hi)
      (ih ⟨mul_nonneg ha.1 u.1,(mul_le_of_le_one_left u.1 ha.2).trans u.2⟩)

theorem pick_rate (h : ∑ i ∈ d.s, d.w i = 1)
    (hm : d.mean ∈ Ioo (0:ℝ) 1) (he : 0 < d.ent) :
    ∃ t ∈ Ioo (0:ℝ) 1, d.mean ≤ t ∧ d.ent = d.mean*rate t := by
  let f := fun t => d.mean * rate t
  have hc : ContinuousOn f (Icc d.mean 1) :=
    continuousOn_const.mul (binEntropy_continuous.continuousOn.div continuousOn_id
      (fun _ hu => (hm.1.trans_le hu.1).ne'))
  have j : f 1 = 0 := by simp [f,rate]
  have w : f d.mean = binEntropy d.mean := entropy_rate _
  have b : d.ent ∈ Icc (f 1) (f d.mean) := by
    rw [j,w]
    exact ⟨he.le,d.ent_le h⟩
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc' hm.2.le hc b
  have u : t < 1 := by
    rcases ht.2.eq_or_lt with v|v
    · rw [v,j] at e
      linarith
    · exact v
  exact ⟨t,⟨hm.1.trans_le ht.1,u⟩,ht.1,e.symm⟩

theorem contraction {n : ℕ} (hn : 0 < n) (h : ∑ i ∈ d.s, d.w i = 1)
    (hm : d.mean ∈ Ioo (0:ℝ) 1) (hb : d.mean^n ≤ 1-d.mean) :
    binEntropy (d.mean^n) - d.joint n 1 ≤ ((n:ℝ)*tailLog (d.mean^n)/tailLog d.mean) *
      (binEntropy d.mean - d.ent) := by
  rcases (d.ent_nn).eq_or_lt with u|u
  · rw [← u,sub_zero]
    linarith [limited_intercept hn hm hb,d.joint_nn n (right_mem_Icc.mpr zero_le_one)]
  obtain ⟨t,ht,_,e⟩ := d.pick_rate h hm u
  obtain ⟨r,hr,er,k⟩ := root_over hn hm hb
  exact d.correlation_ratio hn hm ht e hr er k

theorem expansion {n : ℕ} (hn : 0 < n) (h : ∑ i ∈ d.s, d.w i = 1)
    (hm : d.mean ∈ Ioo (0:ℝ) 1) (hb : 1-d.mean ≤ d.mean^n) :
    d.ent * binEntropy (d.mean^n) ≤ d.joint n 1 * binEntropy d.mean := by
  rcases (d.ent_nn).eq_or_lt with u|u
  · rw [← u,zero_mul]
    exact mul_nonneg (d.joint_nn n (right_mem_Icc.mpr zero_le_one))
      (binEntropy_pos hm.1 hm.2).le
  obtain ⟨t,ht,j,e⟩ := d.pick_rate h hm u
  exact d.ratio_upper_range hn hm ht e j hb

#print axioms root_over
#print axioms limited_intercept
#print axioms ent_le
#print axioms joint_nn
#print axioms pick_rate
#print axioms contraction
#print axioms expansion
end Data
end Frankl192
