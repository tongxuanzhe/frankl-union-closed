import Channel192
noncomputable section
open Real Set Filter Topology
namespace Frankl192
set_option maxHeartbeats 1500000


open Finset

structure Data (ι : Type*) where
  s : Finset ι
  w : ι → ℝ
  p : ι → ℝ
  wnn : ∀ i ∈ s, 0 ≤ w i
  legal : ∀ i ∈ s, p i ∈ Icc (0:ℝ) 1

namespace Data
variable {ι : Type*} (d : Data ι)

def mean := ∑ i ∈ d.s, d.w i*d.p i
def ent := ∑ i ∈ d.s, d.w i*binEntropy (d.p i)

def joint : ℕ → ℝ → ℝ
  | 0, a => binEntropy a
  | n+1, a => ∑ i ∈ d.s, d.w i * joint n (a*d.p i)

variable {t c : ℝ}

theorem one_input (hc : c ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : d.ent = d.mean*rate t) :
    (d.mean/t)*binEntropy (c*t) ≤ ∑ i ∈ d.s, d.w i*binEntropy (c*d.p i) := by
  rcases eq_or_lt_of_le hc.1 with h|h
  · simp [← h]
  rcases eq_or_lt_of_le hc.2 with v|v
  · rw [v,one_mul]
    simp only [one_mul]
    change _ ≤ d.ent
    rw [he]
    unfold rate
    exact le_of_eq (by ring)
  let b := c*channelSlope c t
  let a := c*rate (c*t) - b*rate t
  have g : ∑ i ∈ d.s, (a*(d.w i*d.p i)+b*(d.w i*binEntropy (d.p i))) ≤
      ∑ i ∈ d.s, d.w i*binEntropy (c*d.p i) := by
    apply sum_le_sum
    intro i hi
    have u := mul_le_mul_of_nonneg_left
      (channel_linear ⟨h,v⟩ ht (d.legal i hi)) (d.wnn i hi)
    dsimp [a,b]
    linarith
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at g
  change a*d.mean + b*d.ent ≤ _ at g
  rw [he] at g
  have e : d.mean/t * binEntropy (c*t) = a*d.mean + b*(d.mean * rate t) := by
    dsimp [a]
    rw [← entropy_rate (c*t)]
    have u := ht.1
    field_simp
    ring
  rw [e]
  exact g

theorem joint_bound (ht : t ∈ Ioo (0:ℝ) 1) (he : d.ent = d.mean*rate t)
    (n : ℕ) (hc : c ∈ Icc (0:ℝ) 1) :
    (d.mean/t)^n * binEntropy (c*t^n) ≤ d.joint n c := by
  have m : 0 ≤ d.mean :=
    sum_nonneg (fun i hi => mul_nonneg (d.wnn i hi) (d.legal i hi).1)
  induction n generalizing c with
  | zero => simp [joint]
  | succ n ih =>
    have a : c*t^n ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hc.1 (pow_nonneg ht.1.le _), (mul_le_of_le_one_left (pow_nonneg ht.1.le _) hc.2).trans
        (pow_le_one₀ ht.1.le ht.2.le)⟩
    rw [joint,pow_succ,pow_succ,← mul_assoc, mul_assoc ((d.mean/t)^n)]
    apply le_trans (mul_le_mul_of_nonneg_left (d.one_input a ht he)
      (pow_nonneg (div_nonneg m ht.1.le) n))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have v := d.legal i hi
    have u := mul_le_mul_of_nonneg_left
      (ih (show c*d.p i ∈ Icc (0:ℝ) 1 from
        ⟨mul_nonneg hc.1 v.1,(mul_le_of_le_one_left v.1 hc.2).trans v.2⟩)) (d.wnn i hi)
    rw [show c*t^n*d.p i = c*d.p i*t^n by ring]
    linarith

theorem sharp_scalar (ht : t ∈ Ioo (0:ℝ) 1) (he : d.ent = d.mean*rate t) (n : ℕ) :
    d.mean^n*powerRate n t ≤ d.joint n 1 := by
  have g := d.joint_bound ht he n (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)
  rw [one_mul,div_pow] at g
  unfold powerRate rate
  convert g using 1
  ring

theorem correlation_ratio {n : ℕ} (hn : 0 < n) (hm : d.mean ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : d.ent = d.mean*rate t)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hroot : r^n = 1-r) (h : d.mean ≤ r) :
    binEntropy (d.mean^n) - d.joint n 1 ≤
    ((n:ℝ)*tailLog (d.mean^n)/tailLog d.mean) * (binEntropy d.mean - d.ent) := by
  have l := mul_le_mul_of_nonneg_left (support hn hr hroot hm h ht)
    (pow_nonneg hm.1.le n)
  have s := d.sharp_scalar ht he n
  have m := hm.1
  have b := tail_pos hm
  have u : d.mean^n*(powerRate n d.mean + powerSlope n d.mean*(rate t-rate d.mean)) =
      binEntropy (d.mean^n) -
      ((n:ℝ)*tailLog (d.mean^n)/tailLog d.mean)*(binEntropy d.mean - d.ent) := by
    rw [he, scaled_slope hn hm,← entropy_rate d.mean,← entropy_rate (d.mean^n)]
    unfold powerRate
    field_simp
    ring
  linarith

theorem ratio_upper_range {n : ℕ} (hn : 0 < n) (hm : d.mean ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : d.ent = d.mean*rate t)
    (h : d.mean ≤ t) (h' : 1-d.mean ≤ d.mean^n) :
    d.ent * binEntropy (d.mean^n) ≤ d.joint n 1 * binEntropy d.mean := by
  have g := ratio_increasing hn hm ht h h'
  unfold powerRatio at g
  rw [div_le_div_iff₀ (rate_pos hm) (rate_pos ht)] at g
  rw [he,← entropy_rate d.mean,← entropy_rate (d.mean^n)]
  have s := mul_le_mul_of_nonneg_right (d.sharp_scalar ht he n)
    (mul_nonneg hm.1.le (rate_pos hm).le)
  have j := mul_le_mul_of_nonneg_left g (mul_nonneg hm.1.le (pow_nonneg hm.1.le n))
  unfold powerRate at j s
  linarith

#print axioms one_input
#print axioms joint_bound
#print axioms sharp_scalar
#print axioms correlation_ratio
#print axioms ratio_upper_range
end Data
end Frankl192
