import Binary211
noncomputable section
open Finset
namespace Frankl211
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

variable {a b c r : ℝ}

lemma pool_peak (ha : b ≤ a) (hc : 0 ≤ c) :
    a + c ≥ max a (b+c) :=
  max_le (by linarith) (by linarith)

theorem two_mass_shift {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hb : 0 ≤ b) (ha : b ≤ a) (hc : 0 ≤ c) :
    f a + f (b+c) ≤ f (a+c) + f b := by
  by_cases h : a+c=b
  · have hz : c = 0 := by linarith
    simp [hz]
  let L := a+c-b
  have hl : 0 < L := by dsimp [L]; rcases ne_iff_lt_or_gt.mp h with h'|h' <;> linarith
  let x := (a-b)/L
  let y := c/L
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) hl.le
  have hy : 0 ≤ y := div_nonneg hc hl.le
  have hxy : x+y=1 := by
    unfold x y
    rw [← add_div]
    exact (div_eq_one_iff_eq hl.ne').mpr (by dsimp [L]; ring)
  have e : x • (a+c) + y • b = a := by
    simp only [smul_eq_mul]
    unfold x y
    field_simp
    dsimp [L]
    ring
  have g : y • (a+c) + x • b = b+c := by
    simp only [smul_eq_mul]
    unfold x y
    field_simp
    dsimp [L]
    ring
  have h1 : a+c ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr (by linarith)
  have h0 : b ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr hb
  have h2 := hf.2 h1 h0 hx hy hxy
  have h3 := hf.2 h1 h0 hy hx (by linarith)
  rw [e, smul_eq_mul, smul_eq_mul] at h2
  rw [g, smul_eq_mul, smul_eq_mul] at h3
  nlinarith only [h2,h3,congrArg (fun z => z * f (a+c)) hxy,
      congrArg (fun z => z * f b) hxy]

lemma hinge_shift (t : ℝ) (ha : b ≤ a) (hc : 0 ≤ c) :
    max (a-t) 0 + max (b+c-t) 0 ≤ max (a+c-t) 0 + max (b-t) 0 := by
  rcases le_total a t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_add]
    exact (max_le_max (show b+c-t ≤ a+c-t by linarith) (le_refl 0)).trans
      (le_add_of_nonneg_right (le_max_right _ _))
  rw [max_eq_left (sub_nonneg.mpr h),
      max_eq_left (show 0 ≤ a+c-t by linarith)]
  rcases le_total t (b+c) with k|k
  · rw [max_eq_left (sub_nonneg.mpr k)]
    linarith only [le_max_left (b-t) 0]
  rw [max_eq_right (sub_nonpos.mpr k)]
  linarith only [le_max_right (b-t) 0,hc]

def clipped (m : I → ℝ) (t : ℝ) (v : Finset I) := ∑ i ∈ v, max (m i - t) 0

theorem clip_sum (a b c : I → ℝ) (s : Finset I)
    (ha : ∀ i ∈ s, b i ≤ a i) (hc : ∀ i ∈ s, 0 ≤ c i) (t : ℝ) :
    clipped a t s + clipped (fun i => b i+c i) t s ≤
      clipped (fun i => a i+c i) t s + clipped b t s := by
  unfold clipped
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i hi => hinge_shift t (ha i hi) (hc i hi)

theorem swap_coins (s : Finset I) (p u z : I → ℝ)
    (h : ∀ i ∈ s, 0 ≤ z i)
    (ha : ∀ i ∈ s, p i ≤ u i) :
    ∑ i ∈ s, z i * p i ≤ ∑ i ∈ s, z i * u i := by
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (h i hi)

#print axioms pool_peak
#print axioms two_mass_shift
#print axioms hinge_shift
#print axioms clip_sum
#print axioms swap_coins
end Frankl211
