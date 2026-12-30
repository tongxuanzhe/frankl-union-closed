import Convex213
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

theorem half_chord {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) :
    hlog x + hlog (1-x) ≤ -(2*x*log 2) := by
  have cv : ConvexOn ℝ (Set.Ici 0) hlog := Real.convexOn_mul_log
  have h0 : (0:ℝ) ∈ Set.Ici (0:ℝ) := by simp
  have h1 : (1:ℝ) ∈ Set.Ici (0:ℝ) := by simp
  have h2 : (1/2:ℝ) ∈ Set.Ici (0:ℝ) := by norm_num
  have c0 := cv.2 h0 h2 (show (0:ℝ) ≤ 1-2*x by linarith) (show (0:ℝ) ≤ 2*x by linarith) (by ring)
  have c1 := cv.2 h1 h2 (show (0:ℝ) ≤ 1-2*x by linarith) (show (0:ℝ) ≤ 2*x by linarith) (by ring)
  have z : hlog 1 = 0 := by simp [hlog]
  have m : hlog (1/2) = -(log 2)/2 := by
    unfold hlog
    rw [one_div, log_inv]
    ring
  simp only [smul_eq_mul,z,m,hlog_zero] at c0 c1
  rw [show (1-2*x)*0+2*x*(1/2)=x by ring] at c0
  rw [show (1-2*x)*1+2*x*(1/2)=1-x by ring] at c1
  linarith

theorem mix_chord {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1) :
    2*s*log 2 ≤ hlog (1+s) - hlog s := by
  have d : 0 < 1+s := by linarith
  let x := s/(1+s)
  have hX : x*(1+s)=s := div_mul_cancel₀ s d.ne'
  have hx : 0 ≤ x := div_nonneg hs d.le
  have hx' : x ≤ 1/2 := (div_le_iff₀ d).mpr (by linarith)
  have t := mul_le_mul_of_nonneg_left (half_chord hx hx') d.le
  have u := hlog_mul x (1+s)
  have v := hlog_mul (1-x) (1+s)
  rw [hX] at u
  rw [show (1-x)*(1+s) = 1 by linarith, show hlog 1 = 0 by simp [hlog]] at v
  linarith [congrArg (fun a : ℝ => a*log 2) hX]

theorem total_hlog {f : I → ℝ} {s : Finset I} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, hlog (f i) ≤ hlog (∑ i ∈ s, f i) := by
  unfold hlog
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rcases (hf i hi).eq_or_lt with h|h
  · rw [← h]
    simp
  exact mul_le_mul_of_nonneg_left (log_le_log h (single_le_sum hf hi)) h.le

#print axioms half_chord
#print axioms mix_chord
#print axioms total_hlog
end Frankl213
