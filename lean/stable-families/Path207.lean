import Product207
noncomputable section
open Finset
namespace Frankl207
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
variable {s y : Finset I} {A : Finset (Finset I)} {p : I → ℝ} {w : Finset I → ℝ}

variable {r : I → ℝ} {u : ℝ}

def act (r : I → ℝ) (u : ℝ) (j : I) := exp (r j * u) - 1

def partZ (s : Finset I) (A : Finset (Finset I)) (r : I → ℝ) (u : ℝ) :=
  ∑ x ∈ A, tilt s (act r u) x

def partSlope (s : Finset I) (A : Finset (Finset I)) (r : I → ℝ) (u : ℝ) :=
  ∑ i ∈ s, r i / prob (act r u i) * miss A (tilt s (act r u)) i

lemma act_ge (hr : ∀ i ∈ s, log 2 ≤ r i) (hu : 1 ≤ u) :
    ∀ i ∈ s, 1 ≤ act r u i := by
  intro i hi
  have hn := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h1 : log 2 ≤ r i * u :=
    le_trans (hr i hi) (le_mul_of_one_le_right (hn.trans (hr i hi)) hu)
  have h2 := exp_le_exp.mpr h1
  rw [exp_log (by norm_num : (0:ℝ) < 2)] at h2
  unfold act
  linarith

lemma log_act_deriv {i : I} (h : 0 < act r u i) :
    HasDerivAt (fun v => log (act r v i)) (r i / prob (act r u i)) u := by
  have hd := (((((hasDerivAt_id' u).const_mul (r i)).exp).sub_const 1)).log h.ne'
  have he : exp (r i * u) * (r i * 1) / act r u i = r i / prob (act r u i) := by
    unfold prob
    rw [div_div_eq_mul_div,show 1 + act r u i = exp (r i * u) by unfold act; ring]
    ring
  exact he ▸ hd

lemma tilt_path_deriv (ha : ∀ i ∈ s, 0 < act r u i) (x : Finset I) :
    HasDerivAt (fun v => tilt s (act r v) x)
      (tilt s (act r u) x * ∑ i ∈ s, if i ∉ x then r i / prob (act r u i) else 0) u := by
  apply HasDerivAt.exp
  refine HasDerivAt.fun_sum (A:=fun i v => if i ∉ x then log (act r v i) else 0) ?_
  intro i hi
  by_cases h : i ∈ x
  · simpa [h] using (hasDerivAt_const u (0:ℝ))
  · simpa [h] using log_act_deriv (ha i hi)

theorem part_deriv (A : Finset (Finset I)) (ha : ∀ i ∈ s, 0 < act r u i) :
    HasDerivAt (partZ s A r) (partSlope s A r u) u := by
  have hd := HasDerivAt.fun_sum (u:=A) (fun x _ => tilt_path_deriv ha x)
  unfold partZ partSlope
  convert hd using 1
  simp only [mul_sum]
  rw [sum_comm (s:=A)]
  refine sum_congr rfl ?_
  intro i hi
  unfold miss
  rw [sum_filter,mul_sum]
  exact sum_congr rfl (fun _ _ => by split <;> ring)

lemma slope_control (ha : ∀ i ∈ s, 1 ≤ act r u i) (hc : IC A) (hs : spans s A) :
    partZ s A r u * log (partZ s A r u) ≤ u * partSlope s A r u := by
  refine (partition_bound ha hc hs).trans_eq ?_
  unfold partSlope
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [show 1 + act r u i = exp (r i * u) by unfold act; ring,log_exp]
  ring

#print axioms act_ge
#print axioms log_act_deriv
#print axioms tilt_path_deriv
#print axioms part_deriv
#print axioms slope_control
end Frankl207
