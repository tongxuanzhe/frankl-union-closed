import Entropy207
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

variable {x z b d y : Finset I} {a : I → ℝ} {i : I} {f g : Finset I → ℝ}

def cubeInfo (s : Finset I) (a : I → ℝ) (f : Finset I → ℝ) :=
  cubeSum s a (fun x => f x * log (f x)) +
    log (fullSum s a) * cubeSum s a f - cubeSum s a f * log (cubeSum s a f)

lemma column_correction (ha : ∀ i, 0 < a i) (hf : reverseOrder s f)
    (hf0 : ∀ x, 0 ≤ f x) {k : ℝ}
    (hk : ∀ i ∈ s, k ≤ ratio (prob (a i))) (hi : i ∈ s) :
    k * (log (1+a i) * cubeSum s a f -
      log (a i) * miss s.powerset (liftedWeight s a f) i -
      fee (prob (a i)) * hit s.powerset (liftedWeight s a f) id i) ≤
    charge (a i) * miss s.powerset (liftedWeight s a f) i -
      log (1+a i) * cubeSum s a f := by
  have he := erase_total (cube_decode s) (cube_erase ha hf) hi (prob_good (ha i))
    (fun x _ => mul_nonneg (tilt_pos s a x).le (hf0 x))
  let w := liftedWeight s a f
  have hh : cubeSum s a f = hit s.powerset w id i + miss s.powerset w i :=
    (sum_filter_add_sum_filter_not s.powerset (fun x => i ∈ x) w).symm
  rw [hh]
  exact scalar_cost (ha i) (hk i hi) he

lemma cube_info_bound (ha : ∀ i, 0 < a i) (hf : reverseOrder s f)
    (hf0 : ∀ x, 0 ≤ f x) :
    cubeInfo s a f ≤
      (log (fullSum s a) * cubeSum s a f -
      ∑ i ∈ s, log (a i) * miss s.powerset (liftedWeight s a f) i) -
      ∑ i ∈ s, fee (prob (a i)) * hit s.powerset (liftedWeight s a f) id i := by
  have h := code_entropy (cube_decode s) (cube_erase ha hf)
    (fun i _ => prob_good (ha i)) (fun x _ => mul_nonneg (tilt_pos s a x).le (hf0 x))
  unfold entropyMass at h
  rw [entropy_expand] at h
  have he : (∑ x ∈ s.powerset, liftedWeight s a f x) = cubeSum s a f := rfl
  rw [he] at h
  unfold cubeInfo
  linarith only [h]

theorem cube_correction (ha : ∀ i, 0 < a i) (hf : reverseOrder s f)
    (hf0 : ∀ x, 0 ≤ f x) {k : ℝ} (hk0 : 0 ≤ k)
    (hk : ∀ i ∈ s, k ≤ ratio (prob (a i))) :
    k * cubeInfo s a f ≤
    cubeSum s a (fun x => f x * score s a x) - log (fullSum s a) * cubeSum s a f := by
  have h := sum_le_sum (s:=s) (fun i hi => column_correction ha hf hf0 hk hi)
  have he : (∑ i ∈ s, log (1+a i) * cubeSum s a f) = log (fullSum s a) * cubeSum s a f := by
    rw [← sum_mul,full_prod ha, log_prod (fun i _ => by linarith [ha i])]
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,he,← charge_expand] at h
  exact le_trans (mul_le_mul_of_nonneg_left (cube_info_bound ha hf hf0) hk0) h

#print axioms column_correction
#print axioms cube_info_bound
#print axioms cube_correction
end Frankl207
