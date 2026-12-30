import Energy207
import Harris207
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

lemma tilt_prod_sdiff (ha : ∀ i, 0 < a i) (s x : Finset I) :
    tilt s a x = ∏ i ∈ s \ x, a i := by
  rw [tilt_prod (fun i _ => ha i), ← prod_filter]
  congr 1
  ext i
  simp

lemma full_prod (ha : ∀ i, 0 < a i) (s : Finset I) :
    fullSum s a = ∏ i ∈ s, (1+a i) := by
  unfold fullSum
  rw [prod_add (fun _ => 1) a]
  exact sum_congr rfl (fun x _ => by simpa using tilt_prod_sdiff ha s x)

lemma full_pos (s : Finset I) (a : I → ℝ) : 0 < fullSum s a :=
  sum_pos (fun x _ => tilt_pos s a x) ⟨s,mem_powerset.mpr (Subset.refl _)⟩

lemma rowZ_pos (ht : s ∈ A) (a : I → ℝ) : 0 < rowZ s A a :=
  sum_pos (fun x _ => tilt_pos s a x) ⟨s,ht⟩

lemma miss_prod (ha : ∀ i, 0 < a i) (hi : i ∈ s) :
    miss s.powerset (tilt s a) i = prob (a i) * fullSum s a := by
  let u : I → ℝ := fun j => if j = i then 0 else 1
  have hl : miss s.powerset (tilt s a) i = ∏ j ∈ s, (u j + a j) := by
    unfold miss
    rw [sum_filter,prod_add]
    refine sum_congr rfl ?_
    intro z hz
    rw [tilt_prod_sdiff ha]
    by_cases h : i ∈ z
    · rw [prod_eq_zero h (show u i = 0 by simp [u]), zero_mul]
      simp [h]
    · have hu : (∏ j ∈ z, u j) = 1 := by
        refine prod_eq_one ?_
        intro j hj
        have hne : j ≠ i := by rintro rfl; exact h hj
        simp [u,hne]
      simp [h,hu]
  rw [hl,full_prod ha,← mul_prod_erase s (fun j => u j + a j) hi,
    ← mul_prod_erase s (fun j => 1 + a j) hi,← mul_assoc,prob,
    div_mul_cancel₀ _ (by linarith [ha i] : 1+a i ≠ 0)]
  have hp : (∏ j ∈ s.erase i, (u j + a j)) = ∏ j ∈ s.erase i, (1 + a j) := by
    refine prod_congr rfl ?_
    intro j hj
    simp [u,(mem_erase.mp hj).1]
  rw [hp]
  simp [u]

lemma sum_score (A : Finset (Finset I)) (s : Finset I) (a : I → ℝ) :
    rowSum s A a (score s a) = ∑ i ∈ s, charge (a i) * miss A (tilt s a) i := by
  unfold score rowSum
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  unfold miss
  rw [sum_filter,mul_sum]
  exact sum_congr rfl (fun _ _ => by split <;> ring)

theorem full_score (ha : ∀ i, 0 < a i) (s : Finset I) :
    cubeSum s a (score s a) = log (fullSum s a) * fullSum s a := by
  change rowSum s s.powerset a _ = _
  rw [sum_score]
  conv_rhs => lhs; rw [full_prod ha, log_prod (fun i _ => by linarith [ha i])]
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  rw [miss_prod ha hi,charge,← mul_assoc,div_mul_cancel₀ _ (prob_good (ha i)).1.ne']

#print axioms tilt_prod_sdiff
#print axioms full_prod
#print axioms full_pos
#print axioms rowZ_pos
#print axioms miss_prod
#print axioms sum_score
#print axioms full_score
end Frankl207
