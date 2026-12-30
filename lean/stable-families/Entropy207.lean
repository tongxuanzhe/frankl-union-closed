import Tax207
import Lift207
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

def liftedWeight (s : Finset I) (a : I → ℝ) (f : Finset I → ℝ) (x : Finset I) :=
  tilt s a x * f x

lemma cube_decode (s : Finset I) : decodes s s.powerset id := by
  intro x hx z hz he
  ext j
  exact ⟨fun h => (he j (mem_powerset.mp hx h)).mp h,
         fun h => (he j (mem_powerset.mp hz h)).mpr h⟩

lemma tilt_erase (ha : ∀ i, 0 < a i) (hx : x ⊆ s) (hi : i ∈ x) :
    tilt s a (x.erase i) = tilt s a x * a i := by
  have he : x \ ({i} : Finset I) = x.erase i := by
    ext j
    simp [and_comm]
  rw [← he,volume_mul a hx (singleton_subset_iff.mpr hi),monom_prod ha,prod_singleton]

lemma cube_erase (ha : ∀ i, 0 < a i) (hf : reverseOrder s f) :
    canErase s s.powerset (fun i => prob (a i)) (liftedWeight s a f) id := by
  intro x hx i hi hix
  change i ∈ x at hix
  have hs := mem_powerset.mp hx
  refine ⟨x.erase i,mem_powerset.mpr ((erase_subset _ _).trans hs),rfl,?_⟩
  have ht := hf (erase_subset i x) hs
  have h1 := ha i
  have h2 : 0 < 1 + a i := by linarith
  calc
    _ = (1-prob (a i)) * (tilt s a (x.erase i) * f x) := by
      rw [tilt_erase ha hs hix]
      change prob (a i) * (tilt s a x * f x) = _
      rw [prob_diff h1,prob]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (tilt_pos _ _ _).le)
        (sub_nonneg.mpr (prob_good h1).2.le)

lemma entropy_expand (s : Finset I) (a : I → ℝ) (f : Finset I → ℝ) :
    (∑ x ∈ s.powerset, liftedWeight s a f x * log (liftedWeight s a f x)) =
    (∑ i ∈ s, log (a i) * miss s.powerset (liftedWeight s a f) i) +
    cubeSum s a (fun x => f x * log (f x)) := by
  let u := liftedWeight s a f
  have he : (∑ x ∈ s.powerset, u x * log (tilt s a x)) =
      ∑ i ∈ s, log (a i) * miss s.powerset u i := by
    have h0 : ∀ x : Finset I, log (tilt s a x) =
        ∑ i ∈ s, if i ∉ x then log (a i) else 0 := fun _ => log_exp _
    simp only [h0,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro j hj
    unfold miss
    rw [sum_filter,mul_sum]
    exact sum_congr rfl (fun _ _ => by split <;> ring)
  rw [← he]
  unfold cubeSum
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  dsimp only [u,liftedWeight]
  by_cases h : f x = 0
  · simp [h]
  rw [log_mul (tilt_pos s a x).ne' h]
  ring

lemma charge_expand (s : Finset I) (a : I → ℝ) (f : Finset I → ℝ) :
    cubeSum s a (fun x => f x * score s a x) =
    ∑ i ∈ s, charge (a i) * miss s.powerset (liftedWeight s a f) i := by
  unfold score cubeSum
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  unfold miss
  rw [sum_filter,mul_sum]
  refine sum_congr rfl ?_
  intro x hx
  dsimp only [liftedWeight]
  split <;> ring

#print axioms cube_decode
#print axioms tilt_erase
#print axioms cube_erase
#print axioms entropy_expand
#print axioms charge_expand
end Frankl207
