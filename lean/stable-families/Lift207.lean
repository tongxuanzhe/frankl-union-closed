import Volume207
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

structure table (s : Finset I) (A : Finset (Finset I)) : Prop where
  meet : IC A
  top : s ∈ A
  inside : ∀ x ∈ A, x ⊆ s

structure reward (A : Finset (Finset I)) (f : Finset I → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  down : ∀ ⦃x z⦄, x ∈ A → z ∈ A → x ⊆ z → f z ≤ f x

def carried (A : Finset (Finset I)) (a : I → ℝ) (f : Finset I → ℝ)
    (y : Finset I) := f (close A y) / volume A a (close A y)

lemma close_mem (h : table s A) (hy : y ⊆ s) : close A y ∈ A :=
  (close_spec h.meet h.top hy).1

lemma reverse_closed (h : table s A) (hf : reward A f) :
    reverseOrder s (fun y => f (close A y)) := by
  intro x z hx hz
  exact hf.down (close_mem h (hx.trans hz)) (close_mem h hz)
    (close_le h.meet h.top hx hz)

lemma carried_nonneg (hf : reward A f) (a : I → ℝ) (x : Finset I) :
    0 ≤ carried A a f x :=
  div_nonneg (hf.nonneg _) (volume_nonneg _ _ _)

lemma carried_reverse (h : table s A) (hf : reward A f) (a : I → ℝ) :
    reverseOrder s (carried A a f) := by
  intro x z hx hz
  have hh := close_le h.meet h.top hx hz
  have hx' := close_mem h (hx.trans hz)
  have hz' := close_mem h hz
  exact le_trans (div_le_div_of_nonneg_left (hf.nonneg _) (volume_pos h.meet hx' a)
    (volume_mono h.meet hz' hh a))
    (div_le_div_of_nonneg_right (hf.down hx' hz' hh) (volume_nonneg _ _ _))

theorem sum_by_seed (h : table s A) (a : I → ℝ) (f : Finset I → ℝ) :
    cubeSum s a f = ∑ x ∈ A, tilt s a x * ∑ d ∈ drops A x, monom a d * f (x \ d) := by
  have hc : ∀ y ∈ s.powerset, close A y ∈ A :=
    fun y hy => close_mem h (mem_powerset.mp hy)
  unfold cubeSum
  rw [← sum_fiberwise_of_maps_to hc]
  exact sum_congr rfl (fun x hx => seed_fiber h.meet h.top (h.inside x hx) a f)

lemma cube_closed_sum (h : table s A) (a : I → ℝ) (f : Finset I → ℝ) :
    cubeSum s a (fun y => f (close A y)) =
      rowSum s A a (fun x => volume A a x * f x) := by
  rw [sum_by_seed h]
  unfold rowSum
  refine sum_congr rfl ?_
  intro x hx
  dsimp only [volume]
  rw [sum_mul]
  refine congrArg _ (sum_congr rfl ?_)
  intro d hd
  rw [(drops_iff.mp hd).2]

lemma carried_sum (h : table s A) (a : I → ℝ) (f : Finset I → ℝ) :
    cubeSum s a (carried A a f) = rowSum s A a f := by
  unfold carried
  rw [cube_closed_sum h a (fun x => f x / volume A a x)]
  unfold rowSum
  refine sum_congr rfl ?_
  intro x hx
  dsimp only
  rw [mul_div_cancel₀ _ (volume_pos h.meet hx a).ne']

lemma one_reward (A : Finset (Finset I)) : reward A (fun _ => 1) :=
  ⟨fun _ => zero_le_one,fun _ _ _ _ _ => le_rfl⟩

lemma carried_one (h : table s A) (a : I → ℝ) :
    cubeSum s a (carried A a (fun _ => 1)) = rowZ s A a := by
  rw [carried_sum h]
  simp [rowSum,rowZ]

theorem relative_volume (h : table s A) (a : I → ℝ) (hf : reward A f) :
    rowSum s A a (fun x => volume A a x * f x) * rowZ s A a ≤
      rowSum s A a f * fullSum s a := by
  have hm := cube_harris a (reverse_closed h hf)
    (carried_reverse h (one_reward A) a) (fun _ => hf.nonneg _) (carried_nonneg (one_reward A) a)
  have he : (fun y => f (close A y) * carried A a (fun _ => 1) y) = carried A a f := by
    ext y
    simp [carried,div_eq_mul_inv]
  rw [he,carried_one h,carried_sum h,cube_closed_sum h] at hm
  exact hm

#print axioms close_mem
#print axioms reverse_closed
#print axioms carried_nonneg
#print axioms carried_reverse
#print axioms sum_by_seed
#print axioms cube_closed_sum
#print axioms carried_sum
#print axioms one_reward
#print axioms carried_one
#print axioms relative_volume
end Frankl207
