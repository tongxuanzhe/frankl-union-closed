import Product207
import Mathlib.Combinatorics.SetFamily.FourFunctions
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

open scoped FinsetFamily

def cubeSum (s : Finset I) (a : I → ℝ) (f : Finset I → ℝ) :=
  ∑ y ∈ s.powerset, tilt s a y * f y

def fullSum (s : Finset I) (a : I → ℝ) :=
  ∑ y ∈ s.powerset, tilt s a y

def reverseOrder (s : Finset I) (f : Finset I → ℝ) :=
  ∀ ⦃x z⦄, x ⊆ z → z ⊆ s → f z ≤ f x

lemma tilt_pos (s : Finset I) (a : I → ℝ) (x : Finset I) : 0 < tilt s a x := exp_pos _

lemma tilt_modular (s : Finset I) (a : I → ℝ) (x z : Finset I) :
    tilt s a x * tilt s a z = tilt s a (x ∩ z) * tilt s a (x ∪ z) := by
  unfold tilt
  rw [← exp_add, ← exp_add, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  by_cases h : i ∈ x <;> by_cases h' : i ∈ z <;> simp [h,h']

lemma cubes_inf (s : Finset I) : s.powerset ⊼ s.powerset = s.powerset := by
  ext z
  rw [mem_infs]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hx))
  · exact fun hz => ⟨z,hz,z,hz,inf_idem z⟩

lemma cubes_sup (s : Finset I) : s.powerset ⊻ s.powerset = s.powerset := by
  ext z
  rw [mem_sups]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact mem_powerset.mpr (union_subset (mem_powerset.mp hx) (mem_powerset.mp hy))
  · exact fun hz => ⟨z,hz,z,hz,sup_idem z⟩

theorem cube_harris (a : I → ℝ) (hf : reverseOrder s f) (hg : reverseOrder s g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    cubeSum s a f * cubeSum s a g ≤ cubeSum s a (fun z => f z * g z) * fullSum s a := by
  let m := tilt s a
  have hm : ∀ x, 0 ≤ m x := fun x => (tilt_pos s a x).le
  have h := Finset.four_functions_theorem
    (f₁:=fun x => m x * f x) (f₂:=fun x => m x * g x)
    (f₃:=fun x => m x * (f x * g x)) (f₄:=m) s
    (fun x => mul_nonneg (hm x) (hf0 x)) (fun x => mul_nonneg (hm x) (hg0 x))
    (fun x => mul_nonneg (hm x) (mul_nonneg (hf0 x) (hg0 x))) hm
    (fun {x} hx {z} hz => by
      have hp := mul_le_mul (hf (x:=x ∩ z) inter_subset_left hx)
        (hg (x:=x ∩ z) inter_subset_right hz) (hg0 z) (hf0 _)
      have he : m x * m z = m (x ∩ z) * m (x ∪ z) := tilt_modular _ _ _ _
      calc
        _ = m x * m z * (f x * g z) := by ring
        _ ≤ m (x ∩ z) * m (x ∪ z) * (f (x ∩ z) * g (x ∩ z)) := by
          rw [← he]; exact mul_le_mul_of_nonneg_left hp (mul_nonneg (hm x) (hm z))
        _ = _ := by ring)
    (Subset.refl s.powerset) (Subset.refl s.powerset)
  rw [cubes_inf,cubes_sup] at h
  exact h

#print axioms tilt_pos
#print axioms tilt_modular
#print axioms cubes_inf
#print axioms cubes_sup
#print axioms cube_harris
end Frankl207
