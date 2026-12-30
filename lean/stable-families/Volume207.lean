import Seed207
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

def monom (a : I → ℝ) (x : Finset I) := exp (∑ i ∈ x, log (a i))

def volume (A : Finset (Finset I)) (a : I → ℝ) (x : Finset I) :=
  ∑ d ∈ drops A x, monom a d

def rowSum (s : Finset I) (A : Finset (Finset I)) (a : I → ℝ)
    (f : Finset I → ℝ) := ∑ x ∈ A, tilt s a x * f x

def rowZ (s : Finset I) (A : Finset (Finset I)) (a : I → ℝ) :=
  ∑ x ∈ A, tilt s a x

lemma monom_pos (a : I → ℝ) (x : Finset I) : 0 < monom a x := exp_pos _

lemma monom_prod (ha : ∀ i, 0 < a i) (x : Finset I) :
    monom a x = ∏ i ∈ x, a i := by
  unfold monom
  rw [exp_sum]
  exact prod_congr rfl (fun i _ => exp_log (ha i))

lemma volume_nonneg (A : Finset (Finset I)) (a : I → ℝ) (x : Finset I) :
    0 ≤ volume A a x := sum_nonneg (fun d _ => (monom_pos a d).le)

lemma volume_pos (hc : IC A) (hx : x ∈ A) (a : I → ℝ) :
    0 < volume A a x := by
  have h : ∅ ∈ drops A x := drops_iff.mpr ⟨empty_subset _,by simpa using close_self hc hx⟩
  exact sum_pos (fun d _ => monom_pos a d) ⟨∅,h⟩

lemma volume_mono (hc : IC A) (hz : z ∈ A) (h : x ⊆ z) (a : I → ℝ) :
    volume A a x ≤ volume A a z :=
  sum_le_sum_of_subset_of_nonneg (drops_mono hc hz h) (fun d _ _ => (monom_pos a d).le)

lemma split_sum (v : I → ℝ) (hx : x ⊆ s) (hd : d ⊆ x) :
    (∑ i ∈ s, if i ∉ (x \ d) then v i else 0) =
    (∑ i ∈ s, if i ∉ x then v i else 0) + ∑ i ∈ d, v i := by
  have he : s.filter (fun i => i ∈ d) = d := by
    ext i
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hx (hd h),h⟩⟩
  conv_rhs => rhs; rw [← he,sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  by_cases h : i ∈ d
  · simp [h,hd h]
  · simp [h]

lemma volume_mul (a : I → ℝ) (hx : x ⊆ s) (hd : d ⊆ x) :
    tilt s a (x \ d) = tilt s a x * monom a d := by
  unfold tilt monom
  rw [split_sum _ hx hd,exp_add]

lemma seed_fiber (hc : IC A) (ht : s ∈ A) (hs : x ⊆ s)
    (a : I → ℝ) (f : Finset I → ℝ) :
    (∑ y ∈ s.powerset with close A y = x, tilt s a y * f y) =
    tilt s a x * ∑ d ∈ drops A x, monom a d * f (x \ d) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun d _ => x \ d) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hs),(drops_iff.mp hd).2⟩
  · intro d hd b hb he
    rw [← Finset.sdiff_sdiff_eq_self (drops_iff.mp hd).1,he,Finset.sdiff_sdiff_eq_self (drops_iff.mp hb).1]
  · intro y hy
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    have hsub : y ⊆ x := by
      have h := (close_spec hc ht (mem_powerset.mp hy1)).2.1
      rwa [hy2] at h
    exact ⟨x \ y,drops_iff.mpr ⟨sdiff_subset,by rwa [Finset.sdiff_sdiff_eq_self hsub]⟩,
        Finset.sdiff_sdiff_eq_self hsub⟩
  · intro d hd
    rw [volume_mul a hs (drops_iff.mp hd).1, mul_assoc]

#print axioms monom_pos
#print axioms monom_prod
#print axioms volume_nonneg
#print axioms volume_pos
#print axioms volume_mono
#print axioms split_sum
#print axioms volume_mul
#print axioms seed_fiber
end Frankl207
