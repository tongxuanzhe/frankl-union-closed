import Scale207
import Sharp207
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

def supported (A : Finset (Finset I)) (x : Finset I) : ℝ :=
  if x ∈ A then 1 else 0

lemma insert_top (hc : IC A) (hs : ∀ x ∈ A, x ⊆ s) :
    table s (insert s A) := by
  refine ⟨?_,mem_insert_self _ _,?_⟩
  · intro x hx z hz
    rcases mem_insert.mp hx with rfl|hxA <;> rcases mem_insert.mp hz with rfl|hzA
    · simp
    · rw [inter_eq_right.mpr (hs _ hzA)]
      exact mem_insert_of_mem hzA
    · rw [inter_eq_left.mpr (hs _ hxA)]
      exact mem_insert_of_mem hxA
    · exact mem_insert_of_mem (hc x hxA z hzA)
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact Subset.refl _
    · exact hs x hx

lemma support_reward (hs : ∀ x ∈ A, x ⊆ s) :
    reward (insert s A) (supported A) := by
  constructor
  · intro x
    unfold supported
    split <;> norm_num
  · intro x z hx hz hxz
    unfold supported
    by_cases h : z ∈ A
    · have hx' : x ∈ A := by
        rcases mem_insert.mp hx with rfl|hx
        · rw [Subset.antisymm hxz (hs _ h)]
          exact h
        · exact hx
      simp [h,hx']
    · simp [h]
      split <;> norm_num

lemma support_sum (s : Finset I) (A : Finset (Finset I)) (f g : Finset I → ℝ) :
    (∑ x ∈ insert s A, f x * supported A x * g x) = ∑ x ∈ A, f x * g x := by
  have he : (insert s A).filter (fun x => x ∈ A) = A := by ext; simp
  conv_rhs => rw [← he,sum_filter]
  refine sum_congr rfl ?_
  intro x _
  unfold supported
  split <;> simp

theorem partition_positive (hc : IC A) (hs : ∀ x ∈ A, x ⊆ s)
    (h : A.Nonempty) (ha : ∀ i, 0 < a i) :
    (∑ x ∈ A, tilt s a x) * log (∑ x ∈ A, tilt s a x) ≤
      ∑ i ∈ s, charge (a i) * miss A (tilt s a) i := by
  have hv := relative_score (insert_top hc hs) (support_reward hs) ha
  have he : rowSum s (insert s A) a (supported A) = ∑ x ∈ A, tilt s a x := by
    simpa only [rowSum,mul_one] using support_sum s A (tilt s a) (fun _ => 1)
  rw [he,support_sum] at hv
  rw [← sum_score]
  have hm : (∑ x ∈ A, tilt s a x) ≤ rowZ s (insert s A) a :=
    sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun x _ _ => (tilt_pos s a x).le)
  have hp := sum_pos (fun x (_ : x ∈ A) => tilt_pos s a x) h
  exact (mul_le_mul_of_nonneg_left (log_le_log hp hm) hp.le).trans hv

#print axioms insert_top
#print axioms support_reward
#print axioms support_sum
#print axioms partition_positive
end Frankl207
