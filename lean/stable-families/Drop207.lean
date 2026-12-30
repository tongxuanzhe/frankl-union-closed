import Energy207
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

lemma charge_sum (A : Finset (Finset I)) (x : Finset I) (a : I → ℝ) :
    (∑ d ∈ drops A x, monom a d * ∑ i ∈ d, charge (a i)) =
    ∑ i ∈ x, charge (a i) * hit (drops A x) (monom a) id i := by
  have h : ∀ d ∈ drops A x, (∑ i ∈ d, charge (a i)) =
      ∑ i ∈ x, if i ∈ d then charge (a i) else 0 := by
    intro d hd
    have he : x.filter (fun i => i ∈ d) = d := by
      ext i
      exact mem_filter.trans ⟨And.right,fun hm => ⟨(drops_iff.mp hd).1 hm,hm⟩⟩
    rw [← sum_filter,he]
  calc
    _ = ∑ d ∈ drops A x, ∑ i ∈ x, monom a d *
             (if i ∈ d then charge (a i) else 0) := by
      refine sum_congr rfl ?_
      intro d hd
      rw [h d hd,mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i hi
      unfold hit
      rw [sum_filter,mul_sum]
      refine sum_congr rfl ?_
      intro d hd
      simp only [id_eq]
      split <;> ring

theorem drop_bound (hc : IC A) (hx : x ∈ A) (ha : ∀ i, 0 < a i) :
    (∑ d ∈ drops A x, monom a d * ∑ i ∈ d, charge (a i)) ≤
      volume A a x * log (volume A a x) := by
  have hg : ∀ i ∈ x, good (1 - prob (a i)) := by
    intro i _
    have h := prob_good (ha i)
    exact ⟨sub_pos.mpr h.2,by linarith [h.1]⟩
  have h := code_entropy (down_code A x) (rem_bal hc hx ha) hg
    (fun d _ => (monom_pos a d).le)
  unfold entropyMass at h
  rw [monom_sum_log,le_sub_iff_add_le, ← sum_add_distrib] at h
  rw [charge_sum]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl ?_
  intro i hi
  rw [← add_mul,charge_eq (ha i)]

theorem drop_score (hc : IC A) (hx : x ∈ A) (hs : x ⊆ s) (ha : ∀ i, 0 < a i) :
    (∑ d ∈ drops A x, monom a d * score s a (x \ d)) ≤
      volume A a x * (score s a x + log (volume A a x)) := by
  rw [mul_add]
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (drop_bound hc hx ha))
  unfold volume
  rw [sum_mul,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d hd
  rw [← mul_add]
  exact congrArg _ (split_sum (fun i => charge (a i)) hs (drops_iff.mp hd).1)

#print axioms charge_sum
#print axioms drop_bound
#print axioms drop_score
end Frankl207
