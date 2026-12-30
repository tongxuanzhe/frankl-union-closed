import Reimer207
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

variable {a : I → ℝ}

def prob (b : ℝ) := b / (1+b)

def tilt (s : Finset I) (a : I → ℝ) (x : Finset I) :=
  exp (∑ i ∈ s, if i ∉ x then log (a i) else 0)

lemma tilt_prod (h : ∀ i ∈ s, 0 < a i) (x : Finset I) :
    tilt s a x = ∏ i ∈ s, if i ∉ x then a i else 1 := by
  unfold tilt
  rw [exp_sum]
  refine prod_congr rfl ?_
  intro i hi
  split <;> simp [exp_log (h i hi)]

lemma prob_good {b : ℝ} (h : 0 < b) : good (prob b) := by
  have h0 : 0 < 1+b := by linarith
  exact ⟨div_pos h h0,(div_lt_one h0).mpr (by linarith)⟩

lemma prob_diff {b : ℝ} (h : 0 < b) : 1 - prob b = 1/(1+b) := by
  have h0 : 0 < 1+b := by linarith
  unfold prob
  field_simp
  ring

lemma rate_prob {b : ℝ} (h : 0 < b) :
    rate (prob b) + log b = log (1+b) / prob b := by
  have h0 : 0 < 1+b := by linarith
  rw [rate_form (prob_good h)]
  unfold bcost tcost
  rw [prob_diff h]
  unfold prob
  rw [log_div h.ne' h0.ne',log_div one_ne_zero h0.ne',log_one]
  field_simp
  ring

lemma tilt_bal (ha : ∀ i ∈ s, 1 ≤ a i) (A : Finset (Finset I)) :
    balance s A (fun i => prob (a i)) (tilt s a) := by
  intro x hx z hz hsub i hi hix hiz
  have hp : ∀ j ∈ s, 0 < a j := fun j hj => lt_of_lt_of_le zero_lt_one (ha j hj)
  have h1 := hp i hi
  have h2 : a i * tilt s a x ≤ tilt s a z := by
    unfold tilt
    conv_lhs => lhs; rw [← exp_log h1]
    rw [← exp_add, exp_le_exp]
    rw [← add_sum_erase _ (fun j => if j ∉ x then log (a j) else 0) hi,
        ← add_sum_erase _ (fun j => if j ∉ z then log (a j) else 0) hi]
    simp only [hix,hiz,not_false_eq_true,not_true_eq_false,ite_true,ite_false,zero_add]
    apply add_le_add_right
    refine sum_le_sum ?_
    intro j hj
    by_cases h : j ∈ z
    · simp [h,hsub h]
    by_cases h' : j ∈ x
    · simpa [h,h'] using log_nonneg (ha j (mem_of_mem_erase hj))
    · simp [h,h']
  rw [prob_diff h1]
  unfold prob
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right h2 (by linarith)

lemma tilt_log_sum (A : Finset (Finset I)) (s : Finset I) (a : I → ℝ) :
    (∑ x ∈ A, tilt s a x * log (tilt s a x)) =
      ∑ i ∈ s, log (a i) * miss A (tilt s a) i := by
  have h : ∀ x : Finset I, log (tilt s a x) =
      ∑ i ∈ s, if i ∉ x then log (a i) else 0 := fun _ => log_exp _
  simp only [h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  unfold miss
  rw [sum_filter,mul_sum]
  exact sum_congr rfl (fun _ _ => by split <;> ring)

theorem partition_bound (ha : ∀ i ∈ s, 1 ≤ a i) (hc : IC A) (hs : spans s A) :
    (∑ x ∈ A, tilt s a x) * log (∑ x ∈ A, tilt s a x) ≤
    ∑ i ∈ s, log (1 + a i) / prob (a i) * miss A (tilt s a) i := by
  have hp : ∀ j ∈ s, 0 < a j := fun j hj => lt_of_lt_of_le zero_lt_one (ha j hj)
  have h := weighted_reimer (w:=tilt s a) hc hs (fun j hj => prob_good (hp j hj))
    (fun x _ => exp_pos _) (tilt_bal ha A)
  unfold entropyMass at h
  rw [tilt_log_sum] at h
  refine (sub_le_iff_le_add.mp h).trans_eq ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [← add_mul,rate_prob (hp i hi)]

#print axioms tilt_prod
#print axioms prob_good
#print axioms prob_diff
#print axioms rate_prob
#print axioms tilt_bal
#print axioms tilt_log_sum
#print axioms partition_bound
end Frankl207
