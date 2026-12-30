import Volume207
import Down207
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

def charge (b : ℝ) := log (1+b) / prob b

def score (s : Finset I) (a : I → ℝ) (x : Finset I) :=
  ∑ i ∈ s, if i ∉ x then charge (a i) else 0

lemma charge_pos {b : ℝ} (h : 0 < b) : 0 < charge b :=
  div_pos (log_pos (by linarith)) (prob_good h).1

lemma score_nonneg (ha : ∀ i, 0 < a i) (s x : Finset I) : 0 ≤ score s a x := by
  unfold score
  apply sum_nonneg
  intro i _
  split
  · exact (charge_pos (ha i)).le
  · exact le_rfl

lemma score_decreasing (ha : ∀ i, 0 < a i) (s : Finset I) (h : x ⊆ z) :
    score s a z ≤ score s a x := by
  apply sum_le_sum
  intro i _
  by_cases ht : i ∈ x
  · simp [ht,h ht]
  by_cases hu : i ∈ z
  · simpa [ht,hu] using (charge_pos (ha i)).le
  · simp [ht,hu]

lemma charge_eq {b : ℝ} (h : 0 < b) : fee (1-prob b) + log b = charge b := by
  have he : fee (1-prob b) = rate (prob b) := by
    rw [rate_form (prob_good h)]
    unfold fee gap bcost tcost
    rw [sub_sub_cancel]
    ring
  rw [he]
  exact rate_prob h

lemma down_code (A : Finset (Finset I)) (x : Finset I) : decodes x (drops A x) id := by
  intro d hd b hb he
  have h1 := (drops_iff.mp hd).1
  have h2 := (drops_iff.mp hb).1
  ext i
  exact ⟨fun h => (he i (h1 h)).mp h,fun h => (he i (h2 h)).mpr h⟩

lemma rem_bal (hc : IC A) (hx : x ∈ A) (ha : ∀ i, 0 < a i) :
    canErase x (drops A x) (fun i => 1-prob (a i)) (monom a) id := by
  intro d hd i hi hin
  change i ∈ d at hin
  refine ⟨d.erase i,drops_down hc hx hd (erase_subset _ _),rfl,?_⟩
  change (1 - prob (a i)) * monom a d ≤ (1 - (1 - prob (a i))) * monom a (d.erase i)
  rw [sub_sub_cancel,prob_diff (ha i),monom_prod ha,monom_prod ha]
  have h1 := mul_prod_erase d a hin
  rw [← h1]
  unfold prob
  exact le_of_eq (by ring)

lemma monom_sum_log (A : Finset (Finset I)) (x : Finset I) (a : I → ℝ) :
    (∑ d ∈ drops A x, monom a d * log (monom a d)) =
    ∑ i ∈ x, log (a i) * hit (drops A x) (monom a) id i := by
  have h : ∀ d ∈ drops A x, log (monom a d) =
      ∑ i ∈ x, if i ∈ d then log (a i) else 0 := by
    intro d hd
    have he : x.filter (fun i => i ∈ d) = d := by
      ext i
      exact mem_filter.trans ⟨And.right,fun hm => ⟨(drops_iff.mp hd).1 hm,hm⟩⟩
    rw [← sum_filter,he]
    exact log_exp _
  calc
    _ = ∑ d ∈ drops A x, ∑ i ∈ x, monom a d *
             (if i ∈ d then log (a i) else 0) := by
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

#print axioms charge_pos
#print axioms score_nonneg
#print axioms score_decreasing
#print axioms charge_eq
#print axioms down_code
#print axioms rem_bal
#print axioms monom_sum_log
end Frankl207
