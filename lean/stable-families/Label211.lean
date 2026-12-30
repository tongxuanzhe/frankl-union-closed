import Balance211
noncomputable section
open Finset
namespace Frankl211
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

def avg (s : Finset J) (p : J → ℝ) (a : J → I → ℝ) (i : I) :=
  ∑ j ∈ s, p j * a j i

def bill (v : Finset I) (a q : J → I → ℝ) (l m : J) :=
  ∑ i ∈ v, a l i * (q m i - (1:ℝ)/2)

lemma bill_sum (v : Finset I) (s : Finset J) (p : J → ℝ) (a q : J → I → ℝ)
    (hp : ∑ j ∈ s, p j = 1) :
    (∑ l ∈ s, ∑ m ∈ s, p l * p m * bill v a q l m) =
    ∑ i ∈ v, avg s p a i * (avg s p q i - 1/2) := by
  unfold bill avg
  simp_rw [mul_sum]
  conv_lhs =>
    enter [2,l]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul]
  refine sum_congr rfl fun l hl => ?_
  have ht : ∑ m ∈ s, p m * (q m i - 1/2) = (∑ j ∈ s, p j * q j i) - 1/2 := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
  rw [← ht,mul_sum]
  exact sum_congr rfl fun m _ => by ring

theorem label_bound (v : Finset I) (s : Finset J) (p : J → ℝ) (a q : J → I → ℝ)
    (hp : ∑ j ∈ s, p j = 1) (hn : ∀ j ∈ s, 0 ≤ p j)
    (g : J → J → ℝ)
    (h : ∀ l ∈ s, ∀ m ∈ s, bill v a q l m + bill v a q m l ≤ g l m) :
    (∑ i ∈ v, avg s p a i * (2*avg s p q i - 1)) ≤
    ∑ l ∈ s, ∑ m ∈ s, p l * p m * g l m := by
  have he : (∑ l ∈ s, ∑ m ∈ s, p l * p m * bill v a q m l) =
      ∑ l ∈ s, ∑ m ∈ s, p l * p m * bill v a q l m := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by rw [mul_comm (p m)]
  have hh := bill_sum v s p a q hp
  calc
    _ = (∑ l ∈ s, ∑ m ∈ s, p l * p m * bill v a q m l) +
        ∑ l ∈ s, ∑ m ∈ s, p l * p m * bill v a q l m := by
      rw [he,hh,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [←sum_add_distrib]
      refine sum_le_sum fun l hl => ?_
      rw [←sum_add_distrib]
      refine sum_le_sum fun m hm => ?_
      rw [add_comm,← mul_add]
      exact mul_le_mul_of_nonneg_left (h l hl m hm) (mul_nonneg (hn l hl) (hn m hm))

theorem label_sign {p : ℝ} (ha : 1/2 < p) (hb : p < 1) :
    p*(1-p)*log ((1-p)/p) < 0 := by
  have h0 : 0 < p := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos h0 (sub_pos.mpr hb))
    (log_neg (div_pos (sub_pos.mpr hb) h0) ((div_lt_one h0).mpr (by linarith)))

#print axioms bill_sum
#print axioms label_bound
#print axioms label_sign
end Frankl211
