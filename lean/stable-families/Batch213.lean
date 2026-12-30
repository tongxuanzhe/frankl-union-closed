import Blocks213
noncomputable section
open Finset
namespace Frankl213
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

theorem fiber_caps {p q b a u : ℝ}
    (hp : 0 < p) (e : p+q=1) (ord : p ≤ q) (hb : 0 ≤ b) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (branch : a ≤ b ∨ p*a ≤ q*b ∨ (p*a ≤ b ∧ q*a ≤ u)) :
    p*a ≤ b ∧ p*a ≤ q*b + p*u := by
  have hq := hp.trans_le ord
  have qa : p*a ≤ q*a := mul_le_mul_of_nonneg_right ord ha
  have qb : q*b ≤ b := by nlinarith
  have nu := mul_nonneg hp.le hu
  rcases branch with h|h|⟨h,k⟩
  · have d := qa.trans (mul_le_mul_of_nonneg_left h hq.le)
    exact ⟨d.trans qb,by linarith⟩
  · exact ⟨h.trans qb,by linarith⟩
  · refine ⟨h,?_⟩
    linarith only [congrArg (fun x => x*(p*a)) e,
      mul_le_mul_of_nonneg_left h hq.le, mul_le_mul_of_nonneg_left (qa.trans k) hp.le]

theorem sum_caps {p q : ℝ} {b : J → ℝ} {a : J → I → ℝ}
    {rank : I → ℕ} {V : Finset I} {D : Finset J}
    (first : ∀ d ∈ D, ∀ i ∈ V, p*a d i ≤ b d)
    (second : ∀ d ∈ D, ∀ i ∈ V, p*a d i ≤ q*b d+
      p*(∑ j ∈ V with rank j < rank i, a d j)) (i : I) (hi : i ∈ V) :
    p*(∑ d ∈ D, a d i) ≤ (∑ d ∈ D, b d) ∧
    p*(∑ d ∈ D, a d i) ≤ q*(∑ d ∈ D, b d)+
      p*(∑ j ∈ V with rank j < rank i, ∑ d ∈ D, a d j) := by
  constructor
  · rw [mul_sum]; exact sum_le_sum fun d hd => first d hd i hi
  · have h := sum_le_sum (s := D) fun d hd => second d hd i hi
    rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_comm (s := D) (t := V.filter _)] at h
    exact h

#print axioms fiber_caps
#print axioms sum_caps
end Frankl213
