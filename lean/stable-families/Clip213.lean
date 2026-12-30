import Normalize213
import Below213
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

theorem clip_above {x : I → ℝ} {V : Finset I} {rank : I → ℕ} {p q b : ℝ}
    (hp : 0 < p) (e : p+q=1) (ord : p ≤ q) (hx : ∀ i ∈ V, 0 ≤ x i)
    (mass : b + (∑ i ∈ V, x i) = 1)
    (caps : ∀ i ∈ V, p*x i ≤ b)
    (cap : ∀ i ∈ V, p*x i ≤ q*b + p*(∑ j ∈ V with rank j < rank i, x j))
    (high : p < ∑ i ∈ V, x i) :
    ∃ l : ℝ, 0 < l ∧ (∑ i ∈ V, min (x i) (p*l)) = p ∧
      p * (-(hlog b + ∑ i ∈ V, hlog (x i))) + entropy2 p q * (1-b) ≤
      -(hlog q + ∑ i ∈ V, hlog (min (x i) (p*l))) := by
  obtain ⟨l,hl,hw,hne⟩ := water_level hp hx high
  refine ⟨l,hl,hw,?_⟩
  obtain ⟨j,hj,hj'⟩ := pick_witness hx hp cap hne
  let R := V.filter fun i => p*l ≤ x i
  let N := V.filter fun i => ¬p*l ≤ x i
  have hr (i) (hi : i ∈ R) := hx i (mem_filter.mp hi).1
  have hn (i) (hi : i ∈ N) := hx i (mem_filter.mp hi).1
  have hn' (i) (hi : i ∈ N) := le_of_not_ge (mem_filter.mp hi).2
  have hc (i) (hi : i ∈ R) := caps i (mem_filter.mp hi).1
  have split (f : I → ℝ) : (∑ i ∈ V, f i) = (∑ i ∈ R, f i) + (∑ i ∈ N, f i) :=
    (sum_filter_add_sum_filter_not V (fun i => p*l ≤ x i) f).symm
  have split' (f : ℝ → ℝ) : (∑ i ∈ V, f (min (x i) (p*l))) =
      (∑ _i ∈ R, f (p*l)) + (∑ i ∈ N, f (x i)) := by
    rw [split]
    exact congrArg₂ (· + ·)
      (sum_congr rfl (fun i hi => congrArg f (min_eq_right (mem_filter.mp hi).2)))
      (sum_congr rfl (fun i hi => congrArg f (min_eq_left (hn' i hi))))
  rw [split,←add_assoc] at mass
  have no := (split' id).symm.trans hw
  rw [split (fun i => hlog (x i)),←add_assoc,split' hlog,←add_assoc]
  exact clip_given hp e ord hj hr hn hn' hc hj' hl no mass

theorem local_entropy {x : I → ℝ} {V : Finset I} {rank : I → ℕ} {p q b : ℝ}
    (hp : 0 < p) (e : p+q=1) (ord : p ≤ q) (hx : ∀ i ∈ V, 0 ≤ x i)
    (mass : b + (∑ i ∈ V, x i) = 1)
    (caps : ∀ i ∈ V, p*x i ≤ b)
    (cap : ∀ i ∈ V, p*x i ≤ q*b + p*(∑ j ∈ V with rank j < rank i, x j)) :
    ∃ y : I → ℝ, (∀ i ∈ V, 0 ≤ y i ∧ y i ≤ x i) ∧ (∑ i ∈ V, y i) ≤ p ∧
      p * (-(hlog b + ∑ i ∈ V, hlog (x i))) + entropy2 p q * (1-b) ≤
      -(hlog (1 - ∑ i ∈ V, y i) + ∑ i ∈ V, hlog (y i)) := by
  rcases le_or_gt (∑ i ∈ V, x i) p with low|high
  · refine ⟨x,fun i hi => ⟨hx i hi,le_rfl⟩,low,?_⟩
    rw [show 1 - (∑ i ∈ V, x i) = b by linarith]
    exact below_level hp e ord hx mass low
  · obtain ⟨l,hl,hw,hd⟩ := clip_above hp e ord hx mass caps cap high
    refine ⟨fun i => min (x i) (p*l), fun i hi =>
      ⟨le_min (hx i hi) (mul_pos hp hl).le,min_le_left _ _⟩,hw.le,?_⟩
    rw [hw,show 1-p=q by linarith]
    exact hd

#print axioms clip_above
#print axioms local_entropy
end Frankl213
