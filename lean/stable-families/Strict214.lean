import Sets214
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

def freq (H : Fam) (i : Point) : ℝ := (deg H i : ℝ) / H.card

def average (f : Draw → ℝ) : ℝ := (∑ d, f d) / (Fintype.card Draw : ℝ)

theorem strict_sum (H : Fam) (W : Draw → Fam)
    (a : H.card = 1310721) (b : ∀ d, (W d).card = 1180672) (i : Point)
    (c : (deg H i = 655360 ∧ ∑ d, deg (W d) i = 40423424) ∨
         (deg H i = 1048576 ∧ ∑ d, deg (W d) i = 16883712)) :
    freq H i + average (fun d => freq (W d) i) < 1 := by
  simp only [freq,average,a,b,code_sizes.2.1,div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum]
  rcases c with ⟨u,v⟩ | ⟨u,v⟩ <;> norm_num [u,v]

theorem log_lt_base (H : Fam) (W : Draw → Fam)
    (a : H.card = 1310721) (b : ∀ d, (W d).card = 1180672) :
    average (fun d => Real.log (W d).card) < Real.log H.card := by
  have h : Real.log 1180672 < Real.log 1310721 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  simp only [average,b,a,sum_const,card_univ,code_sizes.2.1,nsmul_eq_mul]
  norm_num
  linarith

def Violates (H : Fam) (W : Draw → Fam) : Prop :=
  ∅ ∈ H ∧ univ ∈ H ∧ joinStable H H ∧
  (∀ d, (W d).Nonempty ∧ joinStable (W d) (W d) ∧ joinStable (W d) H) ∧
  (∀ i, freq H i + average (fun d => freq (W d) i) < 1) ∧
  average (fun d => Real.log (W d).card) < Real.log H.card

theorem strict_bad (H : Fam) (W : Draw → Fam) (r : ∅ ∈ H ∧ univ ∈ H)
    (s : H.card = 1310721 ∧ joinStable H H ∧
      ∀ d, (W d).card = 1180672 ∧ joinStable (W d) (W d) ∧ joinStable (W d) H)
    (t : ∀ i, (deg H i = 655360 ∧ ∑ d, deg (W d) i = 40423424) ∨
      (deg H i = 1048576 ∧ ∑ d, deg (W d) i = 16883712)) :
    Violates H W := by
  have b (d : Draw) := (s.2.2 d).1
  refine ⟨r.1,r.2,s.2.1,fun d => ⟨?_,(s.2.2 d).2⟩,?_,log_lt_base H W s.1 b⟩
  · rw [← card_pos,b]
    decide
  · exact fun i => strict_sum H W s.1 b i (t i)

#print axioms strict_sum
#print axioms log_lt_base
#print axioms strict_bad
end Frankl214
