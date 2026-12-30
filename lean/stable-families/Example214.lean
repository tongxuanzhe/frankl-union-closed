import Strict214
import Freq214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

theorem local_counterexample : Violates Base Test :=
  strict_bad Base Test both_rows setting degree_cases

theorem counterexample_on_98_points :
    Fintype.card Point = 98 ∧ Fintype.card Draw = 72 ∧
    ∃ (H : Fam) (W : Draw → Fam),
      H.card = 1310721 ∧ (∀ d, (W d).card = 1180672) ∧
      ∅ ∈ H ∧ univ ∈ H ∧ joinStable H H ∧
      (∀ d, (W d).Nonempty ∧ joinStable (W d) (W d) ∧ joinStable (W d) H) ∧
      (∀ i, freq H i + average (fun d => freq (W d) i) < 1) ∧
      average (fun d => Real.log (W d).card) < Real.log H.card :=
  ⟨code_sizes.1,code_sizes.2.1, Base, Test, setting.1,
    fun d => (setting.2.2 d).1, local_counterexample⟩

#print axioms local_counterexample
#print axioms counterexample_on_98_points
end Frankl214
