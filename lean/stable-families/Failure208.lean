import Profile208
noncomputable section
open Finset
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {u v x y z : Finset I} {a b t : Fin 3 → Finset I} {i j : Fin 3} {k l : ℕ}

variable {D E : Finset (Finset I)} {w : I → ℝ} {c : ℝ}

abbrev tinyRows := small (mainBlock 7 5) (auxBlock 7 5) (movable 7 5)
abbrev manyRows := big (core 7 5) univ (mainBlock 7 5) (auxBlock 7 5) (movable 7 5)

theorem witness_valid : valid univ manyRows ∧ lower manyRows tinyRows ∧ tinyRows.Nonempty :=
  ⟨model_valid (model_sizes 5 (by decide : 0 < 7)),is_lower (model_parts 7 5),small_ne _ _ _⟩

theorem every_half_weight_fails (f : Point 7 5 → ℝ) (hf : budget univ manyRows f) :
    ¬ passes univ tinyRows f (1/2) := by
  intro h
  have ht := numeric_test (model_sizes 5 (by decide : 0 < 7)) hf h (by norm_num)
    (p:=3552) (r:=12) (by decide) (by decide)
  norm_num at ht

theorem constant_profile_false : ¬ uniformClaim (1/2) := by
  intro h
  obtain ⟨w,h1,h2⟩ := h _ _ _ witness_valid.1
  exact every_half_weight_fails w h1 (h2 _ witness_valid.2.2 witness_valid.2.1)

lemma claim_numerical (hc : uniformClaim c) (hc0 : 0 ≤ c) (hk : 0 < k)
    {p r : ℕ} (hm : 3 * 2^k + 3 * 2^l + 3 * 2^(2*l) ≤ p) (hp : p ≤ 2^r) :
    (2:ℝ)^(2*l) * (3*k) ≤ c * p * r := by
  have g := model_sizes l hk
  obtain ⟨w,hw,he⟩ := hc _ _ _ (model_valid g)
  exact numeric_test g hw (he _ (small_ne _ _ _) (is_lower (model_parts k l))) hc0 hm hp

#print axioms witness_valid
#print axioms every_half_weight_fails
#print axioms constant_profile_false
#print axioms claim_numerical
end Frankl208
