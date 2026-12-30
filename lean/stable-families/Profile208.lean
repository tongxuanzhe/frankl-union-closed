import Ideal208
import Model208
import Incidence208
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

def valid (v : Finset I) (D : Finset (Finset I)) : Prop :=
  v.Nonempty ∧ (∀ x ∈ D, x ⊆ v) ∧ ∅ ∈ D ∧ v ∈ D ∧ intersectionTable D

def budget (v : Finset I) (D : Finset (Finset I)) (w : I → ℝ) : Prop :=
  (∀ d ∈ v, 0 ≤ w d) ∧ ∑ d ∈ v, w d = log D.card

def invoice (v : Finset I) (E : Finset (Finset I)) (w : I → ℝ) : ℝ :=
  ∑ d ∈ v, w d * (hits E d).card

def passes (v : Finset I) (E : Finset (Finset I)) (w : I → ℝ) (c : ℝ) : Prop :=
  invoice v E w ≤ c * E.card * log E.card

def uniformClaim (c : ℝ) : Prop :=
  ∀ (I : Type) [DecidableEq I] (v : Finset I) (D : Finset (Finset I)), valid v D →
    ∃ w : I → ℝ, budget v D w ∧
      ∀ E : Finset (Finset I), E.Nonempty → lower D E → passes v E w c

theorem model_valid (g : sizes u v a b t k l) : valid v (big u v a b t) := by
  refine ⟨?_,fun _ h => big_inside g.1 h,in_big.mpr (.inr (.inl (empty_subset _))),
    in_big.mpr (.inl rfl),big_closed g.1⟩
  have ha : (a 0).Nonempty := card_pos.mp (by rw [g.sa]; exact g.pos)
  exact ha.mono ((g.aa 0).trans g.sub)

lemma bill_lower (g : sizes u v a b t k l) (h : budget v (big u v a b t) w) :
    2^(2*l) * log (big u v a b t).card ≤ invoice v (small a b t) w := by
  rw [← h.2,mul_comm,sum_mul]
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast all_hits g d hd) (h.1 d hd)

lemma log_lower {M S : ℕ} (hm : 2^S ≤ M) :
    (S : ℝ) * log 2 ≤ log M := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hm)

lemma log_upper {M S : ℕ} (h0 : 0 < M) (hm : M ≤ 2^S) :
    log M ≤ (S : ℝ) * log 2 := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hm)

theorem numeric_test (g : sizes u v a b t k l) (h : budget v (big u v a b t) w)
    (hw : passes v (small a b t) w c) (h0 : 0 ≤ c)
    {p r : ℕ} (hm : 3 * 2^k + 3 * 2^l + 3 * 2^(2*l) ≤ p) (hp : p ≤ 2^r) :
    (2:ℝ)^(2*l) * (3*k) ≤ c * p * r := by
  have hs := (small_count g).trans hm
  have ht : 0 < (small a b t).card := card_pos.mpr (small_ne a b t)
  have hL := log_lower (big_count g)
  have hR := log_upper ht (hs.trans hp)
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
  calc
    _ = 2^(2*l) * (((3*k:ℕ):ℝ) * log 2) := by push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
    _ ≤ _ := bill_lower g h
    _ ≤ _ := hw
    _ ≤ c * p * ((r:ℝ) * log 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) h0) hR
        (log_nonneg (by exact_mod_cast ht)) (by positivity)
    _ = _ := by ring

#print axioms model_valid
#print axioms bill_lower
#print axioms log_lower
#print axioms log_upper
#print axioms numeric_test
end Frankl208
