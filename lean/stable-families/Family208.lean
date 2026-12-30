import Failure208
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

lemma nine_bound (h : k ≤ 2*l) :
    3*2^k + 3*2^l + 3*2^(2*l) ≤ 2^(2*l+4) := by
  have h1 : (2:ℕ)^k ≤ 2^(2*l) := Nat.pow_le_pow_right (by decide) h
  have h2 : (2:ℕ)^l ≤ 2^(2*l) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add]
  omega

lemma size_scale {n : ℕ} (h : n+k = 2*l) (hn : n ≤ l) :
    n * (3*2^k + 3*2^l + 3*2^(2*l)) ≤ (3*n+6) * 2^(2*l) := by
  have h1 : n * 2^k ≤ 2^(2*l) := by
    rw [← h, pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h2 : n * 2^l ≤ 2^(2*l) := by
    refine (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  linarith

lemma cubic_constraint (hc : uniformClaim c) (hc0 : 0 ≤ c)
    {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * (3*(2*n^2+n)) ≤ c * (3*n+6) * (2*(n^2+n)+4) := by
  let k := 2*n^2+n
  let l := n^2+n
  let p := 3*2^k + 3*2^l + 3*2^(2*l)
  have hk : 0 < k := by unfold k; positivity
  have he : n + k = 2*l := by unfold k l; ring
  have hL := claim_numerical hc hc0 hk (le_refl p) (nine_bound (by omega : k ≤ 2*l))
  have hs : (n:ℝ) * (p:ℝ) ≤ (3*n+6) * (2:ℝ)^(2*l) := by
    exact_mod_cast size_scale he (by unfold l;omega)
  have h1 := mul_le_mul_of_nonneg_left hL (show 0 ≤ (n:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ c*((2*l+4:ℕ):ℝ) by positivity)
  have h3 : (n:ℝ) * (3*(k:ℝ)) ≤ c * (3*n+6) * ((2*l+4:ℕ):ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^(2*l) by positivity)
    linarith
  simpa [k,l] using h3

#print axioms nine_bound
#print axioms size_scale
#print axioms cubic_constraint
end Frankl208
