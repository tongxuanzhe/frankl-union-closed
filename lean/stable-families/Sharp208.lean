import Family208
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

lemma gap_cubic {s : ℝ} (hs : 1 ≤ s) (hc : c < 1)
    (he : 11 < s * (1-c)) :
    c*(3*s+6)*(2*(s^2+s)+4) < s*(3*(2*s^2+s)) := by
  have hn : 0 < s := by linarith
  have h2 := mul_lt_mul_of_pos_right he (sq_pos_of_pos hn)
  have h3 := mul_le_mul_of_nonneg_right hc.le (sq_nonneg s)
  have h4 := mul_le_mul_of_nonneg_right hc.le hn.le
  have h5 : s ≤ s^2 := by nlinarith
  linarith

theorem best_lower (hc : uniformClaim c) (h0 : 0 ≤ c) : 1 ≤ c := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (11/(1-c))
  have hx : (0:ℝ) < n := lt_trans (div_pos (by norm_num) (sub_pos.mpr h)) hn
  have hn' : 0 < n := by exact_mod_cast hx
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  exact (gap_cubic h1 h ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)).not_ge
    (cubic_constraint hc h0 hn')

theorem fails_below {d : ℝ} (hd : d < 1) (hd0 : 0 ≤ d) :
    ∃ n : ℕ, 0 < n ∧
    (∀ w : Point (2*n^2+n) (n^2+n) → ℝ,
    budget univ (big (core _ _) univ (mainBlock _ _) (auxBlock _ _) (movable _ _)) w →
    ¬ passes univ (small (mainBlock _ _) (auxBlock _ _) (movable _ _)) w d) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (11/(1-d))
  have hx : (0:ℝ) < n := lt_trans (div_pos (by norm_num) (sub_pos.mpr hd)) hn
  have hn' : 0 < n := by exact_mod_cast hx
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  refine ⟨n,hn',?_⟩
  intro w hw he
  let k := 2*n^2+n
  let l := n^2+n
  let p := 3*2^k + 3*2^l + 3*2^(2*l)
  have hk : 0 < k := by unfold k; positivity
  have hh : n + k = 2*l := by unfold k l; ring
  have hL := numeric_test (model_sizes l hk) hw he hd0 (le_refl p) (nine_bound (by omega : k ≤ 2*l))
  have hs : (n:ℝ) * (p:ℝ) ≤ (3*n+6) * (2:ℝ)^(2*l) := by
    exact_mod_cast size_scale hh (by unfold l;omega)
  have h3 := mul_le_mul_of_nonneg_left hL hx.le
  have h4 := mul_le_mul_of_nonneg_left hs (show 0 ≤ d*((2*l+4:ℕ):ℝ) by positivity)
  apply (gap_cubic h1 hd ((div_lt_iff₀ (sub_pos.mpr hd)).mp hn)).not_ge
  have h5 : (n:ℝ) * (3*(k:ℝ)) ≤ d * (3*n+6) * ((2*l+4:ℕ):ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^(2*l) by positivity)
    linarith
  simpa [k,l] using h5

#print axioms gap_cubic
#print axioms best_lower
#print axioms fails_below
end Frankl208
