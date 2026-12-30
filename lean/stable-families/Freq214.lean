import Sets214
import Area214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

theorem deg_base (x : Point) : deg Base x + count hbit x = 1310721 := by
  exact (degree_and_count _ h_unique x).trans code_sizes.2.2.1

theorem deg_test (x : Point) :
    (∑ d, deg (Test d) x) + (∑ d, count (wbit d) x) = 85008384 := by
  have h (d : Draw) : deg (Test d) x + count (wbit d) x = 1180672 := by
    exact (degree_and_count _ (w_unique d) x).trans code_sizes.2.2.2
  rw [← sum_add_distrib]
  simp_rw [h]
  rw [sum_const,card_univ,code_sizes.2.1]
  rfl

theorem degrees_c (x : C) :
    deg Base (.inl x) = 655360 ∧ ∑ d, deg (Test d) (.inl x) = 40423424 := by
  have u := deg_base (.inl x)
  have v := deg_test (.inl x)
  rw [count_hc] at u
  rw [count_wc_avg] at v
  exact ⟨Nat.add_right_cancel (show _ = 655360 + 655361 from u),
    Nat.add_right_cancel (show _ = 40423424 + 44584960 from v)⟩

theorem degrees_r (r : R) (j : K) (v : V) :
    deg Base (.inr (r,j,v)) = 1048576 ∧
    ∑ d, deg (Test d) (.inr (r,j,v)) = 16883712 := by
  have u := deg_base (.inr (r,j,v))
  have w := deg_test (.inr (r,j,v))
  rw [count_hr] at u
  rw [count_wr_avg] at w
  exact ⟨Nat.add_right_cancel (show _ = 1048576 + 262145 from u),
    Nat.add_right_cancel (show _ = 16883712 + 68124672 from w)⟩

theorem degree_cases (i : Point) :
    (deg Base i = 655360 ∧ ∑ d, deg (Test d) i = 40423424) ∨
    (deg Base i = 1048576 ∧ ∑ d, deg (Test d) i = 16883712) := by
  rcases i with x|⟨r,j,v⟩
  · exact .inl (degrees_c x)
  · exact .inr (degrees_r r j v)

#print axioms deg_base
#print axioms deg_test
#print axioms degrees_c
#print axioms degrees_r
#print axioms degree_cases
end Frankl214
