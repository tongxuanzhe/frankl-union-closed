import Split207
import Upper207
noncomputable section
open Finset
namespace Frankl207
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
variable {s y : Finset I} {A : Finset (Finset I)} {p : I → ℝ} {w : Finset I → ℝ}

variable {u : I → ℕ} {i : I} {B : Finset I → Finset I}

theorem excess_nonpos (ha : IC A) (hb : choices s u A B) (hr : balance s A p w)
    (hp : ∀ i ∈ s, good (p i)) (hw : ∀ x ∈ A, 0 < w x) :
    (∑ i ∈ s, excess A p w B i) ≤ 0 := by
  have h := le_trans (lower ha hb hr hp hw) (upper hb hp hw)
  simp only [fee,add_mul,sum_add_distrib] at h
  unfold excess
  rw [sum_sub_distrib]
  linarith only [h]

lemma extend_bound (hi : i ∉ s) (hu : uniqueCost s u)
    (hp : ∀ j ∈ insert i s, good (p j))
    (hm : ∀ j ∈ s, ratio (p i) ≤ ratio (p j)) (h : boundAt s u p) :
    boundAt (insert i s) (cheap i u) p := by
  intro A w B c ha hb hr hw hc
  have h1 := boundStep hi hu ha hb hr hw hm h
  have h2 := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hc i (mem_insert_self _ _))) (excess_nonpos ha hb hr hp hw)
  have ht := add_nonpos h1 h2
  rw [mul_sum,← sum_add_distrib] at ht
  refine le_trans (le_of_eq ?_) ht
  exact sum_congr rfl (fun _ _ => by ring)

theorem ordered (s : Finset I) (hp : ∀ i ∈ s, good (p i)) :
    ∃ u, uniqueCost s u ∧ boundAt s u p := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s
      refine ⟨fun _ => 0,?_,?_⟩
      · intro x hx z hz he
        rw [subset_empty.mp hx,subset_empty.mp hz]
      · intro A w B c ha hb hr hw hc
        simp
    obtain ⟨i,hi,hm⟩ := s.exists_min_image (fun i => ratio (p i)) hs
    obtain ⟨u,hu,hb⟩ := ih (s.erase i) (erase_ssubset hi)
      (fun j hj => hp j (mem_of_mem_erase hj))
    have hh := extend_bound (notMem_erase i s) hu
      (show ∀ j ∈ insert i (s.erase i), good (p j) by rwa [insert_erase hi])
      (fun j hj => hm j (mem_of_mem_erase hj)) hb
    have hc := unique_cheap hu i
    rw [insert_erase hi] at hh hc
    exact ⟨cheap i u,hc,hh⟩

#print axioms excess_nonpos
#print axioms extend_bound
#print axioms ordered
end Frankl207
