import Least207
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

def uniqueCost (s : Finset I) (u : I → ℕ) : Prop :=
  ∀ x ⊆ s, ∀ z ⊆ s, cost u x = cost u z → x = z

def cheap (i : I) (u : I → ℕ) (j : I) := if j = i then 1 else 2 * u j

lemma cost_no {x : Finset I} (h : i ∉ x) :
    cost (cheap i u) x = 2 * cost u x := by
  unfold cost
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  simp [cheap, show j ≠ i by rintro rfl; exact h hj]

lemma cost_form (i : I) (u : I → ℕ) (x : Finset I) :
    cost (cheap i u) x = 2 * cost u (x.erase i) + if i ∈ x then 1 else 0 := by
  by_cases hi : i ∈ x
  · have hh := add_sum_erase x (cheap i u) hi
    rw [ite_eq_left hi, ← cost_no (notMem_erase i x)]
    simpa only [cost, cheap, ite_true, add_comm] using hh.symm
  · rw [cost_no hi, erase_eq_of_notMem hi, ite_eq_right hi, add_zero]

lemma rem_subset {x : Finset I} (h : x ⊆ insert i s) : x.erase i ⊆ s := by
  intro j hj
  obtain ⟨hne,hm⟩ := mem_erase.mp hj
  exact (mem_insert.mp (h hm)).resolve_left hne

lemma unique_cheap (hu : uniqueCost s u) (i : I) :
    uniqueCost (insert i s) (cheap i u) := by
  intro x hx z hz he
  rw [cost_form,cost_form] at he
  have hc : cost u (x.erase i) = cost u (z.erase i) := by split_ifs at he <;> omega
  have h1 := hu _ (rem_subset hx) _ (rem_subset hz) hc
  by_cases hxi : i ∈ x
  · have hzi : i ∈ z := by by_contra hn; rw [ite_eq_left hxi, ite_eq_right hn] at he; omega
    rw [← insert_erase hxi,← insert_erase hzi,h1]
  · have hzi : i ∉ z := by intro h; rw [ite_eq_right hxi, ite_eq_left h] at he; omega
    simpa [hxi,hzi] using h1

def choices (s : Finset I) (u : I → ℕ) (A : Finset (Finset I))
    (B : Finset I → Finset I) : Prop :=
  ∀ x ∈ A, Opt s u (Gen A x) ∅ (B x)

def spans (s : Finset I) (A : Finset (Finset I)) :=
  ∀ x ∈ A, Gen A x s

theorem choose_codes (hu : uniqueCost s u) (hs : spans s A) :
    ∃ B, choices s u A B := by
  have hh : ∀ x : Finset I, ∃ b, x ∈ A → Opt s u (Gen A x) ∅ b := by
    intro x
    by_cases hx : x ∈ A
    · let T := s.powerset.filter (fun b => Gen A x b)
      have ht : s ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hs x hx⟩
      obtain ⟨b,hb,hm⟩ := T.exists_min_image (cost u) ⟨s,ht⟩
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      have hb3 := mem_powerset.mp hb1
      refine ⟨b, fun _ => ⟨hb3,by simpa using hb2,?_⟩⟩
      intro k hk hg
      have hk' : k ∈ T := mem_filter.mpr ⟨mem_powerset.mpr hk,by simpa using hg⟩
      rcases (hm k hk').eq_or_lt with he|hl
      · exact Or.inl (hu k hk b hb3 he.symm)
      · exact Or.inr hl
    · exact ⟨∅,fun h => False.elim (hx h)⟩
  choose B hB using hh
  exact ⟨B,hB⟩

#print axioms cost_no
#print axioms cost_form
#print axioms rem_subset
#print axioms unique_cheap
#print axioms choose_codes
end Frankl207
