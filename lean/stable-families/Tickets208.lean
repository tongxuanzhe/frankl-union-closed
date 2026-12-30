import Blades208
import Budget208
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

variable {A B : Finset (Finset I)} {d : I} {r : Finset I} {f g : I → ℝ}

def allowance (v : Finset I) (D : Finset (Finset I)) (f : I → ℝ) :=
  (∀ d ∈ v, 0 ≤ f d) ∧ ∑ d ∈ v, f d = D.card * log D.card ∧
    ∀ r, ∑ d ∈ v ∩ r, f d ≤ D.card * log (traceOf D r).card

def overrideAt (d : I) (b : ℝ) (f : I → ℝ) (e : I) :=
  if e = d then b else f e

lemma sum_override (hd : d ∉ v) (u : ℝ) (f : I → ℝ) :
    ∑ e ∈ v, overrideAt d u f e = ∑ e ∈ v, f e := by
  apply sum_congr rfl
  intro i hi
  exact ite_eq_right (show i ≠ d from fun he => hd (he ▸ hi))

lemma sum_override_at (hd : d ∉ v) (p : ℝ) (f : I → ℝ) :
    ∑ e ∈ insert d v, overrideAt d p f e = p + ∑ e ∈ v, f e := by
  rw [sum_insert hd,sum_override hd]
  simp [overrideAt]

lemma override_nonneg {p : ℝ} (hp : 0 ≤ p) (hf : ∀ i ∈ v, 0 ≤ f i) :
    ∀ i ∈ insert d v, 0 ≤ overrideAt d p f i := by
  intro i hi
  unfold overrideAt
  split_ifs with h
  · exact hp
  · exact hf _ ((mem_insert.mp hi).resolve_left h)

lemma skip_ticket (hd : d ∉ v) (hf : allowance v D f) :
    allowance (insert d v) D (overrideAt d 0 f) := by
  refine ⟨override_nonneg le_rfl hf.1,?_,?_⟩
  · rw [sum_override_at hd,zero_add,hf.2.1]
  intro r
  have h : d ∉ v ∩ r := fun h => hd (mem_inter.mp h).1
  by_cases hc : d ∈ r
  · rw [insert_inter_of_mem hc,sum_override_at h,zero_add]
    exact hf.2.2 r
  · rw [insert_inter_of_notMem hc,sum_override h]
    exact hf.2.2 r

lemma next_ticket (h : A.Nonempty) (hh : B.Nonempty) (ha : allowance v A f)
    (hb : allowance v B g) (hsub : A ⊆ D) (hsub' : B ⊆ D)
    (hc : A.card + B.card = D.card) (r : Finset I) :
    ∑ i ∈ v ∩ r, (f i + g i) ≤ D.card * log (traceOf D r).card := by
  have p := (ha.2.2 r).trans (mul_le_mul_of_nonneg_left (trace_log_mono h hsub r)
    (Nat.cast_nonneg _))
  have q := (hb.2.2 r).trans (mul_le_mul_of_nonneg_left (trace_log_mono hh hsub' r)
    (Nat.cast_nonneg _))
  rw [sum_add_distrib, ← hc,Nat.cast_add,add_mul]
  exact add_le_add p q

lemma joined_ticket (h : A.Nonempty) (hh : B.Nonempty) (ha : allowance v A f)
    (hb : allowance v B g) (hc : A.card + B.card = D.card) {r : Finset I}
    (he : (traceOf A r).card + (traceOf B r).card = (traceOf D r).card) :
    splitCost A.card B.card + ∑ i ∈ v ∩ r, (f i + g i)
       ≤ D.card * log (traceOf D r).card := by
  rw [sum_add_distrib, ← hc,← he,Nat.cast_add,Nat.cast_add]
  refine (add_le_add le_rfl (add_le_add (ha.2.2 r) (hb.2.2 r))).trans ?_
  apply split_estimate
  · exact_mod_cast card_pos.mpr h
  · exact_mod_cast card_pos.mpr hh
  · exact_mod_cast card_pos.mpr (h.image _)
  · exact_mod_cast card_pos.mpr (hh.image _)

#print axioms sum_override
#print axioms sum_override_at
#print axioms override_nonneg
#print axioms skip_ticket
#print axioms next_ticket
#print axioms joined_ticket
end Frankl208
