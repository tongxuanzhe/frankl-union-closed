import Tickets208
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

lemma combine_tickets (hd : d ∉ v)
    (hp : (posSlice D d).Nonempty) (hn : (negSlice D d).Nonempty)
    (ha : allowance v (posSlice D d) f) (hb : allowance v (negSlice D d) g) :
    ∃ w, allowance (insert d v) D w := by
  have hs := split_nonneg (by exact_mod_cast card_pos.mpr hp : (0:ℝ)<(posSlice D d).card)
    (by exact_mod_cast card_pos.mpr hn : (0:ℝ)<(negSlice D d).card)
  refine ⟨overrideAt d (splitCost (posSlice D d).card (negSlice D d).card)
    (fun i => f i + g i),override_nonneg hs (fun e he => add_nonneg (ha.1 e he) (hb.1 e he)),?_,?_⟩
  · rw [sum_override_at hd,sum_add_distrib,ha.2.1,hb.2.1,← cut_card D d,Nat.cast_add]
    unfold splitCost
    ring
  intro r
  have h : d ∉ v ∩ r := fun h => hd (mem_inter.mp h).1
  by_cases hc : d ∈ r
  · rw [insert_inter_of_mem hc,sum_override_at h]
    exact joined_ticket hp hn ha hb (cut_card D d) (trace_add D hc)
  · rw [insert_inter_of_notMem hc,sum_override h]
    exact next_ticket hp hn ha hb (filter_subset _ _) (filter_subset _ _) (cut_card D d) r

theorem allowance_exists (h : reads v D) (he : D.Nonempty) :
    ∃ f, allowance v D f := by
  induction v using Finset.induction_on generalizing D with
  | empty =>
    have hD : D.card ≤ 1 := card_le_one.mpr (fun x hx y hy => h hx hy (by simp))
    have h1 : D.card = 1 := by have h2 := card_pos.mpr he;omega
    refine ⟨fun _ => 0,by simp,by simp [h1],?_⟩
    intro r
    have hm : 1 ≤ (traceOf D r).card := card_pos.mpr (he.image _)
    simp only [sum_const_zero,h1,Nat.cast_one,one_mul]
    exact log_nonneg (by exact_mod_cast hm)
  | @insert d v hd ih =>
    by_cases hp : (posSlice D d).Nonempty
    · by_cases hn : (negSlice D d).Nonempty
      · obtain ⟨f,hf⟩ := ih (read_pos h) hp
        obtain ⟨g,hg⟩ := ih (read_neg h) hn
        exact combine_tickets hd hp hn hf hg
      · have hq := cut_union D d
        rw [not_nonempty_iff_eq_empty.mp hn,union_empty] at hq
        have hr := read_pos h
        rw [hq] at hr
        obtain ⟨f,hf⟩ := ih hr he
        exact ⟨_,skip_ticket hd hf⟩
    · have hq := cut_union D d
      rw [not_nonempty_iff_eq_empty.mp hp,empty_union] at hq
      have hr := read_neg h
      rw [hq] at hr
      obtain ⟨f,hf⟩ := ih hr he
      exact ⟨_,skip_ticket hd hf⟩

#print axioms combine_tickets
#print axioms allowance_exists
end Frankl208
