import Blocks208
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

def traceOf (D : Finset (Finset I)) (r : Finset I) := D.image (fun x => x ∩ r)
def reads (v : Finset I) (D : Finset (Finset I)) : Prop :=
  ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ∩ v = y ∩ v → x = y

def posSlice (D : Finset (Finset I)) (d : I) := D.filter (fun x => d ∈ x)
def negSlice (D : Finset (Finset I)) (d : I) := D.filter (fun x => d ∉ x)

lemma cut_card (D : Finset (Finset I)) (d : I) :
    (posSlice D d).card + (negSlice D d).card = D.card :=
  card_filter_add_card_filter_not (fun x => d ∈ x)

lemma cut_union (D : Finset (Finset I)) (d : I) :
    posSlice D d ∪ negSlice D d = D :=
  filter_union_filter_not_eq (fun x => d ∈ x) D

lemma read_pos (h : reads (insert d v) D) : reads v (posSlice D d) := by
  intro x y hx hy he
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨h3,h4⟩ := mem_filter.mp hy
  apply h h1 h3
  rw [inter_insert_of_mem h2, inter_insert_of_mem h4, he]

lemma read_neg (h : reads (insert d v) D) : reads v (negSlice D d) := by
  intro x y hx hy he
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨h3,h4⟩ := mem_filter.mp hy
  apply h h1 h3
  rw [insert_inter,insert_inter,ite_eq_right h2,ite_eq_right h4,he]

lemma trace_log_mono (h : A.Nonempty) (hs : A ⊆ B) (r : Finset I) :
    log (traceOf A r).card ≤ log (traceOf B r).card := by
  apply log_le_log
  · exact_mod_cast card_pos.mpr (h.image _)
  · exact_mod_cast (card_le_card (show traceOf A r ⊆ traceOf B r from image_mono _ hs))

lemma trace_add (D : Finset (Finset I)) (hd : d ∈ r) :
    (traceOf (posSlice D d) r).card + (traceOf (negSlice D d) r).card =
    (traceOf D r).card := by
  have hu : traceOf (posSlice D d) r ∪ traceOf (negSlice D d) r = traceOf D r := by
    unfold traceOf
    rw [← image_union,cut_union]
  have he : Disjoint (traceOf (posSlice D d) r) (traceOf (negSlice D d) r) := by
    refine disjoint_left.mpr ?_
    intro x h1 h2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
    obtain ⟨z,hz,hz'⟩ := mem_image.mp h2
    have hdy : d ∈ y ∩ r := mem_inter.mpr ⟨(mem_filter.mp hy).2,hd⟩
    have e : z ∩ r = y ∩ r := hz'
    rw [← e] at hdy
    exact (mem_filter.mp hz).2 (mem_inter.mp hdy).1
  rw [← card_union_of_disjoint he,hu]

#print axioms cut_card
#print axioms cut_union
#print axioms read_pos
#print axioms read_neg
#print axioms trace_log_mono
#print axioms trace_add
end Frankl208
