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

structure sizes (u v : Finset I) (a b t : Fin 3 → Finset I) (k l : ℕ) : Prop
    extends parts u v a b t where
  su : u.card = 3 * k
  sa : ∀ i, (a i).card = k
  sb : ∀ i, (b i).card = l
  st : ∀ i, (t i).card = 2 * l
  pos : 0 < k
  cover : ∀ d ∈ v, (∃ i, d ∈ a i) ∨ (∃ i j, i ≠ j ∧ d ∈ t i ∧ d ∈ t j)

lemma band_card (h : Disjoint x y) : (band x y).card = 2 ^ y.card := by
  unfold band
  rw [← card_powerset,card_image_iff]
  intro r hr s hs he
  have h1 : r ⊆ y := mem_powerset.mp hr
  have h2 : s ⊆ y := mem_powerset.mp hs
  have eq : x ∪ r = x ∪ s := he
  ext d
  by_cases hd : d ∈ x
  · exact iff_of_false (fun hu => disjoint_left.mp h hd (h1 hu))
      (fun hu => disjoint_left.mp h hd (h2 hu))
  · have ha : d ∈ x ∪ r ↔ d ∈ x ∪ s := by rw [eq]
    simpa [hd] using ha

lemma strip_count (h : ∀ i, (a i).card = k) : (strips a).card ≤ 3 * 2 ^ k := by
  unfold strips
  refine card_biUnion_le.trans ?_
  simp [h]

lemma band_card_of (g : sizes u v a b t k l) (i : Fin 3) :
    (band (a i) (t i)).card = 2 ^ (2*l) := by
  rw [band_card ((g.atu i).mono_left (g.aa i)),g.st i]

theorem small_count (g : sizes u v a b t k l) :
    (small a b t).card ≤ 3 * 2^k + 3 * 2^l + 3 * 2^(2*l) := by
  unfold small
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (card_union_le _ _).trans (Nat.add_le_add (strip_count g.sa) (strip_count g.sb))
  · refine card_biUnion_le.trans ?_
    simp [band_card_of g]

theorem big_count (g : sizes u v a b t k l) :
    2^(3*k) ≤ (big u v a b t).card := by
  rw [← g.su, ← card_powerset]
  exact card_le_card (fun x h => in_big.mpr (.inr (.inl (mem_powerset.mp h))))

lemma disjoint_band (g : sizes u v a b t k l) (h : i ≠ j) :
    Disjoint (band (a i) (t i)) (band (a j) (t j)) := by
  refine disjoint_left.mpr ?_
  intro x hi hj
  obtain ⟨r,_,er⟩ := in_band.mp hi
  obtain ⟨s,hs,es⟩ := in_band.mp hj
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (a i).card by rw [g.sa];exact g.pos)
  have he : d ∈ a j ∪ s := by
    rw [es, ← er]
    exact mem_union_left _ hd
  exact (mem_union.mp he).elim (disjoint_left.mp (g.pair h) hd)
    (fun e => disjoint_left.mp (g.atu j) (g.aa i hd) (hs e))

def hits (D : Finset (Finset I)) (d : I) := D.filter (fun x => d ∈ x)

lemma band_full (g : sizes u v a b t k l) {d : I} (h : d ∈ a i) :
    2^(2*l) ≤ (hits (small a b t) d).card := by
  rw [← band_card_of g i]
  refine card_le_card ?_
  intro x hx
  refine mem_filter.mpr ⟨band_sub i hx,?_⟩
  obtain ⟨r,_,rfl⟩ := in_band.mp hx
  exact mem_union_left _ h

#print axioms band_card
#print axioms strip_count
#print axioms band_card_of
#print axioms small_count
#print axioms big_count
#print axioms disjoint_band
#print axioms band_full
end Frankl208
