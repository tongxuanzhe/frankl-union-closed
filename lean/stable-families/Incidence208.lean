import Counts208
noncomputable section
open Finset
namespace Frankl208
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

open Real
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
variable {u v x y z : Finset I} {a b t : Fin 3 → Finset I} {i j : Fin 3} {k l : ℕ}

lemma fixed_band (g : sizes u v a b t k l) {d : I} (h : d ∈ t i) :
    2^(2*l) ≤ 2 * (hits (band (a i) (t i)) d).card := by
  have hs : (insert d (a i)) ∩ (t i).erase d = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro y hy
    have hh := mem_inter.mp hy
    rcases mem_insert.mp hh.1 with h0|h0
    · exact (mem_erase.mp hh.2).1 h0
    · exact disjoint_left.mp (g.atu i) (g.aa i h0) (mem_erase.mp hh.2).2
  have sub : band (insert d (a i)) ((t i).erase d) ⊆ hits (band (a i) (t i)) d := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := in_band.mp hx
    refine mem_filter.mpr ⟨in_band.mpr ⟨insert d r,insert_subset_insert d hr |>.trans ?_,?_⟩,
      mem_union_left _ (mem_insert_self _ _)⟩
    · rw [insert_erase h]
    · ext
      simp only [mem_union,mem_insert]
      tauto
  have c := card_le_card sub
  rw [band_card (disjoint_iff_inter_eq_empty.mpr hs),card_erase_of_mem h] at c
  have he := card_pos.mpr (show (t i).Nonempty from ⟨d,h⟩)
  have hh : 2*l = (t i).card - 1 + 1 := by rw [← g.st i];omega
  rw [hh,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left 2 c

lemma band_two (g : sizes u v a b t k l) {d : I} (h : i ≠ j) (hi : d ∈ t i) (hj : d ∈ t j) :
    2^(2*l) ≤ (hits (small a b t) d).card := by
  have h1 := fixed_band g hi
  have h2 := fixed_band g hj
  have hd : Disjoint (hits (band (a i) (t i)) d) (hits (band (a j) (t j)) d) :=
    (disjoint_band g h).mono (filter_subset _ _) (filter_subset _ _)
  have hs : hits (band (a i) (t i)) d ∪ hits (band (a j) (t j)) d ⊆
      hits (small a b t) d := by
    unfold hits
    rw [← filter_union]
    exact filter_subset_filter _ (union_subset (band_sub i) (band_sub j))
  have hn := card_le_card hs
  rw [card_union_of_disjoint hd] at hn
  omega

theorem all_hits (g : sizes u v a b t k l) (d : I) (hd : d ∈ v) :
    2^(2*l) ≤ (hits (small a b t) d).card := by
  rcases g.cover d hd with ⟨i,hi⟩ | ⟨i,j,h,hi,hj⟩
  · exact band_full g hi
  · exact band_two g h hi hj

#print axioms fixed_band
#print axioms band_two
#print axioms all_hits
end Frankl208
