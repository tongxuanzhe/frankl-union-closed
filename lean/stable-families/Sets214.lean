import Meet214
import Distinct214
import Mass214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

abbrev Fam := Finset (Finset Point)
variable {I J : Type} [Fintype I] [Fintype J]

def urow (v : Point → Bool) : Finset Point :=
  univ.filter fun i => v i = false

def table (v : I → Point → Bool) : Fam := univ.image (fun i => urow (v i))
def joinStable (A B : Fam) := ∀ a ∈ A, ∀ b ∈ B, a ∪ b ∈ A
def deg (A : Fam) (i : Point) : ℕ := (A.filter fun a => i ∈ a).card

@[simp] theorem mem_urow {v : Point → Bool} {i : Point} :
    i ∈ urow v ↔ v i = false := by simp [urow]

theorem urow_inj : Function.Injective urow := by
  intro v w h
  funext i
  have e : v i = false ↔ w i = false := by rw [← mem_urow,← mem_urow,h]
  cases ev : v i <;> cases ew : w i <;> simp_all

theorem table_size (v : I → Point → Bool) (hin : Function.Injective v) :
    (table v).card = Fintype.card I := by
  exact (card_image_of_injective _ (urow_inj.comp hin)).trans card_univ

theorem table_stability {v : I → Point → Bool} {w : J → Point → Bool}
    (e : ClosedPair v w) : joinStable (table v) (table w) := by
  intro a ha b hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz⟩ := e x y
  refine mem_image.mpr ⟨z,mem_univ _,?_⟩
  ext i
  simp [hz]
  cases v x i <;> simp

theorem degree_and_count (v : I → Point → Bool) (hin : Function.Injective v)
    (i : Point) : deg (table v) i + count v i = Fintype.card I := by
  unfold deg table
  have hi : Set.InjOn (fun j => urow (v j)) ↑(univ : Finset I) := (urow_inj.comp hin).injOn
  rw [card_filter, sum_image hi]
  unfold count
  rw [← sum_add_distrib]
  have f (a : I) : (if i ∈ urow (v a) then 1 else 0) + (v a i).toNat = 1 := by
    simp only [mem_urow]
    cases v a i <;> rfl
  simp_rw [f]
  simp

def Base : Fam := table hbit
def Test (d : Draw) : Fam := table (wbit d)


theorem got_rows (v : I → Point → Bool) (x y : I)
    (e : ∀ i, v x i = true) (f : ∀ i, v y i = false) :
    ∅ ∈ table v ∧ univ ∈ table v := by
  constructor
  · refine mem_image.mpr ⟨x,mem_univ _,?_⟩
    ext i
    simp [e]
  · refine mem_image.mpr ⟨y,mem_univ _,?_⟩
    ext i
    simp [f]

theorem both_rows : ∅ ∈ Base ∧ univ ∈ Base :=
  got_rows hbit (.inl ()) (.inr (fun _ => false,none))
    (fun i => by cases i <;> rfl)
    (fun i => by cases i <;> simp [hbit,selectH])

theorem setting_aux (v : I → Point → Bool) (w : Draw → J → Point → Bool)
    (a : Function.Injective v) (b : ∀ d, Function.Injective (w d))
    (c : ClosedPair v v) (f : ∀ d, ClosedPair (w d) (w d))
    (e : ∀ d, ClosedPair (w d) v)
    (ci : Fintype.card I = 1310721) (cj : Fintype.card J = 1180672) :
    (table v).card = 1310721 ∧ joinStable (table v) (table v) ∧
    ∀ d, (table (w d)).card = 1180672 ∧ joinStable (table (w d)) (table (w d)) ∧
      joinStable (table (w d)) (table v) :=
  ⟨(table_size _ a).trans ci, table_stability c, fun d =>
    ⟨(table_size _ (b d)).trans cj,table_stability (f d),table_stability (e d)⟩⟩

theorem setting :
    Base.card = 1310721 ∧ joinStable Base Base ∧
    ∀ d, (Test d).card = 1180672 ∧ joinStable (Test d) (Test d) ∧
      joinStable (Test d) Base :=
  setting_aux hbit wbit h_unique w_unique mask_closed table_closed table_stable
    code_sizes.2.2.1 code_sizes.2.2.2

#print axioms mem_urow
#print axioms urow_inj
#print axioms table_size
#print axioms table_stability
#print axioms degree_and_count
#print axioms got_rows
#print axioms both_rows
#print axioms setting_aux
#print axioms setting
end Frankl214
