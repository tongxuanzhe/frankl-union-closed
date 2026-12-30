import Sets214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

abbrev Bits := R × V → Bool
def upper (d : Draw) (a : Bits) := urow (wbit d (.inl a))
def joins (A B : Fam) : Fam := (A ×ˢ B).image (fun p => p.1 ∪ p.2)

theorem table_image_mem {I : Type} [Fintype I] (g : I → Point → Bool) (a : I) :
    urow (g a) ∈ table g := mem_image.mpr ⟨a, mem_univ _,rfl⟩

theorem decode_first (d e : Draw) (h : d.2 ≠ e.2) (a b : Bits) (i : R × V) :
    Sum.inr (i.1, d.2, i.2) ∈ upper d a ∪ upper e b ↔ a i = false := by
  simp [upper,wbit,shape,h]

theorem cross_inj (d e : Draw) (h : d.2 ≠ e.2) :
    Function.Injective (fun p : Bits × Bits => upper d p.1 ∪ upper e p.2) := by
  rintro ⟨a,b⟩ ⟨c,g⟩ f
  change upper d a ∪ upper e b = upper d c ∪ upper e g at f
  have h₁ : a = c := by
    funext i
    have u : a i = false ↔ c i = false := by
      rw [← decode_first d e h a b i, ← decode_first d e h c g i,f]
    revert u
    cases a i <;> cases c i <;> simp
  have h₂ : b = g := by
    funext i
    have u : b i = false ↔ g i = false := by
      rw [← decode_first e d h.symm b a i, ← decode_first e d h.symm g c i,
        union_comm (upper e b),f,union_comm (upper e g)]
    revert u
    cases b i <;> cases g i <;> simp
  rw [h₁,h₂]

theorem joins_mem {A B : Fam} {a b : Finset Point} (ha : a ∈ A) (hb : b ∈ B) :
    a ∪ b ∈ joins A B := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

theorem image_lb {I : Type} [Fintype I] (g : I → Finset Point) (n : ℕ)
    (f : Function.Injective g) (A : Fam) (m : ∀ i, g i ∈ A)
    (c : Fintype.card I = n) : n ≤ A.card := by
  have sub : univ.image g ⊆ A := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact m i
  have r := card_le_card sub
  rwa [card_image_of_injective _ f,card_univ,c] at r

theorem cross_aux (d e : Draw) (h : d.2 ≠ e.2) {A B : Fam}
    (m : ∀ a, urow (wbit d (.inl a)) ∈ A)
    (n : ∀ b, urow (wbit e (.inl b)) ∈ B) :
    2^40 ≤ (joins A B).card :=
  image_lb _ _ (cross_inj d e h) (joins A B)
    (fun p => joins_mem (m p.1) (n p.2))
    (by norm_num [Bits,R,V,Fintype.card_fun,Fintype.card_prod])

theorem cross_code {I : Type} [Fintype I] (d e : Draw) (h : d.2 ≠ e.2)
    (f g : I → Point → Bool) (tag : Bits → I)
    (hf : ∀ a, f (tag a) = wbit d (.inl a))
    (hg : ∀ a, g (tag a) = wbit e (.inl a)) :
    2^40 ≤ (joins (table f) (table g)).card := by
  apply cross_aux d e h
  · intro a
    rw [← hf]
    exact table_image_mem f (tag a)
  · intro b
    rw [← hg]
    exact table_image_mem g (tag b)

def Wide (d e : Draw) (f g : WB → Point → Bool) : Prop :=
  d.2 ≠ e.2 → 2^40 ≤ (joins (table f) (table g)).card

theorem cross_big (d e : Draw) : Wide d e (wbit d) (wbit e) :=
  fun h => cross_code d e h (wbit d) (wbit e) Sum.inl (fun _ => rfl) (fun _ => rfl)

#print axioms table_image_mem
#print axioms decode_first
#print axioms cross_inj
#print axioms joins_mem
#print axioms image_lb
#print axioms cross_aux
#print axioms cross_code
#print axioms cross_big
end Frankl214
