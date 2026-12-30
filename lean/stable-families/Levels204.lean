import Bits204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


theorem spacings (s : Finset ℝ) (h : ∀ x ∈ s, 0 ≤ x) :
    ∃ w : ℝ → ℝ, (∀ x ∈ s, 0 ≤ w x) ∧
      ∀ x ∈ s, (∑ t ∈ s, if t ≤ x then w t else 0) = x := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | insert a s ha ih =>
    obtain ⟨w, hw, hd⟩ := ih (fun x hx => h x (mem_insert_of_mem hx))
    have hn : a ∉ s := fun e => (ha a e).false
    have k : ∑ t ∈ s, w t ≤ a := by
      rcases s.eq_empty_or_nonempty with he|he
      · rw [he,sum_empty]; exact h a (mem_insert_self ..)
      obtain ⟨u,hu,hm⟩ := exists_max_image s id he
      apply le_trans _ (ha u hu).le
      conv_rhs => rw [← hd u hu]
      exact (sum_congr rfl fun x hx => (ite_eq_left (show x ≤ u from hm _ hx)).symm).le
    let v := fun x => if x = a then a - ∑ t ∈ s, w t else w x
    have hv (x) (hx : x ∈ s) : v x=w x := ite_eq_right (ha x hx).ne
    refine ⟨v,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp [v,k]
      rw [hv _ hx]; exact hw x hx
    intro x hx
    rw [sum_insert hn]
    rcases mem_insert.mp hx with rfl|hx
    · have e : (∑ t ∈ s, if t ≤ x then v t else 0) = ∑ t ∈ s, w t := by
        apply sum_congr rfl; intro t ht
        rw [ite_eq_left (ha t ht).le, hv _ ht]
      simp [e,v]
    rw [ite_eq_right (ha _ hx).not_ge,zero_add]
    apply Eq.trans _ (hd x hx)
    exact sum_congr rfl fun t ht => by rw [hv _ ht]

theorem threshold (s : Finset ℝ) (h : ∀ x ∈ s, 0 ≤ x) (k : ∀ x ∈ s, x ≤ 1)
    (e : 1 ∈ s) :
    ∃ w : Law ↥s, ∀ x ∈ s, w.av (fun u => if u.val ≤ x then 1 else 0) = x := by
  obtain ⟨w, hw, hd⟩ := spacings s h
  have g : ∑ u : ↥s, w u.val = 1 := by
    rw [sum_coe_sort]
    apply Eq.trans _ (hd 1 e)
    exact sum_congr rfl fun t ht => (ite_eq_left (k t ht)).symm
  refine ⟨⟨_,fun t => hw _ t.property,g⟩,?_⟩
  intro x hx
  unfold Law.av; simp only [mul_ite,mul_one,mul_zero]
  exact (Finset.sum_coe_sort s (fun t => if t ≤ x then w t else 0)).trans (hd x hx)

variable {B : Type*} [Fintype B] [DecidableEq B]

theorem simultaneous (p : B → ℝ) (hn : ∀ b, 0 ≤ p b) (hp : ∀ b, p b ≤ 1) :
    ∃ k : Law (B → Bool), ∀ a b,
      k.av (fun z => mark (z a && z b)) = min (p a) (p b) := by
  let s : Finset ℝ := insert 1 (univ.image p)
  have hm (b : B) : p b ∈ s := mem_insert_of_mem (mem_image_of_mem _ (mem_univ b))
  have h (x) (hx : x ∈ s) : 0 ≤ x ∧ x ≤ 1 := by
    rcases mem_insert.mp hx with rfl|hx
    · simp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact ⟨hn b, hp b⟩
  obtain ⟨w, hw⟩ := threshold s (fun x hx => (h _ hx).1) (fun x hx => (h _ hx).2)
    (mem_insert_self ..)
  refine ⟨w.push (fun t b => decide (t.val ≤ p b)),?_⟩
  intro a b
  have he : min (p a) (p b) ∈ s := by
    rcases min_choice (p a) (p b) with e|e <;> rw [e] <;> exact hm _
  rw [Law.push_av]
  apply Eq.trans _ (hw _ he)
  apply w.av_congr; intro u
  simp [mark]

#print axioms spacings
#print axioms threshold
#print axioms simultaneous
end Frankl204
