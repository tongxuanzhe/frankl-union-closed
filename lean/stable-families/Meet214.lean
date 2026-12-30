import Token214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

def ClosedPair {I J : Type} (x : I → Point → Bool) (y : J → Point → Bool) :=
  ∀ a b, ∃ c, ∀ u, x c u = (x a u && y b u)

theorem lift_and (a : C) (f g : S → Bool) (x : C) :
    liftC a (fun i => f i && g i) x = (liftC a f x && liftC a g x) := by
  unfold liftC
  split <;> simp

theorem lift_cut (a : C) (f : S → Bool) (g : C → Bool) (x : C) :
    liftC a (fun i => f i && g (embedC a i)) x = (liftC a f x && g x) := by
  by_cases e : (x - a).val < 10
  · have he : embedC a ⟨(x - a).val,e⟩ = x := by
      change (x - a) + a = x
      simp
    simp [liftC,e,he]
  · simp [liftC,e]

theorem mask_closed : ClosedPair hbit hbit := by
  rintro (⟨⟩|⟨f,o⟩) b
  · exact ⟨b, fun u => by cases u <;> simp [hbit]⟩
  rcases b with _|⟨g,p⟩
  · exact ⟨.inr (f,o),fun u => by cases u <;> simp [hbit]⟩
  refine ⟨.inr (fun i => f i && g i,meetH o p), ?_⟩
  rintro (x|⟨r,z⟩)
  · rfl
  · exact meet_h o p r

theorem table_stable (d : Draw) : ClosedPair (wbit d) hbit := by
  rintro a (⟨⟩|⟨g,p⟩)
  · exact ⟨a,fun u => by cases u <;> simp [hbit]⟩
  rcases a with a|⟨f,o⟩
  · refine ⟨.inr (fun j => true && g (embedC d.1 j),maskWord a p), ?_⟩
    rintro (x|⟨r,z⟩)
    · exact lift_cut d.1 (fun _ => true) g x
    · exact mask_word d.2 a p r z
  · refine ⟨.inr (fun j => f j && g (embedC d.1 j),cutW o p), ?_⟩
    rintro (x|⟨r,z⟩)
    · exact lift_cut d.1 f g x
    · exact cut_w d.2 o p r z

theorem table_closed (d : Draw) : ClosedPair (wbit d) (wbit d) := by
  rintro (a|⟨f,o⟩) (b|⟨g,p⟩)
  · refine ⟨.inl (fun i => a i && b i), ?_⟩
    rintro (x|⟨r,z⟩)
    · simp [wbit]
    · exact shape_and d.2 (fun i => a (r,i)) (fun i => b (r,i)) z
  · refine ⟨.inr (fun i => true && g i,meetWord a p), ?_⟩
    rintro (x|⟨r,z⟩)
    · exact lift_and d.1 (fun _ => true) g x
    · exact meet_word d.2 a p r z
  · refine ⟨.inr (fun i => true && f i,meetWord b o), ?_⟩
    intro u
    rw [Bool.and_comm]
    rcases u with x|⟨r,z⟩
    · exact lift_and d.1 (fun _ => true) f x
    · exact meet_word d.2 b o r z
  · refine ⟨.inr (fun i => f i && g i,meetW o p), ?_⟩
    rintro (x|⟨r,z⟩)
    · exact lift_and d.1 f g x
    · exact meet_w d.2 o p r z

#print axioms lift_and
#print axioms lift_cut
#print axioms mask_closed
#print axioms table_stable
#print axioms table_closed
end Frankl214
