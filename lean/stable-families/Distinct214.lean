import Code214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

theorem pick_unique (k : K) {o p : Option (R × Word)}
    (h : ∀ r z, selectW k o r z = selectW k p r z) : o = p := by
  have main (r : R) : o.map Prod.fst = some r ↔ p.map Prod.fst = some r := by
    rw [← spare_test k, ← spare_test k, h]
  rcases o with _|⟨r,w⟩ <;> rcases p with _|⟨s,v⟩
  · rfl
  · simpa using main s
  · simpa using main r
  · have eq : s = r := by simpa using main r
    subst s
    have hv : w = v := by
      funext i
      simpa [selectW] using h r (k,i)
    rw [hv]

theorem h_unique : Function.Injective hbit := by
  have impossible (a : C → Bool) (o : Option R)
      (h : hbit (.inl ()) = hbit (.inr (a,o))) : False := by
    have ho (r : R) : o = some r := (some_test r o).mp
      (congrFun h (.inr (r,0,0))).symm
    have bad := (ho 0).symm.trans (ho 1)
    exact (by decide : (some (0 : R)) ≠ some 1) bad
  rintro (⟨⟩|⟨a,o⟩) (⟨⟩|⟨b,p⟩) h
  · rfl
  · exact (impossible b p h).elim
  · exact (impossible a o h.symm).elim
  · have ha : a = b := funext fun x => congrFun h (.inl x)
    have hm (r : R) : o = some r ↔ p = some r := by
      rw [← some_test, ← some_test]
      exact iff_of_eq (congrArg (· = true) (congrFun h (.inr (r,0,0))))
    have ho : o = p := by
      rcases o with _|r <;> rcases p with _|s
      · rfl
      · simpa using hm s
      · simpa using hm r
      · exact ((hm r).mp rfl).symm
    rw [ha,ho]

theorem w_unique (d : Draw) : Function.Injective (wbit d) := by
  have impossible (a : R × V → Bool) (p : (S → Bool) × Option (R × Word))
      (h : wbit d (.inl a) = wbit d (.inr p)) : False := by
    have ho (r : R) : p.2.map Prod.fst = some r := by
      apply (spare_test d.2 p.2 r).mp
      have z := congrFun h (.inr (r,spare d.2,0))
      simpa [wbit] using z.symm
    exact (by decide : (some (0 : R)) ≠ some 1) ((ho 0).symm.trans (ho 1))
  rintro (a|⟨f,o⟩) (b|⟨g,p⟩) h
  · have ha : a = b := by
      funext i
      simpa [wbit] using congrFun h (.inr (i.1,d.2,i.2))
    rw [ha]
  · exact (impossible a (g,p) h).elim
  · exact (impossible b (f,o) h.symm).elim
  · have hf : f = g := by
      funext j
      simpa [wbit] using congrFun h (.inl (embedC d.1 j))
    have ho : o = p := pick_unique d.2 (fun r z => congrFun h (.inr (r,z)))
    rw [hf,ho]

#print axioms pick_unique
#print axioms h_unique
#print axioms w_unique
end Frankl214
