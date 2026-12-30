import Code214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

def meetH (o p : Option R) : Option R := if o = p then o else none
def cutW (o : Option (R × Word)) (p : Option R) : Option (R × Word) :=
  if o.map Prod.fst = p then o else none

def meetW : Option (R × Word) → Option (R × Word) → Option (R × Word)
  | some (r,w), some (s,v) =>
    if r = s then some (r,fun i => w i && v i) else none
  | _, _ => none

def maskWord (a : R × V → Bool) (o : Option R) : Option (R × Word) :=
  o.map fun r => (r,fun v => a (r,v))
def meetWord (a : R × V → Bool) (o : Option (R × Word)) :
    Option (R × Word) :=
  o.map fun p => (p.1,fun v => a (p.1,v) && p.2 v)

theorem shape_and (k : K) (w v : Word) (z : Cell) :
    shape k (fun i => w i && v i) z = (shape k w z && shape k v z) := by
  unfold shape
  split <;> simp

theorem meet_h (o p : Option R) (r : R) :
    selectH (meetH o p) r = (selectH o r && selectH p r) := by
  by_cases h : o = p
  · simp [meetH,h]
  · by_cases e : o = some r
    · subst o
      simp [meetH,selectH,h,Ne.symm h]
    · simp [meetH,selectH,h,e]

theorem cut_w (k : K) (o : Option (R × Word)) (p : Option R) (r : R)
    (z : Cell) :
    selectW k (cutW o p) r z = (selectW k o r z && selectH p r) := by
  rcases o with _|⟨s,v⟩
  · simp [cutW,selectW]
  by_cases e : r = s
  · subst s
    by_cases f : p = some r
    · simp [cutW,selectW,selectH,f]
    · simp [cutW,selectW,selectH,f,Ne.symm f]
  · by_cases f : some s = p <;> simp [cutW,selectW,e,f]

theorem meet_w (k : K) (o p : Option (R × Word)) (r : R) (z : Cell) :
    selectW k (meetW o p) r z = (selectW k o r z && selectW k p r z) := by
  rcases o with _|⟨s,v⟩ <;> rcases p with _|⟨t,w⟩
  · rfl
  · rfl
  · simp [meetW,selectW]
  by_cases f : s = t
  · subst t
    by_cases e : r = s <;> simp [meetW,selectW,e,shape_and]
  · by_cases e : r = s
    · subst r
      simp [meetW,selectW,f]
    · simp [meetW,selectW,e,f]

theorem mask_word (k : K) (a : R × V → Bool) (p : Option R)
    (r : R) (z : Cell) :
    selectW k (maskWord a p) r z =
    (shape k (fun i => a (r,i)) z && selectH p r) := by
  rcases p with _|s
  · simp [maskWord,selectW,selectH]
  by_cases e : r = s
  · simp [maskWord,selectW,selectH,e]
  · simp [maskWord,selectW,selectH,e,Ne.symm e]

theorem meet_word (k : K) (a : R × V → Bool) (p : Option (R × Word))
    (r : R) (z : Cell) :
    selectW k (meetWord a p) r z =
    (shape k (fun i => a (r,i)) z && selectW k p r z) := by
  rcases p with _|⟨s,w⟩
  · simp [meetWord,selectW]
  by_cases e : r = s <;> simp [meetWord,selectW,e,shape_and]

#print axioms shape_and
#print axioms meet_h
#print axioms cut_w
#print axioms meet_w
#print axioms mask_word
#print axioms meet_word
end Frankl214
