import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

abbrev C := Fin 18
abbrev S := Fin 10
abbrev R := Fin 4
abbrev K := Fin 4
abbrev V := Fin 5
abbrev Cell := K × V
abbrev Point := C ⊕ (R × Cell)
abbrev Draw := C × K
abbrev Word := V → Bool
abbrev HA := Unit ⊕ ((C → Bool) × Option R)
abbrev WB := ((R × V) → Bool) ⊕ ((S → Bool) × Option (R × Word))

def embedC (a : C) (j : S) : C := (⟨j.val, by omega⟩ : C) + a
def liftC (a : C) (f : S → Bool) (x : C) : Bool :=
  if h : (x - a).val < 10 then f ⟨(x - a).val,h⟩ else false

def shape (k : K) (w : Word) (z : Cell) : Bool :=
  if z.1 = k then w z.2 else true

def selectH (o : Option R) (r : R) : Bool := decide (o = some r)

def selectW (k : K) (o : Option (R × Word)) (r : R) (z : Cell) : Bool :=
  match o with
  | none => false
  | some p => if r = p.1 then shape k p.2 z else false

def hbit : HA → Point → Bool
  | .inl _, _ => true
  | .inr p, .inl x => p.1 x
  | .inr p, .inr z => selectH p.2 z.1

def wbit (d : Draw) : WB → Point → Bool
  | .inl _, .inl x => liftC d.1 (fun _ => true) x
  | .inl a, .inr z => shape d.2 (fun v => a (z.1,v)) z.2
  | .inr p, .inl x => liftC d.1 p.1 x
  | .inr p, .inr z => selectW d.2 p.2 z.1 z.2

@[simp] theorem lift_embed (a : C) (f : S → Bool) (j : S) :
    liftC a f (embedC a j) = f j := by
  simp [embedC,liftC]

theorem code_sizes :
    Fintype.card Point = 98 ∧ Fintype.card Draw = 72 ∧
    Fintype.card HA = 1310721 ∧ Fintype.card WB = 1180672 := by
  norm_num [Point, Draw, HA, WB, Word, C, S, R, K, Cell, V, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_option]

def spare (k : K) : K := if k = 0 then 1 else 0

@[simp] theorem spare_ne (k : K) : spare k ≠ k := by
  unfold spare
  split <;> simp_all [Ne.symm]

@[simp] theorem spare_one (k : K) (w : Word) (v : V) :
    shape k w (spare k,v) = true := by simp [shape]

@[simp] theorem same_bit (k : K) (w : Word) (v : V) :
    shape k w (k,v) = w v := by simp [shape]

theorem some_test (r : R) (o : Option R) :
    selectH o r = true ↔ o = some r := by simp [selectH]

theorem spare_test (k : K) (o : Option (R × Word)) (r : R) :
    selectW k o r (spare k,0) = true ↔ o.map Prod.fst = some r := by
  rcases o with _|⟨s,w⟩
  · simp [selectW]
  · by_cases e : r = s <;> simp [selectW,e,Ne.symm]

#print axioms lift_embed
#print axioms code_sizes
#print axioms spare_ne
#print axioms spare_one
#print axioms same_bit
#print axioms some_test
#print axioms spare_test
end Frankl214
