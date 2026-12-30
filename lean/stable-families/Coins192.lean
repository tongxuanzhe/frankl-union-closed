import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Tactic.DeriveFintype
namespace Frankl192
set_option maxHeartbeats 800000
inductive Fibre where
  | lower | upper | both
  deriving DecidableEq
open Fibre

def permits (f : Fibre) (bit : Bool) : Bool :=
  match f with
  | lower => !bit
  | upper => bit
  | both => true

def changed (f : Fibre) (record value : Bool) : Bool :=
  match f with
  | lower => !record
  | upper => value
  | both => true

def encode (f : Fibre) (x coin : Bool) : Bool × Bool :=
  match f with
  | upper => (coin,x)
  | _ => (x,coin)

theorem encode_twice (f : Fibre) (x b : Bool) :
    encode f (encode f x b).1 (encode f x b).2 = (x,b) := by
  cases f <;> rfl

theorem encode_allowed (f : Fibre) (x b : Bool) :
    changed f (encode f x b).1 (encode f x b).2 = permits f x := by
  cases f <;> rfl

theorem decode_allowed (f : Fibre) (r v : Bool) :
    permits f (encode f r v).1 = changed f r v := by
  cases f <;> rfl

def compatible (f g h : Fibre) : Prop :=
  ∀ x y, permits f x = true → permits g y = true → permits h (x && y) = true

instance (f g h : Fibre) : Decidable (compatible f g h) := by
  unfold compatible
  infer_instance

theorem lift_meet : ∀ (f g h : Fibre) (r v s w : Bool),
    compatible f g h → changed f r v = true → changed g s w = true →
    changed h (r && s) (v && w) = true := by
  intro f g h
  cases f <;> cases g <;> cases h <;> decide

theorem restore_le : ∀ (f g : Fibre) (r v s w : Bool),
    compatible f g f → changed f r v = true → changed g s w = true →
    (r && s) = r → (v && w) = v →
    ((encode f r v).1 && (encode g s w).1) = (encode f r v).1 := by
  intro f g
  cases f <;> cases g <;> decide

theorem changed_bias : ∀ f : Fibre, ∀ x : Bool, permits f x = true →
    ((encode f x false).2.toNat + (encode f x true).2.toNat)
      = 1 + (if f = upper then 1 else 0) := by
  intro f
  cases f <;> decide

theorem recorded_mean : ∀ f : Fibre, ∀ x : Bool, permits f x = true →
    ((encode f x false).1.toNat + (encode f x true).1.toNat)
      + (if f = upper then 1 else 0) = 2*x.toNat := by
  intro f
  cases f <;> decide

#print axioms encode_twice
#print axioms encode_allowed
#print axioms decode_allowed
#print axioms lift_meet
#print axioms restore_le
#print axioms changed_bias
#print axioms recorded_mean
end Frankl192
