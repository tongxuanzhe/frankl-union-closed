import Fresh211
noncomputable section
open Finset
namespace Frankl211
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

variable {b k : I → Bool} {A : Finset J} {B : Finset K}
  {p u : J → ℝ} {r : ℝ}

theorem signal_step (hw : ∀ i ∈ v, 0 < w i)
    (ha : ∀ i ∈ v, x i ∈ A)
    (hit : ∀ i ∈ v, b i = true → k i = true)
    (hb : ∀ a ∈ A, wt v w (pair x b) (a,true) = p a)
    (hc : ∀ a ∈ A, wt v w (pair x b) (a,false) = u a+(p a+u a))
    (hk : ∀ a ∈ A, wt v w (pair (pair x k) b) ((a,true),false) = (1-r)*u a)
    (fresh : ∑ a ∈ A, (1-r) * chip (u a) (p a+u a) ≤ CE v w (pair (pair x d) b) k) :
    ∑ a ∈ A, through (p a) (u a) r ≤
    (E v w (pair (pair x d) k) - E v w x) -
      (E v w (pair (pair x d) b) - E v w (pair x b)) := by
  have he := entropy_exchange (x := x) hw k d b
  have ht := reverse_term ha hit hb hk
  have hf : CE v w x b = ∑ a ∈ A, chip (p a) (u a+(p a+u a)) := by
    rw [chip_ent b ha]
    exact sum_congr rfl fun a ia => by rw [hb a ia,hc a ia]
  unfold through
  rw [sum_sub_distrib,sum_add_distrib,←ht,←hf]
  unfold CE at *
  linarith only [fresh,he]

theorem signal_sum {m : ℕ} (c : ℕ → I → J) (o : ℕ → I → L)
    (y k : ℕ → I → Bool) (e : ℕ → ℝ) (W : ℕ → ℝ)
    (hc : ∀ j ∈ range m, E v w (pair (c j) (y j)) = E v w (c (j+1)))
    (h0 : ∀ j ∈ range m, E v w (pair (pair (c j) (o j)) (k j)) = W j)
    (h1 : ∀ j ∈ range m, E v w (pair (pair (c j) (o j)) (y j)) = W (j+1))
    (hs : ∀ j ∈ range m, e j ≤
       (E v w (pair (pair (c j) (o j)) (k j)) - E v w (c j)) -
       (E v w (pair (pair (c j) (o j)) (y j)) - E v w (pair (c j) (y j)))) :
    W m - E v w (c m) + (∑ j ∈ range m, e j) ≤ W 0 - E v w (c 0) := by
  let d : ℕ → ℝ := fun j => W j - E v w (c j)
  have ht : ∑ j ∈ range m, e j ≤ ∑ j ∈ range m, (d j - d (j+1)) := by
    refine sum_le_sum fun j hj => ?_
    simpa only [hc j hj,h0 j hj,h1 j hj,d] using hs j hj
  rw [sum_range_sub'] at ht
  unfold d at ht
  linarith only [ht]

#print axioms signal_step
#print axioms signal_sum
end Frankl211
