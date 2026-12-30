import Gibbs211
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

def CE (v : Finset I) (w : I → ℝ) (x : I → J) (z : I → K) : ℝ :=
  E v w (pair x z) - E v w x

theorem conditioning {s : I → L} {f : L → J}
    (hw : ∀ i ∈ v, 0 < w i) (hz : ∀ i ∈ v, x i = f (s i)) :
    CE v w s z ≤ CE v w x z := by
  let r : L → K → ℝ := fun a b => post v w x z (f a) b
  have h := score_gibbs hw s z (r := r)
    (fun a b => post_nonneg (fun i hi => (hw i hi).le) x z (f a) b)
    (fun a => post_sum x z (f a))
    (fun i hi => by unfold r; rw [← hz i hi]; exact post_pos hw x z hi)
  have he : (∑ i ∈ v, w i * log (r (s i) (z i))) = E v w x - E v w (pair x z) := by
    rw [←post_ent hw]
    exact sum_congr rfl fun i hi => by unfold r; rw [←hz i hi]
  rw [he] at h
  unfold CE
  linarith only [h]

lemma weight_ent {u : Finset J} (hu : ∀ i ∈ v, x i ∈ u) :
    E v w x = - ∑ a ∈ u, tlog (wt v w x a) := by
  unfold E
  rw [grouped hu w (fun a => -log (wt v w x a))]
  simp [tlog]

lemma bool_total (z : I → Bool) (a : J) :
    wt v w (pair x z) (a,true) + wt v w (pair x z) (a,false) = wt v w x a := by
  have h := marginal (v := v) (u := ({true,false} : Finset Bool)) (z := z)
    (fun i _ => by cases z i <;> simp) x w a
  simpa using h

lemma chip_ent {u : Finset J} (z : I → Bool) (hu : ∀ i ∈ v, x i ∈ u) :
    CE v w x z = ∑ a ∈ u, chip (wt v w (pair x z) (a,true)) (wt v w (pair x z) (a,false)) := by
  have hx : ∀ i ∈ v, pair x z i ∈ u ×ˢ ({true,false} : Finset Bool) :=
    fun i hi => mem_product.mpr ⟨hu i hi,by change z i ∈ ({true,false} : Finset Bool); cases z i <;> simp⟩
  unfold CE
  rw [weight_ent hx,weight_ent hu,sum_product,sub_neg_eq_add,←sum_neg_distrib,←sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold chip
  rw [bool_total]
  simp
  ring

theorem entropy_exchange (hw : ∀ i ∈ v, 0 < w i)
    (z : I → K) (d : I → L) (b : I → Bool) :
    CE v w (pair x d) b + CE v w (pair (pair x d) b) z -
       CE v w (pair x z) b ≤ CE v w (pair x d) z := by
  have h := conditioning (x := pair x z) (z := b) (s := pair (pair x d) z)
    (f := fun a => (a.1.1,a.2)) hw (fun _ _ => rfl)
  have e : E v w (pair (pair (pair x d) b) z) = E v w (pair (pair (pair x d) z) b) := by
    apply same_entropy
    simp [pair,and_comm,and_left_comm,and_assoc]
  unfold CE at *
  linarith only [e,h]

#print axioms conditioning
#print axioms weight_ent
#print axioms bool_total
#print axioms chip_ent
#print axioms entropy_exchange
end Frankl211
