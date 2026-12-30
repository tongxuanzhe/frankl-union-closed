import Cond211
import Coin211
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

lemma reverse_term (ha : ∀ i ∈ v, x i ∈ A)
    (hit : ∀ i ∈ v, b i = true → k i = true)
    (hb : ∀ a ∈ A, wt v w (pair x b) (a,true) = p a)
    (hk : ∀ a ∈ A, wt v w (pair (pair x k) b) ((a,true),false) = (1-r)*u a) :
    CE v w (pair x k) b = ∑ a ∈ A, chip (p a) ((1-r)*u a) := by
  have hx : ∀ i ∈ v, pair x k i ∈ A ×ˢ ({true,false} : Finset Bool) :=
    fun i hi => mem_product.mpr ⟨ha i hi,by change k i ∈ ({true,false} : Finset Bool); cases k i <;> simp⟩
  rw [chip_ent b hx,sum_product]
  refine sum_congr rfl fun a ha' => ?_
  have he : wt v w (pair (pair x k) b) ((a,true),true) = wt v w (pair x b) (a,true) := by
    unfold wt
    apply sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [mem_filter,pair,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1,h.2.1.1,h.2.2⟩,fun h => ⟨h.1,⟨h.2.1,hit i h.1 h.2.2⟩,h.2.2⟩⟩
  have hz : wt v w (pair (pair x k) b) ((a,false),true) = 0 := by
    unfold wt
    have h : (v.filter fun i => pair (pair x k) b i = ((a,false),true)) = ∅ := by
      ext i
      simp only [mem_filter,pair,Prod.mk.injEq,notMem_empty,iff_false]
      exact fun hi => by simpa [hit i hi.1 hi.2.2] using hi.2.1.2
    rw [h,sum_empty]
  simp [he,hz,hk a ha',hb a ha',chip_swap 0]

lemma fresh_term (hw : ∀ i ∈ v, 0 < w i)
    (ha : ∀ i ∈ v, x i ∈ A) (hz : ∀ i ∈ v, z i ∈ B)
    (read : ∀ i ∈ v, ∀ j ∈ v, x i = x j → z i = z j → d i = d j ∧ b i = b j)
    (hp : ∀ a ∈ A, 0 ≤ p a) (hu : ∀ a ∈ A, 0 ≤ u a)
    (m : J → K → ℝ) (hm : ∀ a ∈ A, ∀ c ∈ B, 0 ≤ m a c)
    (hs : ∀ a ∈ A, 1-r ≤ ∑ c ∈ B, m a c)
    (h1 : ∀ a ∈ A, ∀ c ∈ B, m a c * u a ≤ wt v w (pair (pair x z) k) ((a,c),true))
    (h0 : ∀ a ∈ A, ∀ c ∈ B, m a c * (p a+u a) ≤ wt v w (pair (pair x z) k) ((a,c),false)) :
    ∑ a ∈ A, (1-r) * chip (u a) (p a+u a) ≤ CE v w (pair (pair x d) b) k := by
  have he : E v w (pair (pair x z) (pair (pair x d) b)) = E v w (pair x z) := by
    apply same_entropy
    intro i hi j hj
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun e => e.1,fun e => ⟨e,⟨e.1,(read i hi j hj e.1 e.2).1⟩,(read i hi j hj e.1 e.2).2⟩⟩
  have hf : E v w (pair (pair (pair x z) (pair (pair x d) b)) k) = E v w (pair (pair x z) k) := by
    apply same_entropy
    intro i hi j hj
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,⟨e.1.1,(read i hi j hj e.1.1 e.1.2).1⟩,
      (read i hi j hj e.1.1 e.1.2).2⟩,e.2⟩⟩
  have hcond := conditioning (x := pair (pair x d) b) (z := k)
    (s := pair (pair x z) (pair (pair x d) b)) (f := Prod.snd) hw (fun _ _ => rfl)
  have hcond' : CE v w (pair x z) k ≤ CE v w (pair (pair x d) b) k := by
    simpa only [CE,he,hf] using hcond
  refine le_trans ?_ hcond'
  have ha' : ∀ i ∈ v, pair x z i ∈ A ×ˢ B := fun i hi => mem_product.mpr ⟨ha i hi,hz i hi⟩
  rw [chip_ent k ha',sum_product]
  refine sum_le_sum fun a ia => ?_
  have ht := add_nonneg (hp a ia) (hu a ia)
  refine le_trans (mul_le_mul_of_nonneg_right (hs a ia) (chip_nonneg (hu a ia) ht)) ?_
  rw [sum_mul]
  refine sum_le_sum fun c ic => ?_
  rw [←chip_scale]
  refine le_trans (chip_grows (mul_nonneg (hm a ia c ic) (hu a ia)) (h1 a ia c ic)
    (mul_nonneg (hm a ia c ic) ht)) ?_
  rw [chip_swap,chip_swap (wt _ _ _ ((a,c),true)) (wt _ _ _ ((a,c),false))]
  exact chip_grows (mul_nonneg (hm a ia c ic) ht) (h0 a ia c ic)
    (wt_nonneg (fun i hi => (hw i hi).le) _ _)

#print axioms reverse_term
#print axioms fresh_term
end Frankl211
