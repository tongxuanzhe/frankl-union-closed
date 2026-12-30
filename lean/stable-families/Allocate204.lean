import Split204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I]

def rate (m : Law (Row I)) (i : I) := m.av (fun x => mark (x i))

structure Account (s : Finset I) (m : Law (Row I)) (flag : I → Bool) (a e : I → ℝ) (D : ℝ) : Prop where
  range : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1
  cover : ∀ i ∈ s, 2 * (rate m i - mark (flag i)) ≤ a i + e i
  total : ∑ i ∈ s, a i = H m (cut s)
  feasible : ∀ t ⊆ s, ∑ i ∈ t, a i ≤ H m (cut t)
  paid : ∑ i ∈ s, (e i)^2 ≤ D

def grow (i : I) (v : ℝ) (d : Law Bool) (a : Bool → I → ℝ) : I → ℝ :=
  update (fun j => d.av (fun z => a z j)) i v

omit [Fintype I] in
theorem grow_sum (i : I) (v : ℝ) (d : Law Bool) (a : Bool → I → ℝ) (s : Finset I)
    (hi : i ∉ s) : ∑ j ∈ s, grow i v d a j = d.av (fun z => ∑ j ∈ s, a z j) := by
  rw [Law.av_sum]; apply sum_congr rfl; intro j hj
  exact update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _

omit [Fintype I] in
theorem grow_insert (i : I) (v : ℝ) (d : Law Bool) (a : Bool → I → ℝ) (s : Finset I)
    (hi : i ∉ s) : ∑ j ∈ insert i s, grow i v d a j =
      v + d.av (fun z => ∑ j ∈ s, a z j) := by
  rw [sum_insert hi,grow_sum _ _ _ _ _ hi,grow,update_self]

omit [Fintype I] in
theorem grow_sq (i : I) (v : ℝ) (d : Law Bool) (a : Bool → I → ℝ) (s : Finset I)
    (hi : i ∉ s) : ∑ j ∈ insert i s, (grow i v d a j)^2 ≤
      v^2 + d.av (fun z => ∑ j ∈ s, (a z j)^2) := by
  rw [sum_insert hi,Law.av_sum,grow,update_self]
  apply add_le_add le_rfl
  apply sum_le_sum; intro j hj
  have h : j ≠ i := fun he => hi (he ▸ hj)
  simp only [update_of_ne h]
  exact d.av_sq (fun z => a z j)

def Answers (i : I) (k : Bool → Law (Row I)) :=
  ∀ z x, 0 < (k z).w x → x i=z

theorem branch_rate (i : I) (d : Law Bool) (k : Bool → Law (Row I)) (h : Answers i k) :
    rate (d.bind k) i=d.w true := by
  unfold rate; rw [Law.bind_av]
  have e (z) : (k z).av (fun x => mark (x i))= mark z := by
    apply Eq.trans _ ((k z).const_av _)
    exact (k z).av_congr' fun x hx => by rw [h z x hx]
  simp only [e]; simp [Law.av,mark]

theorem branch_entropy (i : I) (d : Law Bool) (k : Bool → Law (Row I)) (h : Answers i k)
    (s : Finset I) :
    H (d.bind k) (cut (insert i s)) = bh (d.w true)+d.av (fun z => H (k z) (cut s)) := by
  have hk : Reveals k (cut (insert i s)) (fun x => x i) := by
    intro z x hx; simp [cut,h z x hx]
  rw [H_disjoint d k _ _ hk,H_bit]
  apply congrArg (bh (d.w true) + ·)
  apply d.av_congr; intro z
  rw [H_self,H_self]
  apply Law.av_congr'; intro x hx
  congr 3
  rw [Law.push_w,Law.push_w]
  apply Law.av_congr'; intro y hy
  simp [cut_iff,h z y hy,h z x hx]

#print axioms grow_sum
#print axioms grow_insert
#print axioms grow_sq
#print axioms branch_rate
#print axioms branch_entropy
end Frankl204
