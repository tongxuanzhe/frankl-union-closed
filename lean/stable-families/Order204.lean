import Sum204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

theorem square_step (x y c r z : ℝ) (h : r ≤ x+c) (hz : 0 ≤ z+y-x) :
    term c x + 2*r*(z+y-x) ≤ 2*(x+c)*z + term c y := by
  unfold term
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hz,sq_nonneg (x-y)]

theorem ordered (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (a : I → ℝ) (E U : ℝ) (he : 0 ≤ E)
    (hall : ∀ T, ∑ i ∈ T, a i ≤ meanH w M T + E)
    (hu : ∀ i, a i+frozen w flag i ≤ U)
    (S : Finset I) (r : ℝ) (hr : r ≤ U) (hl : ∀ i ∈ S, r ≤ a i+frozen w flag i) :
    ∃ d : Ensemble B I, Matches M S d ∧
      (∑ i ∈ S, term (frozen w flag i) (a i)) + 2*r*(meanH w M S+E-∑ i ∈ S, a i)
      ≤ objective w d S + 2*U*E := by
  induction S using Finset.induction_on_min_value (fun i => a i+frozen w flag i) generalizing r with
  | empty =>
    obtain ⟨d,hd,h0⟩ := empty_table w M
    refine ⟨d,hd,?_⟩
    have hz : meanH w M ∅=0 := by
      have hf : cut (∅ : Finset I) = fun _ _ => false := by funext x i; simp [cut]
      simp [meanH,hf,H_const, Law.const_av]
    rw [h0,hz,sum_empty,sum_empty,zero_add,zero_add,sub_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) he
  | insert i S hi hlo ih =>
    obtain ⟨d,hd,ht⟩ := ih _ (hu i) hlo
    obtain ⟨e,he',hc⟩ := advance w M flag hp S i hi d hd
    refine ⟨e,he',?_⟩
    rw [sum_insert hi,sum_insert hi]
    have h := hall (insert i S)
    rw [sum_insert hi] at h
    have g := square_step (a i) (meanH w M (insert i S) - meanH w M S) (frozen w flag i)
      r (meanH w M S + E - ∑ j ∈ S, a j) (hl i (mem_insert_self ..)) (by linarith)
    linarith

def Full (M : Batch B I) (d : Ensemble B I) :=
  ∀ b, d.push (fun t => t b)=M b

def J (w : Law B) (d : Ensemble B I) :=
  prodAv w (fun a b => H d (fun t => cup (t a) (t b)))

theorem full_cut : cut (univ : Finset I)=id := by funext x i; simp [cut]

theorem lower_bound (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (a : I → ℝ) (E U : ℝ) (he : 0 ≤ E) (hu0 : 0 ≤ U)
    (hall : ∀ T, ∑ i ∈ T, a i ≤ meanH w M T + E)
    (hl : ∀ i, 0 ≤ a i+frozen w flag i) (hu : ∀ i, a i+frozen w flag i ≤ U) :
    ∃ d : Ensemble B I, Full M d ∧
      (∑ i, term (frozen w flag i) (a i)) ≤ J w d + 2*U*E := by
  obtain ⟨d,hd,h⟩ := ordered w M flag hp a E U he hall hu univ 0 hu0 (fun i _ => hl i)
  refine ⟨d,?_,?_⟩
  · intro b
    have h1 : readS b (univ : Finset I) = fun t => t b := by
      funext t; rw [readS,full_cut]; rfl
    simpa [h1,full_cut,Law.push_id] using hd b
  have e : objective w d univ=J w d := by
    unfold objective J
    have e' : outE d univ = fun a b => H d (fun t => cup (t a) (t b)) := by
      funext a b; unfold outE outS; rw [full_cut]; rfl
    rw [e']
  simpa [e] using h

#print axioms square_step
#print axioms ordered
#print axioms full_cut
#print axioms lower_bound
end Frankl204
