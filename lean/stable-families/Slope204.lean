import Order204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

def slope (q : ℝ) := min 1 (max 0 q)

theorem slope_bd (q : ℝ) : 0 ≤ slope q ∧ slope q ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem clipped_bound (c x q r : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1)
    (h : 2*(r-c) ≤ q) : 2*r*x + slope q * (x-q) ≤ term c x := by
  have a : 2*r*x ≤ 2*c*x+q*x := by nlinarith
  unfold term slope
  rcases le_total q 0 with e|e
  · rw [max_eq_left e, min_eq_right zero_le_one]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg e hx,sq_nonneg x]
  rw [max_eq_right e]
  rcases le_total q 1 with f|f
  · rw [min_eq_right f]; nlinarith [sq_nonneg (x-q)]
  rw [min_eq_left f]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (hy.trans f))]

omit [DecidableEq B] in
theorem delta_bd (w : Law B) (M : Batch B I) (S : Finset I) (i : I) :
    0 ≤ meanH w M (insert i S) - meanH w M S ∧
    meanH w M (insert i S) - meanH w M S ≤ 1 := by
  unfold meanH; rw [←Law.av_sub]
  simp only [cut_entropy,add_sub_cancel_left]
  constructor
  · apply w.av_nn; intro b; apply Law.av_nn; intro x
    exact bh_nn (prob_range ..).1 (prob_range ..).2
  apply w.av_le; intro b; apply Law.av_le; intro x; exact bh_max _

def Upper {I : Type*} [Fintype I] (q : I → ℝ) (r : ℝ) : Finset I :=
  univ.filter fun i => r < slope (q i)

theorem strict_cut (q : I → ℝ) (S : Finset I) (r u : ℝ) (h : r < u)
    (hl : ∀ i ∈ S, u ≤ slope (q i)) (hg : ∀ i ∉ S, slope (q i) ≤ r)
    : S = Upper q r := by
  ext i; simp only [Upper,mem_filter,mem_univ,true_and]
  constructor
  · exact fun hi => h.trans_le (hl i hi)
  intro he; by_contra hn; exact he.not_ge (hg _ hn)

theorem finish_ordered (w : Law B) (M : Batch B I) (d : Ensemble B I)
    (hd : Matches M univ d) :
    Full M d ∧ objective w d univ=J w d := by
  constructor
  · intro b
    have h1 : readS b (univ : Finset I) = fun t => t b := by
      funext t; rw [readS,full_cut]; rfl
    simpa [h1,full_cut,Law.push_id] using hd b
  unfold objective J
  have e' : outE d univ = fun a b => H d (fun t => cup (t a) (t b)) := by
    funext a b; unfold outE outS; rw [full_cut]; rfl
  rw [e']

#print axioms slope_bd
#print axioms clipped_bound
#print axioms delta_bd
#print axioms strict_cut
#print axioms finish_ordered
end Frankl204
