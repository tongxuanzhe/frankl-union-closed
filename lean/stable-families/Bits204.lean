import Average204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


theorem log2p : 0 < log 2 := log_pos (by norm_num)
def bh (p : ℝ) := binEntropy p / log 2
def eta (x : ℝ) := -x * log x / log 2

theorem bh0 : bh 0=0 := by simp [bh]
theorem bh1 : bh 1=0 := by simp [bh]
theorem eta0 : eta 0=0 := by simp [eta]
theorem eta1 : eta 1=0 := by simp [eta]

theorem bh_nn {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) : 0 ≤ bh p :=
  div_nonneg (binEntropy_nonneg a b) log2p.le

theorem bh_max (p : ℝ) : bh p ≤ 1 :=
  (div_le_one log2p).2 binEntropy_le_log_two

theorem bh_eta (p : ℝ) : bh p = eta p + eta (1-p) := by
  unfold bh eta binEntropy
  simp only [log_inv]
  ring

theorem eta_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    eta (x*y) = x * eta y + y * eta x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,eta0]
  rcases hy.eq_or_lt with g|g
  · simp [← g,eta0]
  unfold eta; rw [log_mul h.ne' g.ne']; ring

theorem eta_chain {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    eta (x*p) + eta (x*(1-p)) = eta x + x*bh p := by
  rw [eta_mul hx hp,eta_mul hx (sub_nonneg.mpr hp'),bh_eta]; ring

def mark (t : Bool) : ℝ := if t then 1 else 0

theorem mark_nn (t : Bool) : 0 ≤ mark t := by cases t <;> simp [mark]
theorem mark_le (t : Bool) : mark t ≤ 1 := by cases t <;> simp [mark]

theorem site {p q : ℝ} {u v : Bool} (a : 0 ≤ p) (b : p ≤ 1)
    (c : 0 ≤ q) (e : q ≤ 1) (f : u=true → p=1) (g : v=true → q=1) :
    bh p*bh q + mark u*bh q + mark v*bh p ≤ bh (min p q) := by
  cases u <;> cases v
  · simp only [mark,Bool.false_eq_true,↓reduceIte,zero_mul,add_zero]
    rcases le_total p q with h|h
    · rw [min_eq_left h]; exact mul_le_of_le_one_right (bh_nn a b) (bh_max q)
    · rw [min_eq_right h]; exact mul_le_of_le_one_left (bh_nn c e) (bh_max p)
  · simp [g rfl,mark,min_eq_left b,bh1]
  · simp [f rfl,mark,min_eq_right e,bh1]
  · simp [g rfl,f rfl,mark,bh1]

variable {B : Type*} [Fintype B]

theorem avg_site (d : Law B) (p : B → ℝ) (u : B → Bool)
    (hp : ∀ b, 0 ≤ p b) (hq : ∀ b, p b ≤ 1) (h : ∀ b, u b=true → p b=1) :
    (d.av fun b => bh (p b))^2 + 2 * d.av (fun b => mark (u b)) * d.av (fun b => bh (p b)) ≤
    d.av (fun b => d.av fun c => bh (min (p b) (p c))) := by
  have e := d.av_mono (fun b => d.av_mono (fun c => site (hp b) (hq b) (hp c) (hq c)
      (h b) (h c)))
  apply le_trans _ e
  simp only [Law.av_add,Law.av_mul,Law.av_right]
  nlinarith

#print axioms log2p
#print axioms bh0
#print axioms bh1
#print axioms eta0
#print axioms eta1
#print axioms bh_nn
#print axioms bh_max
#print axioms bh_eta
#print axioms eta_mul
#print axioms eta_chain
#print axioms mark_nn
#print axioms mark_le
#print axioms site
#print axioms avg_site
end Frankl204
