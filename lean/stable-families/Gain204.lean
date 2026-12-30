import Bind204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

omit [Fintype A] in
theorem sum_div (s : Finset A) (f : A → ℝ) (r : ℝ) :
    (∑ i ∈ s, f i) / r=∑ i ∈ s, f i / r := by simp only [div_eq_mul_inv,sum_mul]

theorem perspective (w p : A → ℝ) (y : ℝ) (hn : ∀ a, 0 ≤ w a)
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hy : ∑ a, w a * p a=(∑ a, w a)*y) :
    (∑ a, w a * bh (p a)) ≤ (∑ a, w a) * bh y := by
  have h := sum_nonneg (s:=univ) fun a _ => hn a
  rcases h.eq_or_lt with e|e
  · rw [← e,zero_mul]
    apply le_trans _ e.ge
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (hn a) (bh_max _)
  have h1 : ∑ a, w a / (∑ b, w b) = 1 := by rw [←sum_div,div_self e.ne']
  have h2 := strictConcave_binEntropy.concaveOn.le_map_sum
    (fun a (_ : a ∈ univ) => div_nonneg (hn a) e.le) h1 (p:=p) (fun a _ => hp a)
  simp only [smul_eq_mul,div_mul_eq_mul_div,←sum_div,hy,mul_div_cancel_left₀ _ e.ne'] at h2
  simp only [bh,←mul_div_assoc,←sum_div]
  apply div_le_div_of_nonneg_right _ log2p.le
  exact (div_le_iff₀ e).mp h2 |>.trans_eq (mul_comm _ _)

variable (d : Law A) (k : A → Law B) (f : A → C) (u : B → C) (v : B → Bool)

theorem gain_one (h : Keeps k f u) (c : C) :
    d.av (fun a => if f a=c then bh (bitMean v (k a)) else 0) ≤
    ((d.bind k).push u).w c * bh (prob (d.bind k) u v c) := by
  let w := fun a => if f a=c then d.w a else 0
  have hw : ∀ a, 0 ≤ w a := fun a => by unfold w; split; exact d.nn a; exact le_rfl
  have ew (g : A → ℝ) : d.av (fun a => if f a=c then g a else 0)=∑ a, w a * g a := by
    simp only [Law.av,w,mul_ite,mul_zero,ite_mul,zero_mul]
  have et : ((d.bind k).push u).w c=∑ a, w a := by
    rw [keeps_pushed d k f u h,Law.push_w]
    simp only [Law.av,w,mul_ite,mul_one,mul_zero]
  have hy := (keeps_rho d k f u v h c).symm
  rw [ew,←rho_true,et] at hy
  rw [ew,et]
  exact perspective w _ _ hw (fun a => bit_bd v (k a)) hy

theorem gain (h : Keeps k f u) :
    H d f + d.av (fun a => bh (bitMean v (k a))) ≤
    H (d.bind k) (fun b => (u b,v b)) := by
  rw [H_chain,←(d.bind k).push_av u (fun c => bh (prob (d.bind k) u v c))]
  have e : H (d.bind k) u=H d f := by rw [H,H,keeps_pushed d k f u h]
  rw [e]; apply add_le_add_right
  have he := sum_le_sum (s:=univ) (fun c _ => gain_one d k f u v h c)
  apply le_trans _ he
  rw [←Law.av_sum]; simp

#print axioms sum_div
#print axioms perspective
#print axioms gain_one
#print axioms gain
end Frankl204
