import Bits204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


variable {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

def H (d : Law A) (f : A → B) := ∑ b, eta ((d.push f).w b)

def rho (d : Law A) (f : A → B) (v : A → Bool) (b : B) (t : Bool) :=
  (d.push (fun a => (f a, v a))).w (b,t)

def prob (d : Law A) (f : A → B) (v : A → Bool) (b : B) :=
  if (d.push f).w b=0 then 1 else rho d f v b true / (d.push f).w b

variable (d : Law A) (f : A → B) (v : A → Bool)

theorem rho_nn (b : B) (t : Bool) : 0 ≤ rho d f v b t :=
  Law.nn _ _

theorem rho_sum (b : B) :
    rho d f v b true + rho d f v b false = (d.push f).w b := by
  unfold rho; simp only [Law.push_w,← Law.av_add]
  apply Law.av_congr
  intro a; cases v a <;> simp

theorem prob_range (b : B) : 0 ≤ prob d f v b ∧ prob d f v b ≤ 1 := by
  unfold prob
  split
  · simp
  rename_i hb
  have h := (d.push f).nn b
  exact ⟨div_nonneg (rho_nn ..) h,(div_le_one (h.lt_of_ne (Ne.symm hb))).2
    (by linarith [rho_nn d f v b false,rho_sum d f v b])⟩

theorem rho_true (b : B) :
    (d.push f).w b * prob d f v b = rho d f v b true := by
  unfold prob
  split
  · rename_i hb
    linarith [rho_sum d f v b, rho_nn d f v b false, rho_nn d f v b true]
  exact mul_div_cancel₀ _ (by assumption)

theorem rho_false (b : B) :
    (d.push f).w b * (1-prob d f v b) = rho d f v b false := by
  rw [mul_sub,mul_one,rho_true,←rho_sum]; ring

theorem prob_fixed (hv : ∀ a, 0 < d.w a → v a=true) (b : B) :
    prob d f v b=1 := by
  have h : rho d f v b true = (d.push f).w b := by
    unfold rho; rw [Law.push_w,Law.push_w]
    exact d.av_congr' fun a ha => by simp [hv a ha]
  unfold prob; split
  · rfl
  rw [h,div_self (by assumption)]

theorem H_chain :
    H d (fun a => (f a,v a)) = H d f + d.av (fun a => bh (prob d f v (f a))) := by
  have h := (d.push_av f (fun b => bh (prob d f v b))).symm
  rw [h,H,H,Fintype.sum_prod_type,Law.av,← sum_add_distrib]
  apply sum_congr rfl; intro b _
  rw [Fintype.sum_bool]
  change eta (rho d f v b true) + eta (rho d f v b false) = _
  rw [←rho_true,←rho_false]
  exact eta_chain ((d.push f).nn _) (prob_range d f v b).1 (prob_range d f v b).2

theorem push_integral (w : B → ℝ) (b : B) :
    d.av (fun a => if f a=b then w b else 0)=(d.push f).w b * w b := by
  rw [Law.push_w,←Law.av_right]
  apply d.av_congr; intro a; split <;> simp

theorem H_self :
    H d f = d.av (fun a => -log ((d.push f).w (f a)) / log 2) := by
  rw [←d.push_av f (fun b => -log ((d.push f).w b) / log 2), H,Law.av]
  exact sum_congr rfl fun b _ => by unfold eta; ring

theorem H_congr (g : A → C) (h : ∀ a a', f a = f a' ↔ g a=g a') :
    H d f = H d g := by
  rw [H_self,H_self]; apply d.av_congr; intro a
  simp only [Law.push_w,h]

theorem H_const (b : B) : H d (fun _ => b)=0 := by
  rw [H_self]
  simp [Law.push_w,Law.const_av]

#print axioms rho_nn
#print axioms rho_sum
#print axioms prob_range
#print axioms rho_true
#print axioms rho_false
#print axioms prob_fixed
#print axioms H_chain
#print axioms push_integral
#print axioms H_self
#print axioms H_congr
#print axioms H_const
end Frankl204
