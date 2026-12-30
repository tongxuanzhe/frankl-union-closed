import Support204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


variable {A C T : Type*} [Fintype A] [Fintype T] [Fintype C] [DecidableEq C]

theorem eta_concave (d : Law T) (p : T → ℝ) (h : ∀ i, 0 ≤ p i) :
    d.av (fun i => eta (p i)) ≤ eta (d.av p) := by
  have hc := concaveOn_negMulLog.le_map_sum (fun t (_ : t ∈ univ) => d.nn t)
    d.one (p:=p) (fun t _ => h t)
  simp only [smul_eq_mul,negMulLog] at hc
  simp only [Law.av,eta,←mul_div_assoc,←Frankl204.sum_div]
  apply div_le_div_of_nonneg_right _ log2p.le
  simpa [neg_mul] using hc

variable (d : Law T) (k : T → Law A) (g : A → C)

theorem marg_mix (c : C) :
    ((d.bind k).push g).w c = d.av (fun t => ((k t).push g).w c) := by
  simp only [Law.push_w,Law.bind_av]

theorem H_mix :
    d.av (fun t => H (k t) g) ≤ H (d.bind k) g := by
  unfold H
  rw [Law.av_sum]; apply sum_le_sum; intro c _
  rw [marg_mix]
  exact eta_concave _ _ (fun t => Law.nn _ _)

def Reveals (k : T → Law A) (g : A → C) (u : C → T) :=
  ∀ t x, 0 < (k t).w x → u (g x)=t

theorem mix_mass (u : C → T) (h : Reveals k g u) (t : T) (x : A)
    (hx : 0 < (k t).w x) :
    ((d.bind k).push g).w (g x) = d.w t * ((k t).push g).w (g x) := by
  rw [marg_mix,Law.av,sum_eq_single t]
  · intro j _ hj
    have e : ((k j).push g).w (g x)=0 := by
      rw [Law.push_w]; apply Eq.trans _ ((k j).const_av 0)
      apply Law.av_congr'; intro y hy
      apply ite_eq_right
      intro he; apply hj; rw [←h j y hy,he,h t x hx]
    rw [e,mul_zero]
  simp

theorem H_disjoint [DecidableEq T] (u : C → T) (h : Reveals k g u) :
    H (d.bind k) g = H d id + d.av (fun t => H (k t) g) := by
  rw [H_self,H_self,Law.bind_av, Law.push_id, ← Law.av_add]
  apply d.av_congr'; intro t ht
  rw [H_self,id_eq,←(k t).const_av (-log (d.w t) / log 2), ←Law.av_add]
  apply (k t).av_congr'; intro x hx
  rw [mix_mass d k g u h t x hx, log_mul ht.ne' (pos_image _ _ _ hx).ne']
  ring

theorem H_bit (e : Law Bool) : H e id=bh (e.w true) := by
  have g : e.w false=1-e.w true := by
    have h := e.one; rw [Fintype.sum_bool] at h; linarith
  rw [H,Law.push_id,Fintype.sum_bool,g,bh_eta]

#print axioms eta_concave
#print axioms marg_mix
#print axioms H_mix
#print axioms mix_mass
#print axioms H_disjoint
#print axioms H_bit
end Frankl204
