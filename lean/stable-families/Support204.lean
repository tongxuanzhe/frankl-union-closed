import Cuts204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


variable {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]

def Supported (d : Law A) (f : A → C) (s : Finset C) :=
  ∀ a, 0 < d.w a → f a ∈ s

theorem pos_image (d : Law A) (f : A → C) (a : A) (ha : 0 < d.w a) :
    0 < (d.push f).w (f a) := by
  rw [Law.push_w,Law.av]
  have h (b : A) (_ : b ∈ univ) :
      0 ≤ d.w b * (if f b=f a then 1 else 0) := by split <;> simp [d.nn]
  apply lt_of_lt_of_le _ (single_le_sum h (mem_univ a))
  simpa using ha

theorem pushed_mass (d : Law A) (f : A → C) (s : Finset C) (h : Supported d f s)
    (y : C) (hy : y ∉ s) : (d.push f).w y=0 := by
  rw [Law.push_w]
  apply Eq.trans _ (d.const_av 0)
  apply d.av_congr'; intro a ha
  exact ite_eq_right (show f a ≠ y from fun he => hy (he ▸ h a ha))

theorem H_bd (d : Law A) (f : A → C) (s : Finset C) (hn : s.Nonempty)
    (h : Supported d f s) : H d f ≤ log (s.card : ℝ)/ log 2 := by
  let q := d.push f
  have hs : ∑ y ∈ s, q.w y=1 := by
    apply Eq.trans _ q.one; apply sum_subset (subset_univ s)
    exact fun y _ hy => pushed_mass d f s h y hy
  have ht : H d f=∑ y ∈ s, eta (q.w y) := by
    unfold H; symm
    apply sum_subset (subset_univ s)
    intro y _ hy; rw [pushed_mass d f s h y hy,eta0]
  let m : ℝ := s.card
  have mp : 0 < m := by unfold m; exact_mod_cast card_pos.mpr hn
  have hl (y : C) :
      -q.w y*log (q.w y) ≤ q.w y * log m + (1/m - q.w y) := by
    rcases (q.nn y).eq_or_lt with he|he
    · rw [←he]; simp [mp.le]
    have hk := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos mp he))
    rw [log_inv,log_mul mp.ne' he.ne'] at hk
    have g : (m * q.w y)⁻¹ * q.w y=1/m := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hk he.le]
  rw [ht]
  unfold eta; rw [← Frankl204.sum_div]
  apply div_le_div_of_nonneg_right _ log2p.le
  apply (sum_le_sum (s:=s) fun y _ => hl y).trans
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,hs,sum_const,nsmul_eq_mul]
  change 1 * log m + (m*(1/m)-1) ≤ log m
  rw [mul_div_cancel₀ _ mp.ne']; simp

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

def Closed (F : Finset (Row I)) := ∀ x ∈ F, ∀ y ∈ F, cup x y ∈ F
def InFamily (M : Batch B I) (F : Finset (Row I)) := ∀ b, Supported (M b) id F

theorem support_bound (w : Law B) (M : Batch B I) (d : Ensemble B I) (hd : Full M d)
    (F : Finset (Row I)) (hn : F.Nonempty) (hc : Closed F) (hm : InFamily M F) :
    J w d ≤ log (F.card : ℝ)/log 2 := by
  have ht (b : B) (t) (h : 0 < d.w t) : t b ∈ F := by
    have hp := pos_image d (fun x => x b) t h
    rw [hd b] at hp
    exact hm b _ hp
  apply w.av_le; intro a; apply w.av_le; intro b
  apply H_bd _ _ _ hn
  intro t h
  exact hc _ (ht a t h) _ (ht b t h)

theorem conditional_half (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (F : Finset (Row I)) (hn : F.Nonempty) (hc : Closed F) (hm : InFamily M F)
    (q : I → ℝ) (E R : ℝ) (he : 0 ≤ E)
    (hq : ∀ i, 2*(R-frozen w flag i) ≤ q i)
    (hcut : ∀ t, 0 ≤ t → t < 1 → ∑ i ∈ Upper q t, q i ≤ meanH w M (Upper q t)+E) :
    2*R*meanH w M univ ≤ log (F.card : ℝ)/log 2 + E := by
  obtain ⟨d,hd,h⟩ := threshold_bound w M flag hp q E R he hq hcut
  exact h.trans (add_le_add (support_bound w M d hd F hn hc hm) le_rfl)

#print axioms pos_image
#print axioms pushed_mass
#print axioms H_bd
#print axioms support_bound
#print axioms conditional_half
end Frankl204
