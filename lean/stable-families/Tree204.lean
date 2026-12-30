import Branch204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [DecidableEq I]

inductive Queries (flag : I → Bool) : Finset I → Law (Row I) → ℝ → Prop where
  | done (m : Law (Row I)) : Queries flag ∅ m 0
  | node (s : Finset I) (i : I) (hi : i ∉ s) (d : Law Bool)
      (k : Bool → Law (Row I)) (h : Answers i k) (D : Bool → ℝ)
      (tail : ∀ z, Queries flag s (k z) (D z)) :
      Queries flag (insert i s) (d.bind k) ((shortfall (d.w true) (flag i))^2+d.av D)

theorem account_of_tree {flag : I → Bool} {s : Finset I} {m : Law (Row I)} {D : ℝ}
    (h : Queries flag s m D) : ∃ a e, Account s m flag a e D := by
  induction h with
  | done m =>
    refine ⟨fun _ => 0,fun _ => 0,?_⟩
    have hf : cut (∅ : Finset I) = fun _ _ => false := by funext x i; simp [cut]
    constructor
    · simp
    · simp
    · simp [hf,H_const]
    · intro t ht; rw [subset_empty.mp ht]; simp [hf,H_const]
    · simp
  | node s i hi d k h D _ ih =>
    choose a e hv using ih
    exact ⟨_,_,branch s flag i hi d k h a e D hv⟩

theorem shortfall_zero (x : ℝ) (t : Bool) (h : 2*(x-mark t) ≤ bh x) :
    shortfall x t=0 := max_eq_left (sub_nonpos.mpr h)

theorem bh_half : bh (1/2)=1 := by
  rw [bh_eta]
  have he : 1-(1:ℝ)/2=1/2 := by norm_num
  rw [he,eta,log_div one_ne_zero (by norm_num),log_one]
  have g := log2p.ne'
  field_simp; ring

theorem bh_chord {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) : 2*x ≤ bh x := by
  have g : binEntropy (1/2) = log 2 := by
    simp
  have h := strictConcave_binEntropy.concaveOn.2
    (show (1:ℝ)/2 ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 2*x by positivity) (show 0 ≤ 1-2*x by linarith) (by ring)
  simp only [smul_eq_mul,g,binEntropy_zero,mul_zero,add_zero] at h
  rw [show 2*x*(1/2)=x by ring] at h
  exact (le_div_iff₀ log2p).mpr h

theorem free_bit {x : ℝ} {t : Bool} (hx : 0 ≤ x) (hy : x ≤ 1)
    (ht : t=true ∨ x ≤ 1/2) : shortfall x t=0 := by
  apply shortfall_zero
  rcases ht with hh|hh
  · subst t
    have a := bh_nn hx hy
    simp [mark]; linarith
  linarith [bh_chord hx hh,mark_nn t]

#print axioms account_of_tree
#print axioms shortfall_zero
#print axioms bh_half
#print axioms bh_chord
#print axioms free_bit
end Frankl204
