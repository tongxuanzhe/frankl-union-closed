import Scale213
noncomputable section
open Finset
namespace Frankl213
set_option maxHeartbeats 1200000

variable {I : Type*} [DecidableEq I]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
open Real
variable {J K L : Type*} [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {v : Finset I} {w : I → ℝ} {x y : I → J} {z : I → K} {d : I → L}

theorem clip_given {R N : Finset I} {x : I → ℝ} {j : I}
    {p q b l : ℝ} (hp : 0 < p) (e : p+q=1) (ord : p ≤ q)
    (hj : j ∈ R) (hr : ∀ i ∈ R, 0 ≤ x i)
    (hu : ∀ i ∈ N, 0 ≤ x i) (hu' : ∀ i ∈ N, x i ≤ p*l)
    (caps : ∀ i ∈ R, p*x i ≤ b) (cap : p*x j ≤ q*b+p*(∑ i ∈ N, x i))
    (hl : 0 < l) (norm : (∑ _i ∈ R, p*l)+(∑ i ∈ N, x i) = p)
    (mass : b + (∑ i ∈ R, x i) + (∑ i ∈ N, x i) = 1) :
    p * (-(hlog b + (∑ i ∈ R, hlog (x i)) + (∑ i ∈ N, hlog (x i)))) +
       entropy2 p q * (1-b) ≤
    -(hlog q + (∑ _i ∈ R, hlog (p*l)) + (∑ i ∈ N, hlog (x i))) := by
  let a := b/l
  let r := fun i => x i/l
  let u := fun i => x i/(p*l)
  let t := ∑ i ∈ N, u i
  have hpl := mul_pos hp hl
  have ra : l*a = b := mul_div_cancel₀ b hl.ne'
  have rr (i) : l*r i = x i := mul_div_cancel₀ _ hl.ne'
  have ru (i) : p*l*u i = x i := mul_div_cancel₀ _ hpl.ne'
  have rs : l*(∑ i ∈ R, r i) = (∑ i ∈ R, x i) := by rw [mul_sum]; simp only [rr]
  have rt : p*l*t = (∑ i ∈ N, x i) := by unfold t; rw [mul_sum]; simp only [ru]
  have no : l*(R.card+t) = 1 := by
    apply mul_left_cancel₀ hp.ne'
    rw [sum_const,nsmul_eq_mul] at norm
    linarith only [rt,norm]
  have ma : a + (∑ i ∈ R, r i) + p*t = R.card + t := by
    apply mul_left_cancel₀ hl.ne'
    linarith only [ra,rs,rt,no,mass]
  have ca (i) (hi : i ∈ R) : p*r i ≤ a := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [caps i hi,ra,congrArg (fun y => p*y) (rr i)]
  have cj : p*r j ≤ q*a+p*p*t := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [cap,congrArg (fun y => p*y) rt,congrArg (fun y => q*y) ra,
      congrArg (fun y => p*y) (rr j)]
  have D := scaled_bound (r := r) (u := u) hp e ord hj
    (fun i hi => div_nonneg (hr i hi) hl.le) (fun i hi => div_nonneg (hu i hi) hpl.le)
    (fun i hi => (div_le_iff₀ hpl).mpr (by rw [one_mul]; exact hu' i hi))
    (show t = ∑ i ∈ N, u i from rfl) ca cj hl.le no ma
  simpa only [ra,rr,ru] using D

#print axioms clip_given
end Frankl213
