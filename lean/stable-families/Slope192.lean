import Speed192
noncomputable section
open Real Set Filter Topology
namespace Frankl192
set_option maxHeartbeats 1500000


def rate (x : ℝ) := binEntropy x / x
def powerSlope (n : ℕ) (x : ℝ) := n * logMean x / logMean (x^n)
def powerRate (n : ℕ) (x : ℝ) := rate (x^n)
def powerRatio (n : ℕ) (x : ℝ) := powerRate n x / rate x

variable {n : ℕ} {x : ℝ}

theorem pow_ok (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    x^n ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos hx.1 _, pow_lt_one₀ hx.1.le hx.2 hn.ne'⟩

theorem logMean_pos (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < logMean x := div_pos hx.1 (tail_pos hx)

theorem rate_pos (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < rate x := div_pos (binEntropy_pos hx.1 hx.2) hx.1

theorem entropy_form (x : ℝ) :
    binEntropy x = leftLog x*x + tailLog x*(1-x) := by
  simp only [binEntropy,leftLog,tailLog,log_inv]
  ring

theorem rate_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt rate (-(tailLog x)/x^2) x := by
  have d := (differentiableAt_binEntropy hx.1.ne' hx.2.ne).hasDerivAt
  rw [deriv_binEntropy] at d
  convert d.div (hasDerivAt_id' x) hx.1.ne' using 1
  · rfl
  rw [entropy_form]
  simp only [leftLog,tailLog]
  ring

theorem scaled_slope (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    powerSlope n x = n * x * tailLog (x^n) / (x^n * tailLog x) := by
  have h := tail_pos hx
  have u := tail_pos (pow_ok hn hx)
  have v := hx.1
  unfold powerSlope logMean
  field_simp

theorem diff_power (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => y^n) ((n:ℝ)*x^n/x) x := by
  cases n with
  | zero => omega
  | succ m =>
    convert (hasDerivAt_id' x).pow (m+1) using 1
    simp only [Nat.add_sub_cancel,mul_one,pow_succ]
    have u := hx.1
    field_simp

theorem power_deriv (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (powerRate n) (powerSlope n x * (-(tailLog x)/x^2)) x := by
  have v := hx.1
  have b := tail_pos hx
  convert (rate_deriv (pow_ok hn hx)).comp x (diff_power hn hx) using 1
  · rfl
  rw [scaled_slope hn hx]
  field_simp

theorem slope_deriv_scaled (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (powerSlope n)
     (powerSlope n x * (speed (x^n)-speed x)/(x*leftLog x)) x := by
  have v := hx.1
  have a := left_pos hx
  have b := tail_pos hx
  have c := tail_pos (pow_ok hn hx)
  have e : leftLog (x^n) = n*leftLog x := by rw [leftLog,leftLog,log_pow]; ring
  convert ((mean_deriv hx).const_mul (n:ℝ)).div
    ((mean_deriv (pow_ok hn hx)).comp x (diff_power hn hx))
    (logMean_pos (pow_ok hn hx)).ne' using 1
  · rfl
  change _ = ((n:ℝ) * (-negSlope x) * logMean (x^n) - n * logMean x *
    ((-negSlope (x^n))*(n*x^n/x))) / logMean (x^n)^2
  simp only [powerSlope,speed,prodLog,e,logMean]
  field_simp
  ring

theorem ratio_deriv (hn : 0 < n) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (powerRatio n)
      (((tailLog x)*(tailLog (x^n))*(leftLog (x^n))) *
       (symMean (x^n) - symMean x) / (x^n * x^2 * (rate x)^2)) x := by
  have v := hx.1
  have a := left_pos hx
  have b := tail_pos hx
  have c := tail_pos (pow_ok hn hx)
  have e : leftLog (x^n) = n*leftLog x := by rw [leftLog,leftLog,log_pow]; ring
  have f : ∀ t, tailLog (1-t) = leftLog t := fun t => by
    rw [tailLog,sub_sub_cancel,leftLog]
  have g : 0 < (n:ℝ) := by exact_mod_cast hn
  convert (power_deriv hn hx).div (rate_deriv hx) (rate_pos hx).ne' using 1
  · rfl
  rw [scaled_slope hn hx]
  apply (div_eq_div_iff (by have u := rate_pos hx; positivity)
      (by have u := rate_pos hx; positivity)).2
  rw [show x^n*x^2*rate x^2=(x^n*x^2)*rate x^2 by ring]
  simp only [symMean,logMean,f,powerRate,rate,entropy_form,e]
  field_simp
  ring

#print axioms rate_deriv
#print axioms scaled_slope
#print axioms diff_power
#print axioms power_deriv
#print axioms slope_deriv_scaled
#print axioms ratio_deriv
end Frankl192
