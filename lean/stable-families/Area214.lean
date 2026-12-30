import Mass214

noncomputable section
open Finset
namespace Frankl214
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false

theorem count_wc (d : Draw) (x : C) : count (wbit d) (.inl x) =
    if (x - d.1).val < 10 then 1114624 else 0 := by
  simp only [count, Fintype.sum_sum_type, Fintype.sum_prod_type,wbit,liftC]
  by_cases h : (x - d.1).val < 10
  · simp [h,← mul_sum, s_count, R, V, Word, Fintype.card_prod]
  · simp [h]

theorem count_wc_avg (x : C) : ∑ d : Draw, count (wbit d) (.inl x) = 44584960 := by
  rw [Fintype.sum_prod_type]
  simp only [count_wc]
  have e : ∑ a : C, (if (x-a).val < 10 then 1114624 else 0 : ℕ) = 11146240 := by
    refine ((Equiv.subLeft x).sum_comp
      (fun j : C => if j.val < 10 then 1114624 else 0 : C → ℕ)).trans ?_
    decide
  rw [sum_comm]
  simp_rw [e]
  simp [K]

theorem sum_token (k : K) (r : R) (z : Cell) :
    ∑ o : Option (R × Word), (selectW k o r z).toNat =
    ∑ f : Word, (shape k f z).toNat := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have e (s : R) :
      ∑ f : Word, (selectW k (some (s,f)) r z).toNat =
        if s = r then ∑ f : Word, (shape k f z).toNat else 0 := by
    by_cases h : s = r <;> simp [selectW,h,Ne.symm]
  simp_rw [e]
  simp [selectW]

theorem count_wr (d : Draw) (r : R) (j : K) (v : V) :
    count (wbit d) (.inr (r,j,v)) = if j = d.2 then 540672 else 1081344 := by
  simp only [count, Fintype.sum_sum_type,Fintype.sum_prod_type,wbit,sum_token]
  by_cases h : j = d.2
  · simp [h,v_count,r_count,S]
  · simp [shape,h,S,R,V,Fintype.card_prod,Word]

theorem count_wr_avg (r : R) (j : K) (v : V) :
    ∑ d : Draw, count (wbit d) (.inr (r,j,v)) = 68124672 := by
  rw [Fintype.sum_prod_type]
  simp only [count_wr]
  have e : ∑ k : K, (if j = k then 540672 else 1081344 : ℕ) = 3784704 := by
    revert j
    decide
  simp [e,C]

#print axioms count_wc
#print axioms count_wc_avg
#print axioms sum_token
#print axioms count_wr
#print axioms count_wr_avg
end Frankl214
