import Step204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

def Pin (M : Batch B I) (flag : B → I → Bool) :=
  ∀ b i, flag b i=true → ∀ x, 0 < (M b).w x → x i=true

def frozen (w : Law B) (flag : B → I → Bool) (i : I) :=
  w.av (fun b => mark (flag b i))

def term (c y : ℝ) := y^2+2*c*y

def objective (w : Law B) (d : Ensemble B I) (S : Finset I) :=
  prodAv w (outE d S)

theorem avg_gain (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (S : Finset I) (i : I) (d : Ensemble B I) (hd : Matches M S d) :
    term (frozen w flag i) (meanH w M (insert i S) - meanH w M S) ≤
    prodAv w (fun a b => d.av (fun t => bh (min (psi M S i t a) (psi M S i t b)))) := by
  let m := fun t => w.av fun a => bh (psi M S i t a)
  let F := fun t a b => bh (min (psi M S i t a) (psi M S i t b))
  have h (t : Table B I) :
      term (frozen w flag i) (m t) ≤ prodAv w (F t) := by
    apply avg_site w (psi M S i t) (fun b => flag b i)
    · exact fun b => (prob_range ..).1
    · exact fun b => (prob_range ..).2
    intro b hb; exact prob_fixed _ _ _ (hp b i hb) _
  rw [shift_av w d F,←psi_value w M S i d hd]
  apply le_trans _ (d.av_mono h)
  change term _ (d.av m) ≤ _
  unfold term; rw [Law.av_add,Law.av_mul]
  exact add_le_add (d.av_sq m) le_rfl

theorem advance (w : Law B) (M : Batch B I) (flag : B → I → Bool) (hp : Pin M flag)
    (S : Finset I) (i : I) (hi : i ∉ S) (d : Ensemble B I) (hd : Matches M S d) :
    ∃ e : Ensemble B I, Matches M (insert i S) e ∧
      objective w d S + term (frozen w flag i)
      (meanH w M (insert i S) - meanH w M S) ≤ objective w e (insert i S) := by
  obtain ⟨e,he,hu⟩ := one_step M S i hi d hd
  refine ⟨e,he,?_⟩
  have h := w.av_mono (fun a => w.av_mono (hu a))
  simp only [Law.av_add] at h
  exact le_trans (add_le_add le_rfl (avg_gain w M flag hp S i d hd)) h

theorem empty_table (w : Law B) (M : Batch B I) :
    ∃ d : Ensemble B I, Matches M ∅ d ∧ objective w d ∅=0 := by
  let d : Ensemble B I := Law.point (fun _ _ => false)
  have h (x : Row I) : cut ∅ x = fun _ => false := by funext i; simp [cut]
  refine ⟨d,?_,?_⟩
  · intro b
    apply legal; intro y; rw [Law.push_w,Law.push_w]
    simp only [readS,h,Law.const_av]
  have g (a b : B) : outE d ∅ a b=0 := by
    unfold outE
    have he : outS a b (∅ : Finset I) = fun _ _ => false := funext fun t => h (cup (t a) (t b))
    rw [he,H_const]
  change (w.av fun a => w.av (fun b => outE d ∅ a b)) = 0
  simp [g,Law.const_av]

#print axioms avg_gain
#print axioms advance
#print axioms empty_table
end Frankl204
