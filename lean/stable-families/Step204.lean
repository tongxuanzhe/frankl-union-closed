import Words204
import Gain204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
abbrev Batch (B I : Type*) [Fintype I] [DecidableEq I] := B → Law (Row I)
abbrev Ensemble (B I : Type*) [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] := Law (Table B I)
def Matches (M : Batch B I) (S : Finset I) (d : Ensemble B I) :=
  ∀ b : B, d.push (readS b S)= (M b).push (cut S)

def psi (M : Batch B I) (S : Finset I) (i : I) (t : Table B I) (b : B) :=
  prob (M b) (cut S) (fun x => x i) (readS b S t)

def outE (d : Ensemble B I) (S : Finset I) (a b : B) :=
  H d (outS a b S)

def prodAv (w : Law B) (f : B → B → ℝ) := w.av fun a => w.av (f a)
def meanH (w : Law B) (M : Batch B I) (S : Finset I) := w.av (fun a => H (M a) (cut S))

theorem shift_av (w : Law B) (d : Ensemble B I) (f : Table B I → B → B → ℝ) :
    prodAv w (fun a b => d.av fun t => f t a b) = d.av (fun t => prodAv w (f t)) := by
  unfold prodAv
  rw [d.av_flip w (fun t a => w.av (f t a))]
  exact w.av_congr fun a => w.av_flip d (fun b t => f t a b)

theorem keep_image (d : Law (B → Bool)) (t : Table B I) (i : I)
    (u : Table B I → Row I) (q : Row I) (h : ∀ z, u (setBits t i z)=q)
    (y : Table B I) (hy : 0 < (d.push (setBits t i)).w y) : u y=q := by
  by_contra hn
  have hne (z) : setBits t i z ≠ y := by
    intro e; apply hn; rw [←e,h]
  rw [Law.push_w] at hy
  simp [hne,Law.const_av] at hy

theorem one_step (M : Batch B I) (S : Finset I) (i : I) (hi : i ∉ S)
    (d : Ensemble B I) (hd : Matches M S d) :
    ∃ e : Ensemble B I, Matches M (insert i S) e ∧ ∀ a b,
      outE d S a b + d.av (fun t => bh (min (psi M S i t a) (psi M S i t b))) ≤
      outE e (insert i S) a b := by
  have hr t b : 0 ≤ psi M S i t b ∧ psi M S i t b ≤ 1 := prob_range ..
  choose k hk using (fun t : Table B I => simultaneous (psi M S i t)
    (fun b => (hr t b).1) (fun b => (hr t b).2))
  let l : Table B I → Ensemble B I := fun t => (k t).push (setBits t i)
  refine ⟨d.bind l,?_,?_⟩
  · intro b
    have h : Keeps l (readS b S) (readS b S) := by
      intro t y hy
      apply keep_image (k t) t i _ _ _ y hy
      exact fun z => cut_keep S i hi (t b) (z b)
    apply extend_same
    apply keeps_match d l _ _ _ h _ _ _ (hd b)
    intro t
    have h1 := hk t b b
    simpa [bitMean,l,Law.push_av,readB,setBits,psi] using h1
  intro a b
  have h : Keeps l (outS a b S) (outS a b S) :=
    fun t => keep_image (k t) t i _ _ (out_keep a b S i hi t)
  have h1 (t) : bitMean (outB a b i) (l t) = min (psi M S i t a) (psi M S i t b) := by
    simp only [bitMean,l,Law.push_av,outB,cup,setBits,update_self]
    exact hk t a b
  have hh := gain d l _ _ (outB a b i) h
  simp only [h1] at hh
  exact hh.trans_eq (H_cut (d.bind l) (fun t => cup (t a) (t b)) S i).symm

theorem psi_value (w : Law B) (M : Batch B I) (S : Finset I) (i : I)
    (d : Ensemble B I) (hd : Matches M S d) :
    d.av (fun t => w.av fun b => bh (psi M S i t b)) =
    meanH w M (insert i S) - meanH w M S := by
  rw [d.av_flip w (fun t b => bh (psi M S i t b))]
  unfold meanH; rw [← Law.av_sub]
  apply w.av_congr; intro b; rw [cut_entropy,add_sub_cancel_left]
  exact same_av (hd b) (fun y => bh (prob (M b) (cut S) (fun x => x i) y))

#print axioms shift_av
#print axioms keep_image
#print axioms one_step
#print axioms psi_value
end Frankl204
