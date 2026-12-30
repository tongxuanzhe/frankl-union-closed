import Fibres204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [DecidableEq C] [DecidableEq D]

theorem legal {d e : Law A} (h : ∀ a, d.w a=e.w a) : d=e := by
  have h' := funext h
  cases d; cases e; cases h'; rfl

theorem same_av {d : Law A} {e : Law B} {f : A → C} {g : B → C}
    (h : d.push f=e.push g) (q : C → ℝ) :
    d.av (fun a => q (f a))=e.av (fun b => q (g b)) := by
  rw [←d.push_av f q,h,Law.push_av]

theorem same_pair {d : Law A} {e : Law B} {f : A → C} {g : B → C}
    {v : A → Bool} {u : B → Bool} (h : d.push f=e.push g)
    (h' : ∀ c, rho d f v c true=rho e g u c true) :
    d.push (fun a => (f a,v a))=e.push (fun b => (g b,u b)) := by
  apply legal
  rintro ⟨c,t⟩
  change rho d f v c t=rho e g u c t
  cases t
  · have hh := rho_sum d f v c; rw [h,h'] at hh
    linarith [rho_sum e g u c]
  exact h' c

theorem same_push {d : Law A} {e : Law B} {f : A → C} {g : B → C}
    (h : d.push f=e.push g) (u : C → D) :
    d.push (fun a => u (f a))=e.push (fun b => u (g b)) := by
  apply legal; intro t; rw [Law.push_w, Law.push_w]
  exact same_av h (fun x => if u x = t then 1 else 0)

variable (d : Law A) (k : A → Law B) (f : A → C) (u : B → C) (v : B → Bool)

def Keeps (k : A → Law B) (f : A → C) (u : B → C) :=
  ∀ a b, 0 < (k a).w b → u b=f a

theorem keeps_pushed (h : Keeps k f u) : (d.bind k).push u=d.push f := by
  apply legal; intro t; rw [Law.push_w, Law.push_w, Law.bind_av]
  apply d.av_congr; intro a
  apply Eq.trans _ ((k a).const_av _)
  exact (k a).av_congr' fun b hb => by rw [h a b hb]

def bitMean (v : B → Bool) (e : Law B) := e.av fun b => mark (v b)

theorem bit_bd (v : B → Bool) (e : Law B) : 0 ≤ bitMean v e ∧ bitMean v e ≤ 1 :=
  ⟨e.av_nn fun b => mark_nn (v b), e.av_le fun b => mark_le (v b)⟩

theorem keeps_rho (h : Keeps k f u) (c : C) :
    rho (d.bind k) u v c true=d.av (fun a => if f a=c then bitMean v (k a) else 0) := by
  rw [rho, Law.push_w, Law.bind_av]
  apply d.av_congr; intro a
  by_cases e : f a=c
  · rw [ite_eq_left e]
    apply (k a).av_congr'; intro b hb
    simp [mark,h _ _ hb,e]
  rw [ite_eq_right e]
  apply Eq.trans _ ((k a).const_av 0)
  apply (k a).av_congr'; intro b hb
  simp [h _ _ hb,e]

omit [DecidableEq D] in
theorem keeps_match (h : Keeps k f u)
    (e : Law D) (g : D → C) (w : D → Bool) (same : d.push f=e.push g)
    (hv : ∀ a, bitMean v (k a)=prob e g w (f a)) :
    (d.bind k).push (fun b => (u b,v b))=e.push (fun t => (g t,w t)) := by
  apply same_pair ((keeps_pushed d k f u h).trans same)
  intro c; rw [keeps_rho d k f u v h c]
  have hm := push_integral d f (prob e g w) c
  rw [same,rho_true] at hm
  apply Eq.trans _ hm
  apply d.av_congr; intro a
  by_cases hp : f a=c
  · simp [hv,hp]
  simp [hp]

#print axioms legal
#print axioms same_av
#print axioms same_pair
#print axioms same_push
#print axioms keeps_pushed
#print axioms bit_bd
#print axioms keeps_rho
#print axioms keeps_match
end Frankl204
