import Bind204
import Levels204
noncomputable section
open Real Finset Function
namespace Frankl204
set_option maxHeartbeats 1800000


abbrev Row (I : Type*) := I → Bool
abbrev Table (B I : Type*) := B → Row I

variable {I B A : Type*} [DecidableEq I]
def cut (S : Finset I) (x : Row I) : Row I := fun i => if i ∈ S then x i else false
def cup (x y : Row I) : Row I := fun i => x i && y i
def readB (b : B) (i : I) (t : Table B I) := t b i
def readS (b : B) (S : Finset I) (t : Table B I) := cut S (t b)
def outB (a b : B) (i : I) (t : Table B I) := cup (t a) (t b) i
def outS (a b : B) (S : Finset I) (t : Table B I) := cut S (cup (t a) (t b))
def setBits (t : Table B I) (i : I) (z : B → Bool) : Table B I :=
  fun b => update (t b) i (z b)

theorem cut_add (S : Finset I) (i : I) (x : Row I) :
    cut (insert i S) x=update (cut S x) i (x i) := by
  funext j; by_cases h : j=i
  · simp [h,cut]
  simp [cut, h]

theorem cut_keep (S : Finset I) (i : I) (hi : i ∉ S) (x : Row I) (v : Bool) :
    cut S (update x i v)=cut S x := by
  funext j; by_cases h : j=i
  · simp [h,cut,hi]
  simp [cut,update_of_ne h]

theorem out_keep (a b : B) (S : Finset I) (i : I) (hi : i ∉ S) (t : Table B I) (z : B → Bool) :
    outS a b S (setBits t i z)=outS a b S t := by
  funext j; by_cases h : j=i
  · simp [outS,cut,h,hi]
  simp [outS,cut,cup,setBits,update_of_ne h]

theorem cut_iff (S : Finset I) (i : I) (x y : Row I) :
    cut (insert i S) x=cut (insert i S) y ↔ (cut S x,x i)=(cut S y,y i) := by
  rw [Prod.mk.injEq]; constructor
  · intro e; constructor
    · funext j; by_cases h : j ∈ S
      · simpa [cut,h] using congrFun e j
      simp [cut,h]
    simpa [cut] using congrFun e i
  rintro ⟨h,g⟩; rw [cut_add,cut_add,h,g]

variable [Fintype A] [Fintype I] [Fintype B] [DecidableEq B]

theorem H_cut (d : Law A) (f : A → Row I) (S : Finset I) (i : I) :
    H d (fun a => cut (insert i S) (f a))=H d (fun a => (cut S (f a),f a i)) :=
  H_congr d _ _ fun _ _ => cut_iff .. 

theorem cut_entropy (d : Law (Row I)) (S : Finset I) (i : I) :
    H d (cut (insert i S))=H d (cut S)+
      d.av (fun a => bh (prob d (cut S) (fun x => x i) (cut S a))) :=
  (H_cut d id S i).trans (H_chain d (cut S) (fun x => x i))

theorem extend_same (d : Law (Table B I)) (e : Law (Row I)) (b : B) (S : Finset I) (i : I)
    (h : d.push (fun t => (readS b S t,readB b i t))=e.push (fun x => (cut S x,x i))) :
    d.push (readS b (insert i S))=e.push (cut (insert i S)) := by
  have j := same_push h (fun (p : Row I × Bool) => update p.1 i p.2)
  change d.push (fun t => cut (insert i S) (t b))=e.push (cut (insert i S))
  simpa only [readS,readB,funext (cut_add S i)] using j

#print axioms cut_add
#print axioms cut_keep
#print axioms out_keep
#print axioms cut_iff
#print axioms H_cut
#print axioms cut_entropy
#print axioms extend_same
end Frankl204
