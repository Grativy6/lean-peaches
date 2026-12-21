import Required

/- Exact small planner for this ordered five-cell experiment. All
   discrete decisions below are evaluated on the four boundary flags.
   Each leaf names one representative for the final relabeling. -/
namespace Planner
open Five Required

inductive Cut where
  | ab
  | bc
  | cd
  | de
  deriving DecidableEq

inductive Plan where
  | out : Cell → Plan
  | ask : Cut → Plan → Plan → Plan

def side : Cut → Cell → Bool
  | .ab,c => decide (0 < Menus.index c)
  | .bc,c => decide (1 < Menus.index c)
  | .cd,c => decide (2 < Menus.index c)
  | .de,c => decide (3 < Menus.index c)

-- Fees in millionths of a pJ. The real-price theorem is in Execute.
def fee : Cut → Nat
  | .ab => 80
  | .bc => 625000
  | .cd => 4
  | .de => 50000

def label : Plan → Cell → Cell
  | .out i,_ => i
  | .ask p l r,i => if side p i then label r i else label l i

def path : Plan → Cell → List Bool
  | .out _,_ => []
  | .ask p l r,i => side p i :: (if side p i then path r i else path l i)

def bill : Plan → Cell → Nat
  | .out _,_ => 0
  | .ask p l r,i => fee p + (if side p i then bill r i else bill l i)

def height : Plan → Nat
  | .out _ => 0
  | .ask _ l r => max (height l) (height r) + 1

def calls : Plan → Nat
  | .out _ => 0
  | .ask _ l r => calls l + calls r + 1

open Plan
def build (b : Cuts) : Plan :=
  match b.ab,b.bc,b.cd,b.de with
  | false,false,false,false => out A
  | true,false,false,false => ask .ab (out A) (out B)
  | false,true,false,false => ask .bc (out A) (out C)
  | false,false,true,false => ask .cd (out A) (out D)
  | false,false,false,true => ask .de (out A) (out E)
  | true,true,false,false => ask .ab (out A) (ask .bc (out B) (out C))
  | true,false,true,false => ask .ab (out A) (ask .cd (out B) (out D))
  | true,false,false,true => ask .ab (out A) (ask .de (out B) (out E))
  | false,true,true,false => ask .bc (out A) (ask .cd (out C) (out D))
  | false,false,true,true => ask .cd (out A) (ask .de (out D) (out E))
  | true,true,true,false => ask .bc (ask .ab (out A) (out B)) (ask .cd (out C) (out D))
  | true,false,true,true => ask .cd (ask .ab (out A) (out B)) (ask .de (out D) (out E))
  | false,true,_,true => ask .cd (ask .bc (out A) (out C)) (ask .de (out D) (out E))
  | true,true,_,true => ask .cd (ask .ab (out A) (ask .bc (out B) (out C)))
                             (ask .de (out D) (out E))

def equivalent (b : Cuts) (i j : Cell) : Bool :=
  (!b.ab || side .ab i == side .ab j) &&
  (!b.bc || side .bc i == side .bc j) &&
  (!b.cd || side .cd i == side .cd j) &&
  (!b.de || side .de i == side .de j)

def rounds (b : Cuts) : Nat :=
  let k := count (close b)
  if k = 0 then 0 else if k ≤ 1 then 1 else if k ≤ 3 then 2 else 3

def verify (b : Cuts) :=
  let p := build b
  let yes := fun i => equivalent b (label p i) i && decide (bill p i ≤ 625084)
  yes A && yes B && yes C && yes D && yes E &&
    decide (shape (path p) = close b) &&
    decide (calls p = count (close b)) &&
    decide (height p = rounds b)

theorem exhaustive (b : Cuts) : verify b = true := by
  rcases b with ⟨i,j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide +kernel

theorem each (b : Cuts) (i : Cell) :
    equivalent b (label (build b) i) i = true ∧ bill (build b) i ≤ 625084 := by
  have v := exhaustive b
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨⟨⟨⟨a,c⟩,d⟩,e⟩,f⟩,_⟩,_⟩,_⟩ := v
  cases i <;> assumption

theorem exact_shape (b : Cuts) :
    shape (path (build b)) = close b ∧ calls (build b) = count (close b) ∧
    height (build b) = rounds b := by
  have v := exhaustive b
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq] at v
  exact ⟨v.1.1.2,v.1.2,v.2⟩

theorem valid_label {α : Type} [DecidableEq α] (f : Cell → α) {i j : Cell}
    (h : equivalent (shape f) i j = true) : f i = f j := by
  cases i <;> cases j <;> simp [equivalent,shape,side,Menus.index,A,B,C,D,E] at h ⊢
  all_goals grind

end Planner
