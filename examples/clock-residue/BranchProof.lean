import Pressure

namespace BranchProof
open Pressure Readings

inductive Rule where
  | later
  | earlier
  | more
  | fewer
  deriving DecidableEq

/-- When moving along just the tested axis, a Yes must stay Yes.
    Restrict comparisons to reachable points of the triangle. -/
def implies (r : Rule) (x y : Point) : Bool :=
  Selection.valid x && Selection.valid y &&
  match r with
  | .later   => decide (x.2=y.2 ∧ x.1≤y.1)
  | .earlier => decide (x.2=y.2 ∧ y.1≤x.1)
  | .more    => decide (x.1=y.1 ∧ x.2≤y.2)
  | .fewer   => decide (x.1=y.1 ∧ y.2≤x.2)

def respects (r : Rule) (p : Event) :=
  ∀ x y, implies r x y=true → p x=true → p y=true

inductive Tree where
  | ask (i : Point) (yes no : Tree)
  | over (xs : List Point)
  | under (xs : List Point)

def check (r : Rule) : Tree → List Point → List Point → Bool
  | .ask a left right,y,n => check r left (a::y) n && check r right y (a::n)
  | .over xs,y,_ => ok xs && exceeds true xs &&
      xs.all fun i => y.any fun j => implies r j i
  | .under xs,_,n => ok xs && exceeds false xs &&
      xs.all fun i => n.any fun j => implies r i j

theorem checked {r : Rule} {p : Event} (h : respects r p) (a : Label)
    (t : Tree) (y n : List Point) (pass : check r t y n=true)
    (yes : ∀ i ∈ y, p i=true) (no : ∀ i ∈ n, p i=false) :
    ¬ CompareTail.hit (event a p true) (17^16) := by
  induction t generalizing y n with
  | ask i _ _ l b =>
    simp only [check,Bool.and_eq_true] at pass
    cases v : p i with
    | true =>
      refine l _ _ pass.1 ?_ no
      intro j m
      rcases List.mem_cons.mp m with rfl|u
      · exact v
      exact yes _ u
    | false =>
      refine b _ _ pass.2 yes ?_
      intro j m
      rcases List.mem_cons.mp m with rfl|u
      · exact v
      exact no _ u
  | over xs =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at pass
    refine outside a pass.1.1 ?_ pass.1.2
    intro i l
    obtain ⟨j,w,u⟩ := pass.2 i l
    exact h j i u (yes j w)
  | under xs =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at pass
    refine outside a pass.1.1 ?_ pass.1.2
    intro i l
    obtain ⟨j,w,u⟩ := pass.2 i l
    cases v : p i with
    | false => rfl
    | true =>
      have z := h i j u v
      rw [no j w] at z
      contradiction

theorem reject {r : Rule} {tree : Tree} (ok : check r tree [] []=true)
    (a : Label) {p} (h : respects r p) :
    ¬ CompareTail.hit (event a p true) (17^16) :=
  checked h a tree [] [] ok (by simp) (by simp)

end BranchProof
