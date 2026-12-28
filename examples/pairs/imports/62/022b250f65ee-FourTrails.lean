import FewRecords
namespace Trace17
open Source17 TwoReadings

inductive Card where
  | fresh | dissent | copy | missing
  deriving DecidableEq
open Card

def vs := [1,2,3,4,5,6]
def answer : Card → Bool
  | dissent => false
  | _ => true
def graph (c : Card) : Graph
  | 1 => .root
  | 2 => if c=fresh ∨ c=dissent then .root else .gap
  | 3 => .via 1 []
  | 4 => match c with
         | fresh | dissent => .via 2 []
         | copy => .via 5 []
         | missing => .via 6 []
  | 5 => if c=copy then .via 3 [] else .gap
  | _ => .gap

def out (c : Card) := solve (graph c) (answer c) 3 4 vs
def rowAt (c : Card) (a : Nat) := trail (graph c) (vs.length+1) a

def enclosed (g : Graph) (ns : List Nat) :=
  ns.all (fun s => (parents (g s)).all (fun t => ns.contains t)) = true

theorem scope {g : Graph} {ns : List Nat} (ok : enclosed g ns) {x : Nat} (p : x∈ns) :
    covers g x ns := by
  rintro z ⟨l,q⟩
  induction q with
  | here => exact p
  | hop e _ ih =>
    exact ih (List.contains_iff_mem.mp
      (List.all_eq_true.mp (List.all_eq_true.mp ok _ p) _ e))

theorem all (c : Card) : covers (graph c) 3 vs ∧ covers (graph c) 4 vs := by
  have valid : enclosed (graph c) vs := by cases c <;> unfold enclosed <;> decide
  exact ⟨scope valid (by decide),scope valid (by decide)⟩

theorem record (c : Card) : tells (graph c) (answer c) 3 4 (out c) :=
  (correct (all c).1 (all c).2 _ _).mp rfl

theorem old :
    [("fresh",answer fresh,rowAt fresh 3,rowAt fresh 4),
     ("dissent",answer dissent,rowAt dissent 3,rowAt dissent 4),
     ("copy",answer copy,rowAt copy 3,rowAt copy 4),
     ("missing",answer missing,rowAt missing 3,rowAt missing 4)]=TwoReadings.samples := by
  rfl

theorem answers : [out fresh,out dissent,out copy,out missing]=
    [Result.yes,Result.no,Result.no,Result.unresolved] := by
  have h := TwoReadings.sample_results
  rw [←old] at h
  exact h

theorem list_of (c : Card) (xs : List Nat)
    (nd : xs.Nodup) (rows : xs=(rowAt c 3).seen++(rowAt c 4).seen) :
    roster (graph c) 3 4 xs := by
  refine ⟨nd,fun y => ?_⟩
  rw [rows,List.mem_append]
  exact or_congr (reaches_all (all c).1) (reaches_all (all c).2)

theorem fresh_cost : least (graph fresh) true 3 4 .yes 4 :=
  full_price (answer:=.yes) (record fresh) (by decide)
    (list_of fresh [3,1,4,2] (by decide) rfl)

theorem missing_cost : least (graph missing) true 3 4 .unresolved 4 :=
  full_price (answer:=.unresolved) (record missing) (by decide)
    (list_of missing [3,1,4,6] (by decide) rfl)

theorem receipt : forces (graph copy) true 3 4 [4,5] .no := by
  apply no.mpr
  right
  exact ⟨3,[],[4,5],.here _,.hop (y:=5) (by decide) (.hop (by decide) (.here _)),
    by simp,fun _ h => h⟩

theorem copy_cost : least (graph copy) true 3 4 .no 2 := by
  intro n
  constructor
  · intro h
    have path := (cheap.mp h).resolve_left (by decide)
    by_cases low : n≤1
    · obtain ⟨z,l,r,p,q,small⟩ := path
      have bad := adjacent (g:=graph copy) (a:=3) (b:=4) ⟨z,l,r,p,q,by omega⟩
      exact (by decide : ¬(3=4 ∨ 4∈parents (graph copy 3) ∨ 3∈parents (graph copy 4))) bad |>.elim
    omega
  · exact fun h => ⟨[4,5],h,receipt⟩

-- Both trails can end in a gap yet have a certified common note.
def sharedGap : Graph
  | 3 | 4 => .via 6 []
  | _ => .gap

def fork : Graph
  | 1 | 2 => .root
  | 3 => .via 5 [6]
  | 4 => .via 2 []
  | 5 | 6 => .via 1 []
  | _ => .gap

def cycle : Graph
  | 1 => .root
  | 3 => .via 1 []
  | 4 => .via 5 []
  | 5 => .via 4 []
  | _ => .gap

theorem controls :
    solve sharedGap true 3 4 vs=.no ∧ solve fork true 3 4 vs=.yes ∧
    solve cycle true 3 4 vs=.unresolved := by decide

end Trace17
