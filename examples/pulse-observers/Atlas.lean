import DepthBound

/- Every five-bit label word occurs exactly once. The order is
   skipped 15, normal larger drops, normal smaller drops, skipped 16,
   both skipped. This is the list of ALL possible Boolean questions
   that obey the three necessary same-source identifications. -/
namespace Atlas
open Required Five Planner

structure Word where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq

def read (w : Word) : Cell → Bool
  | .fifteen => w.a
  | .big => w.b
  | .small => w.c
  | .sixteen => w.d
  | .both => w.e

def encode (f : Cell → Bool) : Word := ⟨f A,f B,f C,f D,f E⟩
def symbols := [false,true]
def all := symbols.flatMap fun i => symbols.flatMap fun j => symbols.flatMap fun k =>
  symbols.flatMap fun l => symbols.map fun m => Word.mk i j k l m

theorem recover (w : Word) : encode (read w) = w := rfl

theorem converse (f : Cell → Bool) : read (encode f) = f := by
  funext c
  cases c <;> rfl

theorem occurs (w : Word) : w ∈ all := by
  have h (x : Bool) : x ∈ symbols := by cases x <;> decide
  rcases w with ⟨a,b,c,d,e⟩
  simp only [all,List.mem_flatMap,List.mem_map]
  exact ⟨a,h a,b,h b,c,h c,d,h d,e,h e,rfl⟩

theorem distinct : all.Nodup ∧ all.length = 32 := by decide +kernel

theorem different {v w : Word} (eq : question (read v) = question (read w)) : v = w := by
  have same : read v = read w := by
    funext c
    have h := congrFun (congrFun eq (representative c).1) (representative c).2
    rw [question,question,rep] at h
    exact h
  exact congrArg encode same

theorem full (q : Skip.Mask → Bool → Bool) :
    (∃ t, certified q t) ↔ ∃ w ∈ all, question (read w) = q := by
  rw [Branching.classification,label_stable]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨encode f,occurs _,by rw [converse];exact funext fun m => funext (h m)⟩
  · rintro ⟨w,_,rfl⟩
    exact ⟨read w,fun _ _ => rfl⟩

def fixed (w : Word) := !((shape (read w)).bc && (shape (read w)).de)
def excess (w : Word) := close (shape (read w)) != shape (read w)
def take (n : Nat) := all.filter (fun w => rounds (shape (read w)) == n)

theorem fixed_ok (w : Word) : fixed w = true ↔ Menus.possible (question (read w)) := by
  rw [Required.fixed_iff]
  unfold fixed
  cases (shape (read w)).bc <;> cases (shape (read w)).de <;> decide

theorem census :
    (all.filter fixed).length = 24 ∧
    (all.filter excess).length = 4 ∧
    (take 0).length = 2 ∧ (take 1).length = 8 ∧
    (take 2).length = 18 ∧ (take 3).length = 4 := by decide +kernel

def demo : Word := ⟨false,false,true,true,false⟩
def hard : Word := ⟨true,false,true,true,false⟩

theorem extra :
    (shape (read demo)).cd = false ∧ (close (shape (read demo))).cd = true ∧
    (shape (read hard)).cd = false ∧ (close (shape (read hard))).cd = true ∧
    rounds (shape (read demo)) = 2 ∧ rounds (shape (read hard)) = 3 := by decide +kernel

theorem third_test {t : ProbeTree.Tree Bool}
    (ok : certified (question (read hard)) t) :
    3 ≤ ProbeTree.depth t ∧ 4 ≤ (DepthBound.tests t).length :=
  ⟨DepthBound.minimum_rounds ok,DepthBound.minimum_nodes ok⟩

end Atlas
