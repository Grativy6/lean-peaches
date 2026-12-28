import LocalTalk

namespace ColorCover
open Candidates Inspect SmallMessages LocalTalk
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


open LocalTalk.Plan
-- At a guess the remaining fixed slots can be padded by silent steps.
def Follows : List Seat → Plan → Prop
  | [], guess _ => True
  | [], ask _ _ _ _ => False
  | _::_, guess _ => True
  | j::js, ask s _ l r => s=j ∧ Follows js l ∧ Follows js r

def probe : Plan → Nat → Bool
  | guess _, _ => false
  | ask _ f _ _, x => f x
def branch : Plan → Bool → Plan
  | guess t, _ => guess t
  | ask _ _ l r, b => if b then l else r
def step (p : Plan) (x : Nat) := branch p (probe p x)
def output : Plan → Code
  | guess t => t
  | ask _ _ _ _ => (0,0)

theorem pad_law (p : Plan) (js ks : List Seat) (h : Follows js p) :
    Follows (js++ks) p := by
  induction p generalizing js with
  | guess t => cases js++ks <;> trivial
  | ask s f a b ia ib =>
    cases js with
    | nil => exact False.elim h
    | cons j js => exact ⟨h.1,ia _ h.2.1,ib _ h.2.2⟩

theorem step_law (p : Plan) (j : Seat) (js : List Seat) (xs : List Nat)
    (ok : Follows (j::js) p) :
    Follows js (step p (atSeat j xs)) ∧ run xs (step p (atSeat j xs))=run xs p := by
  cases p with
  | guess t => cases js <;> exact ⟨trivial,rfl⟩
  | ask s f l r =>
    obtain ⟨rfl,a,b⟩ := ok
    cases h : f (atSeat s xs) <;> simp [step,branch,probe,run,h,a,b]

def play (p : Plan) (a b c d : Nat) :=
  output (step (step (step (step p a) b) c) d)
theorem play_law (p : Plan) (s t v w : Seat) (xs : List Nat) (ok : Follows [s,t,v,w] p) :
    play p (atSeat s xs) (atSeat t xs) (atSeat v xs) (atSeat w xs) = run xs p := by
  obtain ⟨i,a⟩ := step_law _ _ _ xs ok
  obtain ⟨j,b⟩ := step_law _ _ _ xs i
  obtain ⟨k,c⟩ := step_law _ _ _ xs j
  obtain ⟨h,d⟩ := step_law _ _ _ xs k
  unfold play
  rw [←a,←b,←c,←d]
  have done (q : Plan) (m : Follows [] q) : output q = run xs q := by
    cases q with
    | guess _ => rfl
    | ask _ _ _ _ => exact False.elim m
  exact done _ h

-- A cover is a list of sets. Every binary coloring contains one whole set on one side.
def inside (m u : Nat) := (m &&& u) == m
def cover (ms : List Nat) : List Nat → Nat → Nat → Bool
  | es,x,y => if ms.any (fun m => inside m x || inside m y) then true else
    match es with
    | [] => false
    | e::rest => cover ms rest (x ||| 2^e) y && cover ms rest x (y ||| 2^e)
termination_by structural es _ _ => es

def Mono (f : Nat → Bool) (m : Nat) (b : Bool) := ∀ e, m.testBit e=true → f e=b

theorem down_law {f : Nat → Bool} {u m : Nat} {b : Bool} (h : Mono f u b)
    (g : inside m u=true) : Mono f m b := by
  intro i e
  apply h
  have a := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp g)
  simp [e] at a
  exact a

theorem up_law {f : Nat → Bool} {u e : Nat} {b : Bool} (h : Mono f u b)
    (g : f e=b) : Mono f (u ||| 2^e) b := by
  intro i m
  simp [Nat.testBit_two_pow] at m
  rcases m with x|x
  · exact h i x
  · subst i; exact g

theorem cover_law (ms es : List Nat) (f : Nat → Bool)
    (ok : cover ms es 0 0=true) : ∃ m, m∈ms ∧ ∃ b, Mono f m b := by
  have aux (l : List Nat) (x y : Nat) (a : Mono f x false) (b : Mono f y true)
      (p : cover ms l x y=true) : ∃ m, m∈ms ∧ ∃ v, Mono f m v := by
    induction l generalizing x y with
    | nil =>
      rw [cover] at p
      split at p
      · rename_i q
        obtain ⟨m,i,t⟩ := List.any_eq_true.mp q
        refine ⟨m,i,?_⟩
        simp only [Bool.or_eq_true] at t
        exact t.elim (fun z=>⟨_,down_law a z⟩) (fun z=>⟨_,down_law b z⟩)
      · contradiction
    | cons e l ih =>
      rw [cover] at p
      split at p
      · rename_i q
        obtain ⟨m,i,t⟩ := List.any_eq_true.mp q
        refine ⟨m,i,?_⟩
        simp only [Bool.or_eq_true] at t
        exact t.elim (fun z=>⟨_,down_law a z⟩) (fun z=>⟨_,down_law b z⟩)
      · cases q : f e
        · exact ih _ _ (up_law a q) b (Bool.and_eq_true_iff.mp p).1
        · exact ih _ _ a (up_law b q) (Bool.and_eq_true_iff.mp p).2
  exact aux es 0 0 (by intro i h; simp at h) (by intro i h; simp at h) ok
end ColorCover
