import Supply
namespace Swings
open OneMore.Swap

variable {c : Nat} {S r : Row} {w : Int}
theorem bounds (range : interior c S) (x : Int) (mem : x∈supply c S) :
    -(c:Int)≤x ∧ x≤c := by
  rcases field _ _ _ mem with eq|eq|m
  · omega
  · omega
  have := range x m;omega

theorem witness (range : interior c S) (hw : w∈S) : support c S w := by
  let r := chosen c S w
  have use : r.Perm (supply c S) := uses c hw
  have ok : Valid (book c r) :=
    genuine fun x mem => (bounds range _ (use.subset mem)).1
  have lim := range _ hw
  have h : value c r 1=c ∧ value c r 2=2*(c:Int) ∧ value c r 3=c ∧
      value c r 4=c+w ∧ value c r 5=w ∧ value c r 6=c+w ∧ bill c r 2=0 ∧
      bill c r 5=2*(c:Int)+w := by
    have p := header c c c (-(c:Int)) w (-(c:Int)) c
      (-(c:Int)::padding c (S.erase w))
    dsimp only [r,chosen];omega
  have endAt (t : Nat) (hi : 6≤t) : value c r t≤c+w := by
    have e : value c r ((t-6)+6)=c+w+value c (-(c:Int)::padding c (S.erase w)) (t-6) := by
      simp only [r,chosen,next];omega
    rw [show t-6+6=t by omega] at e
    have good : interior c (S.erase w) :=
      fun a ha => range a (List.mem_of_mem_erase ha)
    have le (i : Nat) : value c (-(c:Int)::padding c (S.erase w)) i≤0 := by
      cases i with
      | zero => rw [zero];omega
      | succ i => rw [next];have := ceiling good i;omega
    have := le (t-6);omega
  have start := zero c r
  have regular (t : Nat) (i : t≠2) (j : t≠5) : value c r t<2*(c:Int) ∧
      value c r t<2*(c:Int)+w := by
    by_cases hi : 6≤t
    · have := endAt t hi;omega
    rcases (show t=0 ∨ t=1 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl <;> omega
  have a : Best (value c r) 2 := by
    intro t i;by_cases j : t=5
    · subst t;omega
    have := regular t i j;omega
  have b : Best (bill c r) 5 := by
    intro t j;by_cases i : t=2
    · subst t;omega
    rw [notElsewhere c r t i j];have := regular t i j;omega
  have recorded : log (value c r) (bill c r) 1 4 (2*(c:Int)) (2*(c:Int)) := by
    intro t
    change bill c r t-value c r t=
      if t=2 then -(2*(c:Int)) else if t=5 then 2*(c:Int) else 0
    split
    · subst t;omega
    split
    · subst t;omega
    rename_i i j;rw [notElsewhere _ _ _ i j];omega
  refine ⟨r,use,h.2.1,by unfold apart;omega,ok,a,b,recorded,?_⟩
  change bill c r 5-value c r 2=w;omega

theorem only (_pos : 0<c) (range : interior c S) (live : S≠[]) (h : support c S w) : w∈S := by
  obtain ⟨r,perm,_,run⟩ := h
  have many : 6≤r.length := by
    rw [perm.length_eq]
    cases S with
    | nil => contradiction
    | cons x xs => simp [supply,padding]
  obtain ⟨a,x,y,m,p,q,tail,eq⟩ : ∃ a x y m p q tail,r=a::x::y::m::p::q::tail := by
    match r with
    | a::x::y::m::p::q::tail => exact ⟨_,_,_,_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp at many
  subst r
  have data := header c a x y m p q tail
  have allowed (i : Int) (hi : i∈a::x::y::m::p::q::tail) :=
    bounds range _ (perm.subset hi)
  have := allowed x (by simp)
  have := allowed y (by simp)
  have := allowed p (by simp)
  have := allowed q (by simp)
  let r := a::x::y::m::p::q::tail
  have actual : possible (2*(c:Int)) (2*(c:Int)) w := ⟨c,1,4,book c r,run⟩
  have interval := (sharp _ _ _).mp actual
  unfold within at interval
  have logAt : log (value c r) (bill c r) 1 4 (2*(c:Int)) (2*(c:Int)) := run.2.2.2.2.1
  have two : bill c r 2-value c r 2= -(2*(c:Int)) := logAt 2
  have five : bill c r 5-value c r 5=2*(c:Int) := logAt 5
  have top : bill c r 5-value c r 2=w := run.2.2.2.2.2
  unfold r at two five top
  have eq : m=w := by omega
  have inside : m∈supply c S := perm.subset (by simp)
  rw [eq] at inside
  rcases field _ _ _ inside with e|e|inS
  · omega
  · omega
  exact inS

theorem arbitrary (c : Nat) (S : Row) (w : Int) (pos : 0<c)
    (range : interior c S) (live : S≠[]) : support c S w ↔ w∈S :=
  ⟨only pos range live,witness range⟩
end Swings
