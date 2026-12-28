import FourTrails
namespace Search17
open Source17 TwoReadings

-- There are n+1 names in play. The fan experiment numbers the desks 0,1.
def leaves (n : Nat) := List.range' 3 (n+1)
def base (n : Nat) : Graph
  | 0 => .via 3 (List.range' 4 n)
  | 1 => .via 2 []
  | _ => .root

def diverted (n i : Nat) : Graph := fun x =>
  if x=i then .via 1 [] else base n x

theorem big {i n : Nat} (m : i∈leaves n) : 3≤i := by
  obtain ⟨_,_,h⟩ := List.mem_range'.mp m
  omega

theorem few {g : Graph} {a : Nat} (k : known (g a)=true)
    (ends : ∀ y∈parents (g a),g y=.root) :
    closed g a ∧ ∀ y,reaches g a y → y=a ∨ y∈parents (g a) := by
  constructor
  · refine ⟨2,finished.mp ?_⟩
    rw [done,Bool.and_eq_true_iff,List.all_eq_true]
    refine ⟨k,fun y m => ?_⟩
    simp [done,ends y m,parents,known]
  · rintro y ⟨_,h⟩
    cases h with
    | here => exact Or.inl rfl
    | hop e p =>
      cases p with
      | here => exact Or.inr e
      | hop f _ => simp [ends _ e,parents] at f

theorem fresh (n : Nat) : tells (base n) true 0 1 .yes := by
  have left : ∀ z∈parents (base n 0),base n z=.root := by
    intro z u
    have := big (n:=n) u
    cases z with
    | zero => omega
    | succ z => cases z with
      | zero => omega
      | succ => rfl
  have right : ∀ z∈parents (base n 1),base n z=.root := by
    intro z u
    have e : z=2 := List.mem_singleton.mp u
    rw [e]
    rfl
  obtain ⟨a,x⟩ := few rfl left
  obtain ⟨b,y⟩ := few rfl right
  refine ⟨rfl,?_,a,b⟩
  rintro ⟨z,p,q⟩
  have small : z=1 ∨ z=2 := (y z q).imp_right List.mem_singleton.mp
  rcases x z p with eq|m
  · omega
  · have := big (n:=n) m
    omega

theorem two (n i : Nat) (h : i∈leaves n) :
    least (diverted n i) true 0 1 .no 2 := by
  have hi := big h
  have l : parents (diverted n i 0)=leaves n := by
    rw [diverted,ite_eq_right (by omega : 0≠i)]
    rfl
  have r : parents (diverted n i 1)=[2] := by
    rw [diverted,ite_eq_right (by omega : 1≠i)]
    rfl
  have e : i∈parents (diverted n i 0) := l.symm ▸ h
  have f : 1∈parents (diverted n i i) := by simp [diverted,parents]
  intro k
  rw [cheap]
  constructor
  · rintro (bad|⟨z,u,v,a,b,hk⟩)
    · cases bad
    by_cases shortK : k≤1
    · have far := adjacent (g:=diverted n i) (a:=0) (b:=1) ⟨z,u,v,a,b,by omega⟩
      rw [l,r] at far
      rcases far with wrong|mem|mem
      · omega
      · have := big mem
        omega
      · simp at mem
    omega
  · intro k2
    exact Or.inr ⟨1,[0,i],[],.hop e (.hop f (.here 1)),.here 1,k2⟩

inductive Reader where
  | stop (value : Result)
  | ask (x : Nat) (next : Entry → Reader)

def play (g : Graph) : Reader → Result
  | .stop v => v
  | .ask x next => play g (next (g x))
def trace (g : Graph) : Reader → List Nat
  | .stop _ => []
  | .ask x next => x::trace g (next (g x))
def solves (n : Nat) (t : Reader) :=
  play (base n) t = .yes ∧ ∀ i∈leaves n, play (diverted n i) t = .no

theorem unseen {g h : Graph} (t : Reader) (k : Nat)
    (know : agrees g h ((trace g t).take k)) (diff : play g t ≠ play h t) :
    k < (trace h t).length := by
  induction t generalizing k with
  | stop => exact (diff rfl).elim
  | ask x next ih =>
    cases k with
    | zero => simp [trace]
    | succ k =>
      rw [trace,List.take_succ_cons] at know
      have e := know x List.mem_cons_self
      rw [play,play,←e] at diff
      rw [trace,←e,List.length_cons]
      exact Nat.succ_lt_succ (ih _ k (fun _ m => know _ (List.mem_cons_of_mem _ m)) diff)

theorem omitted (xs ys : List Nat) : xs⊆ys ∨ ∃ i∈xs,i∉ys := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons x l ih =>
    rcases ih with sub|⟨i,m,h⟩
    · by_cases e : x∈ys
      · exact Or.inl fun _ k => (List.mem_cons.mp k).elim (fun id => id.symm ▸ e) (fun p => sub p)
      · exact Or.inr ⟨_,List.mem_cons_self,e⟩
    · exact Or.inr ⟨i,List.mem_cons_of_mem _ m,h⟩

theorem lower (n : Nat) (t : Reader) (ok : solves n t) :
    ∃ i∈leaves n,n+1≤(trace (diverted n i) t).length := by
  let xs := (trace (base n) t).take n
  have short : xs.length≤n := List.length_take_le ..
  have miss : ∃ i∈leaves n,i∉xs := by
    rcases omitted (leaves n) xs with inc|missing
    · have p := (List.nodup_range' 1).length_le_of_subset inc
      rw [List.length_range'] at p
      omega
    · exact missing
  obtain ⟨i,m,ne⟩ := miss
  refine ⟨i,m,unseen (g:=base n) t n ?_ ?_⟩
  · intro x k
    have nx : x≠i := fun e => ne (e ▸ k)
    simp [diverted,nx]
  · rw [ok.1,ok.2 i m]
    decide

def scan : List Nat → Reader
  | [] => .stop .yes
  | x::xs => .ask x fun e => if e=.root then scan xs else .stop .no

theorem limit (g : Graph) (xs : List Nat) : (trace g (scan xs)).length≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [scan,trace,List.length_cons,List.length_cons]
    by_cases h : g x=.root
    · rw [ite_eq_left h]
      exact Nat.succ_le_succ ih
    · rw [ite_eq_right h]
      exact Nat.succ_le_succ (Nat.zero_le _)

theorem clear (g : Graph) (xs : List Nat) (h : ∀ i∈xs,g i=.root) : play g (scan xs)=.yes := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,play,ite_eq_left (h _ List.mem_cons_self)]
    exact ih fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem found (g : Graph) (xs : List Nat) (i : Nat) (m : i∈xs) (bad : g i≠.root) :
    play g (scan xs)=.no := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rw [scan,play]
    by_cases h : g x=.root
    · rw [ite_eq_left h]
      exact ih ((List.mem_cons.mp m).resolve_left fun eq => bad (eq.symm ▸ h))
    · rw [ite_eq_right h]
      rfl

theorem upper (n : Nat) : solves n (scan (leaves n)) ∧
    ∀ g,(trace g (scan (leaves n))).length≤n+1 := by
  refine ⟨⟨clear _ _ ?_,fun i m => found _ _ i m (by simp [diverted])⟩,?_⟩
  · intro i h
    have := big h
    cases i with
    | zero => omega
    | succ i => cases i with
      | zero => omega
      | succ => rfl
  · intro g
    have h := limit g (leaves n)
    rwa [leaves,List.length_range'] at h

end Search17
