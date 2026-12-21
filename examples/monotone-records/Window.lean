import Preview

/- A bounded preview for a general alphabet. A fresh plan may be
   chosen at each step. Among legal paths for the visible prefix,
   minimize the last position, then take the first step of that path. -/
namespace Window
open Stride

variable {α : Type}

def route (L : List α) (J : Nat) : Nat → List α → Nat → Prop
  | i,[],z => i=z
  | i,a::xs,z => ∃ j, move L false J i a j ∧ route L J j xs z

theorem suffix {L : List α} {J i xs ys} :
    reachable L false J i (xs ++ ys) ↔
      ∃ z, route L J i xs z ∧ reachable L false J z ys := by
  induction xs generalizing i with
  | nil =>
    simp [route]
  | cons a xs ih =>
    constructor
    · rintro ⟨j,m,h⟩
      obtain ⟨z,q,r⟩ := (ih (i:=j)).mp h
      exact ⟨z,⟨j,m,q⟩,r⟩
    · rintro ⟨z,⟨j,m,q⟩,r⟩
      exact ⟨j,m,(ih (i:=j)).mpr ⟨z,q,r⟩⟩

theorem least {P : Nat → Prop} (existsP : ∃ x, P x) :
    ∃ z, P z ∧ ∀ y, P y → z ≤ y := by
  obtain ⟨x,h⟩ := existsP
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases smaller : ∃ y, y < x ∧ P y
    · obtain ⟨y,e,q⟩ := smaller
      exact ih y e q
    exact ⟨x,h,fun y v => Nat.le_of_not_gt (fun a => smaller ⟨y,a,v⟩)⟩

def plan (L : List α) (J i : Nat) (a : α) (ys : List α) (f : Nat) :=
  move L false J i a f ∧ ∃ z, route L J f ys z ∧
    ∀ k, route L J i (a::ys) k → z ≤ k

noncomputable def first (L : List α) (J i : Nat) (a : α) (ys : List α) : Nat := by
  classical
  exact if e : ∃ f, plan L J i a ys f then Classical.choose e else i

theorem choose {L : List α} {J i a xs} (d : Nat)
    (h : reachable L false J i (a::xs)) :
    plan L J i a (xs.take d) (first L J i a (xs.take d)) := by
  have need : ∃ f, plan L J i a (xs.take d) f := by
    have v : reachable L false J i ((a::xs.take d) ++ xs.drop d) := by simpa
    obtain ⟨z,q,_⟩ := suffix.mp v
    obtain ⟨w,⟨f,m,c⟩,top⟩ := least (P:=route L J i (a::xs.take d)) ⟨z,q⟩
    exact ⟨f,m,w,c,top⟩
  simp only [first,dite_eq_left need]
  exact Classical.choose_spec need

theorem full {L : List α} {J i a xs f} (p : plan L J i a xs f) :
    move L false J i a f ∧ reachable L false J f xs := by
  obtain ⟨m,z,c,_⟩ := p
  have q : reachable L false J f (xs++[]) := suffix.mpr ⟨z,c,True.intro⟩
  exact ⟨m,by simpa using q⟩

theorem terminal {L : List α} {J i z} {xs : List α} (e : L[i]?=L[z]?)
    (last : L.length ≤ z+1) (p : reachable L false J z xs) :
    reachable L false J i xs := by
  induction xs with
  | nil => exact True.intro
  | cons b xs ih =>
    obtain ⟨k,m,r⟩ := p
    have l := m.1
    have u := reachable_label m
    have w : k=z := by omega
    subst k
    exact ⟨i,stay (e.trans m.2.2.1),ih r⟩

/-- A track with one extra level needs at most one future label. -/
theorem one {L : List α} {J i a xs f} (size : L.length ≤ J+2)
    (p : plan L J i a (xs.take 1) f) (q : reachable L false J i (a::xs)) :
    move L false J i a f ∧ reachable L false J f xs := by
  cases xs with
  | nil => exact full p
  | cons b ys =>
    obtain ⟨r,g,⟨h,m,e⟩,top⟩ := p
    obtain ⟨x,s,z,n,v⟩ := q
    refine ⟨r,?_⟩
    by_cases last : L.length ≤ z+1
    · exact ⟨h,m,terminal (m.2.2.1.trans n.2.2.1.symm) last v⟩
    have u := top z ⟨x,s,z,n,rfl⟩
    have w : h=g := e
    have l := m.1
    exact ⟨z,⟨by omega,by omega,n.2.2.1,by simp⟩,v⟩

/-- Two extra levels need at most two future labels. If the
    competing endpoint lies too far to match, use its middle level.
    The only remaining case is two equal requests at address zero. -/
theorem two {L : List α} {J i a xs f} (size : L.length ≤ J+3)
    (p : plan L J i a (xs.take 2) f) (q : reachable L false J i (a::xs)) :
    move L false J i a f ∧ reachable L false J f xs := by
  match xs with
  | [] => exact full p
  | [_] => exact full p
  | b::c::ys =>
    obtain ⟨r,w,⟨g,m,h,n,e⟩,top⟩ := p
    obtain ⟨x,t,y,u,z,v,l⟩ := q
    refine ⟨r,?_⟩
    have bound : h=w := e
    have win := top z ⟨x,t,y,u,z,v,rfl⟩
    have l1 := r.1
    have l2 := m.1
    have l3 := n.1
    have a1 := t.2.1
    have a2 := u.2.1
    have a3 := v.2.1
    by_cases last : L.length ≤ z+1
    · exact ⟨g,m,h,n,terminal (n.2.2.1.trans v.2.2.1.symm) last l⟩
    by_cases direct : z ≤ g+J
    · exact ⟨g,m,z,⟨by omega,direct,v.2.2.1,by simp⟩,l⟩
    by_cases mid : y ≤ f+J
    · exact ⟨y,⟨by omega,mid,u.2.2.1,by simp⟩,z,v,l⟩
    have eq : f=g := by omega
    have same : a=b := Option.some.inj
      (r.2.2.1.symm.trans ((congrArg (fun k => L[k]?) eq).trans m.2.2.1))
    subst b
    exact ⟨x,⟨by omega,by omega,t.2.2.1,by simp⟩,z,⟨by omega,by omega,v.2.2.1,by simp⟩,l⟩

abbrev Policy (α : Type) := Nat → α → List α → Nat

def executes (L : List α) (J d : Nat) (r : Policy α) : Nat → List α → Prop
  | _,[] => True
  | i,a::xs => move L false J i a (r i a (xs.take d)) ∧
      executes L J d r (r i a (xs.take d)) xs

def ready (L : List α) (J d : Nat) :=
  ∃ r : Policy α, ∀ i xs, reachable L false J i xs → executes L J d r i xs

theorem enough {L : List α} {J d} (size : L.length ≤ J+1+d) (range : d=1 ∨ d=2) :
    ready L J d := by
  refine ⟨first L J,?_⟩
  intro i xs ok
  induction xs generalizing i with
  | nil => exact True.intro
  | cons a xs ih =>
    have m : move L false J i a (first L J i a (xs.take d)) ∧
        reachable L false J (first L J i a (xs.take d)) xs := by
      rcases range with h|h
      · subst d
        exact one size (choose 1 ok) ok
      · subst d
        exact two size (choose 2 ok) ok
    exact ⟨m.1,ih _ m.2⟩

theorem feasible {L : List α} {J d r i xs} (p : executes L J d r i xs) :
    reachable L false J i xs := by
  induction xs generalizing i with
  | nil => exact True.intro
  | cons a xs ih => exact ⟨_,p.1,ih p.2⟩

theorem start_only {L : List α} {J d} (h : ready L J d) :
    Preview.knows L false J d := by
  obtain ⟨r,g⟩ := h
  refine ⟨fun a view _ => r 0 a view,?_⟩
  intro a xs p
  have w := g 0 (a::xs) p
  exact ⟨w.1,feasible w.2⟩

end Window
