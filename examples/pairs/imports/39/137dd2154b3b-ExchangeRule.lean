import SignalTable

noncomputable section
namespace Signal
open Window.Spill

abbrev Code := Nat → Nat → Nat
abbrev Info := Nat → Nat
def known : Info := fun k => k
def hidden : Info := fun _ => 0

def answers (u : Info) (f : Code) :=
  ∃ g : Nat → Nat → Nat → Nat → Nat, ∀ k, seven k → ∀ b j,
    g (u k) (seen k b) (f k b) j=seen k (b+j)
def different (u : Info) (f : Code) (x y : Point) :=
  u x.1 = u y.1 → f x.1 x.2 ≠ f y.1 y.2
def protects (u : Info) (f : Code) :=
  (∀ x y,(x,y)∈wires → different u f x y) ∧
  (∀ b,12≤b → different u f (14,b) (46,1))

variable {u : Info} {f : Code} {x y : Point}

theorem necessary (H : answers u f) : protects u f := by
  obtain ⟨g,G⟩ := H
  constructor
  · intro x y E I N
    obtain ⟨K,_,T,_,S,j,J⟩ := edge E
    apply J
    rw [←G _ K,←G _ T,I,N,S]
  · intro b L I N
    obtain ⟨M,U⟩ := tail b L
    change u 14=u 46 at I
    change f 14 b=f 46 1 at N
    exact U ((G 14 (by unfold seven; decide) b 1).symm.trans
      ((by rw [I,M,N] : g (u 14) (seen 14 b) (f 14 b) 1=g (u 46) (seen 46 1) (f 46 1) 1).trans
        (G 46 (by unfold seven;decide) 1 1)))

theorem reset (H : early (stop x)) : stop x=x := by
  rcases x with ⟨k,i⟩
  simp only [early,stop] at H ⊢
  congr 1
  omega

theorem avoid (P : protects u f) (E : (stop x,stop y)∈wires) : different u f x y := by
  obtain ⟨_,L,_,M,_⟩ := edge E
  rw [reset L,reset M] at E
  exact P.1 _ _ E

theorem border (P : protects u f) (A : stop x=(14,12)) (B : stop y=(46,1)) :
    different u f x y := by
  rcases x with ⟨k,i⟩
  rcases y with ⟨l,j⟩
  simp only [stop,Prod.mk.injEq] at A B
  obtain ⟨rfl,hi⟩ := A
  obtain ⟨rfl,hj⟩ := B
  change min i 12=12 at hi
  change min j 12=1 at hj
  rw [show j=1 by omega]
  exact P.2 i (by omega)

theorem unique {k b l a : Nat} (P : protects u f) (K : seven k) (L : seven l)
    (I : u k=u l) (E : seen k b=seen l a) (F : f k b=f l a) : stop (k,b)=stop (l,a) := by
  rw [knows K,knows L] at E
  rcases alternatives ⟨K,min_le_right _ _⟩ ⟨L,min_le_right _ _⟩ E with
    Y|R|R|⟨A,B⟩|⟨A,B⟩
  · exact Y
  · exact (avoid P R I F).elim
  · exact (avoid P R I.symm F.symm).elim
  · exact (border P A B I F).elim
  · exact (border P A B I.symm F.symm).elim

def fits (u : Info) (f : Code) (r t a : Nat) (x : Point) : Bool :=
  decide (x.2<cut x.1 ∧ u x.1=r ∧ seen x.1 x.2=t ∧ f x.1 x.2=a)

def decode (u : Info) (f : Code) (r t a j : Nat) :=
  match records.find? (fits u f r t a) with
  | some (k,b) => seen k (b+j)
  | none => t

theorem sufficient (P : protects u f) : answers u f := by
  refine ⟨decode u f,?_⟩
  intro k K b j
  unfold decode
  split
  · rename_i t a H
    have T := ((member _).mp (List.mem_of_find?_eq_some H)).1
    have Q := List.find?_some H
    simp only [fits,decide_eq_true_eq] at Q
    obtain ⟨A,B,C,D⟩ := Q
    change seven t at T
    change a<cut t at A
    have U := unique (b:=a) (a:=b) P T K B C D
    simp only [stop,Prod.mk.injEq] at U
    obtain ⟨rfl,Y⟩ := U
    rw [show a=b by omega]
  · rename_i H
    have L : cut k≤b := by
      by_contra! h
      have M : (k,b)∈records := (member _).mpr ⟨K,h.le⟩
      have Z := List.find?_eq_none.mp H _ M
      simp [fits,h] at Z
    rw [knows K,knows K]
    simp only [stop,min_eq_right L,min_eq_right (show cut k≤b+j by omega)]

theorem criterion (u : Info) (f : Code) : answers u f ↔ protects u f := ⟨necessary,sufficient⟩

def verify (u : Info) (f : Code) :=
  wires.all fun e => decide (u e.1.1=u e.2.1 → f e.1.1 e.1.2 ≠ f e.2.1 e.2.2)

theorem good (V : verify u f=true) (T : ∀ b,12≤b → different u f (14,b) (46,1)) :
    answers u f := by
  refine sufficient ⟨?_,T⟩
  intro x y W
  unfold different
  have H := List.all_eq_true.mp V _ W
  exact of_decide_eq_true H

theorem direct (V : verify known f=true) : answers known f :=
  good V (fun _ _ e => False.elim ((by decide : (14:Nat)≠46) e))

end Signal
