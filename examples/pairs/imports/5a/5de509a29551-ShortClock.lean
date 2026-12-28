import Repeater
noncomputable section
namespace Signal.Short

abbrev Site := Bool × Nat
def paint (f : Tag) (x : Site) := f x.1 x.2
def key (h : Hint) (p : Nat) (x : Point) : Site := (h x.1,x.2%p)
def arcs (h : Hint) (p : Nat) :=
  wires.map (fun w => (key h p w.1,key h p w.2)) ++
  (List.range p).map (fun i => ((h 14,i),(h 46,1%p)))

variable {h : Hint} {p m : Nat} {f : Tag}

theorem apart (T : answers hidden (use h f)) (R : repeats p f) (P : 0<p)
    {x y} (E : (x,y)∈arcs h p) : paint f x≠paint f y := by
  rcases List.mem_append.mp E with E|E
  · obtain ⟨⟨⟨k,i⟩,⟨l,j⟩⟩,W,F⟩ := List.mem_map.mp E
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj F
    have N := need T W rfl
    unfold use at N
    rw [by_mod R (h k) i,by_mod R (h l) j] at N
    exact N
  · obtain ⟨i,_,F⟩ := List.mem_map.mp E
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj F
    have A := ban T R P i
    rw [by_mod R (h 46) 1] at A
    exact A

def adjacent (h : Hint) (p : Nat) (x y : Site) :=
  decide ((x,y)∈arcs h p ∨ (y,x)∈arcs h p)
def test (h : Hint) (p : Nat) : List Site → Bool
  | [o,a,b,c,d,e,f,g] =>
    let j := adjacent h p
    j o a && j o b && j o c && j o d && j o e && j o f && j o g &&
    j a b && j b c && j c d && j d e && j e f && j f g && j g a
  | _ => false

def patterns (s : Bool) : List (List Site) :=
  if s then
   [[(true,0),(true,0),(true,0),(true,0),(true,0),(true,0),(true,0),(true,0)],
   [(false,1),(false,1),(false,1),(false,1),(false,1),(false,1),(false,1),(false,1)],
   [(false,0),(false,0),(false,0),(false,0),(false,0),(false,0),(false,0),(false,0)],
   [(false,2),(false,2),(false,2),(false,2),(false,2),(false,2),(false,2),(false,2)],
   [(false,1),(true,0),(true,1),(true,0),(true,1),(true,0),(true,1),(true,2)],
   [(false,0),(false,2),(false,3),(false,2),(false,3),(false,2),(false,3),(false,5)],
   [(false,0),(false,1),(true,0),(false,1),(true,0),(false,1),(true,0),(true,6)]]
  else
   [[(true,0),(true,0),(true,0),(true,0),(true,0),(true,0),(true,0),(true,0)],
   [(false,1),(false,1),(false,1),(false,1),(false,1),(false,1),(false,1),(false,1)],
   [(false,0),(false,1),(false,2),(false,1),(false,2),(false,1),(false,2),(true,0)],
   [(false,1),(false,2),(true,2),(false,2),(true,2),(false,2),(true,2),(true,3)],
   [(false,1),(false,2),(true,0),(false,2),(true,0),(false,2),(true,0),(true,1)],
   [(false,0),(false,1),(true,0),(false,1),(true,0),(false,1),(true,0),(true,1)],
   [(false,1),(true,0),(true,1),(true,2),(true,3),(true,4),(true,5),(true,6)]]

def trial (s : Bool) (p : Nat) := test (form s false false) p ((patterns s)[p-1]?.getD [])

theorem checked (s : Bool) (P : 0<p) (H : p<8) : trial s p=true := by
  have G : ∀ a, ∀ i : Fin 7, trial a (i.val+1)=true := by decide +kernel
  simpa only [Nat.sub_add_cancel P] using G s ⟨p-1,by omega⟩

theorem gap (T : answers hidden (use h f)) (R : repeats p f) (P : 0<p)
    {x y} (E : adjacent h p x y=true) : paint f x≠paint f y := by
  unfold adjacent at E
  exact (of_decide_eq_true E).elim (apart T R P) (fun F => Ne.symm (apart T R P F))

theorem impossible (T : answers hidden (use h f)) (R : repeats p f) (P : 0<p)
    (L : bounded 3 f) {row} (W : test h p row=true) : False := by
  unfold test at W
  split at W
  · rename_i o a b c d e i g
    simp only [Bool.and_eq_true] at W
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨oa,ob⟩,oc⟩,od⟩,oe⟩,oi⟩,og⟩,ab⟩,bc⟩,cd⟩,de⟩,ei⟩,ig⟩,ga⟩ := W
    have B (j) : paint f j<3 := L _ _
    have H (x y z) (I : adjacent h p o x=true) (J : adjacent h p o y=true)
        (K : adjacent h p o z=true) (U : adjacent h p x y=true) (V : adjacent h p y z=true) :
        paint f x=paint f z := by
      have ret {s t u v : Nat} (bs : s<3) (bt : t<3) (bu : u<3) (bv : v<3)
          (h1 : s≠t) (h2 : s≠u) (h3 : s≠v) (h4 : t≠u) (h5 : u≠v) : t=v := by omega
      exact ret (B o) (B x) (B y) (B z) (gap T R P I) (gap T R P J)
        (gap T R P K) (gap T R P U) (gap T R P V)
    exact gap T R P ga ((H _ _ _ oa ob oc ab bc).trans
      ((H _ _ _ oc od oe cd de).trans (H _ _ _ oe oi og ei ig))).symm
  · contradiction

theorem push (C : clock hidden h m p) : clock hidden (shape h) m p := by
  obtain ⟨v,L,⟨g,G⟩,R⟩ := C
  refine ⟨change h v,fun _ _ => L _ _,⟨g,?_⟩,fun _ _ => R _ _⟩
  intro k K b j
  unfold use change
  rw [repr h K]
  unfold whereAt
  have E : xor (xor (h k) (h 11)) (h 11)=h k := by cases h k <;> cases h 11 <;> rfl
  rw [E]
  exact G k K b j

theorem least (C : clock hidden h 3 p) (P : 0<p) : 8≤p := by
  by_contra! N
  obtain ⟨A,_,E⟩ := forced C P
  have S := push C
  rw [cheap_shape ⟨A,E rfl⟩] at S
  obtain ⟨v,L,T,R⟩ := S
  exact impossible T R P L (checked _ P N)

end Signal.Short
