import OneEdge.Colors
namespace Window.Readers
open OneEdge
variable {W O D : Type}

abbrev Bank (W : Type) := (W → Bool) → Prop
abbrev Decoder (O D : Type) := O → D → Bool → Prop
def active (T : Task W O D) (x : W) := ∃ y,T.conflict.Adj x y
def agrees (T : Task W O D) (f g : W → Bool) :=
  ∀ x,active T x → f x=g x
def serves (T : Task W O D) (d : Decoder O D) (f : W → Bool) :=
  ∀ x o, d o (T.see x o) (f x) ↔ T.want x o
def sound (T : Task W O D) (s : Bank W) := ∀ f,s f → T.Sufficient f
def common (T : Task W O D) (s : Bank W) :=
  ∃ d : Decoder O D,∀ f,s f → serves T d f
def routed (T : Task W O D) (s : Bank W) (key : (W → Bool) → ℕ) :=
  ∃ d : ℕ → Decoder O D,∀ f,s f → serves T (d (key f)) f
def selects (T : Task W O D) (s : Bank W) (key : (W → Bool) → ℕ) :=
  ∀ f g,s f → s g → key f=key g → agrees T f g

variable {T : Task W O D} {d : Decoder O D} {f g r : W → Bool}

theorem separate (a : serves T d f) (b : serves T d g) {x y : W}
    (e : T.conflict.Adj x y) : f x ≠ g y := by
  obtain ⟨o,same,bad⟩ := e
  intro eq
  apply bad
  rw [←a x o,←b y o,same,eq]

theorem lock (a : serves T d f) (b : serves T d g) : agrees T f g := by
  rintro x ⟨y,e⟩
  have u := separate a a e
  have v := separate b a e
  revert u v
  cases f x <;> cases g x <;> cases f y <;> decide

-- Decoder supplied with a key chosen solely from the codebook.
def witness (T : Task W O D) (s : Bank W) (key : (W → Bool) → ℕ) (u : ℕ)
    (o : O) (d : D) (m : Bool) :=
  ∃ g x,s g ∧ key g=u ∧ T.see x o=d ∧ g x=m ∧ T.want x o

theorem routed_iff (T : Task W O D) (s : Bank W) (key : (W → Bool) → ℕ) :
    routed T s key ↔ sound T s ∧ selects T s key := by
  constructor
  · rintro ⟨R,h⟩
    refine ⟨fun f m => ⟨_,h f m⟩,?_⟩
    intro f g u v eq
    have b := h g v
    rw [←eq] at b
    exact lock (h f u) b
  · rintro ⟨ok,eq⟩
    refine ⟨witness T s key,?_⟩
    intro f a x o
    constructor
    · rintro ⟨g,y,b,k,t,e,p⟩
      by_contra no
      have edge : T.conflict.Adj y x := ⟨o,t,fun u => no (u.mp p)⟩
      have clash := (T.sufficient_iff_proper f).mp (ok _ a) edge
      exact clash ((eq g f b a k y ⟨_,edge⟩).symm.trans e)
    · exact fun h => ⟨f,x,a,rfl,rfl,rfl,h⟩

theorem common_iff (T : Task W O D) (s : Bank W) :
    common T s ↔ sound T s ∧ ∀ f g,s f → s g → agrees T f g := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨fun f m => ⟨r,h f m⟩,fun f g m n => lock (h f m) (h g n)⟩
  · rintro ⟨a,e⟩
    obtain ⟨d,h⟩ := (routed_iff T s (fun _ => 0)).mpr ⟨a,fun f g m n _ => e f g m n⟩
    exact ⟨d 0,h⟩

-- A decoder which leaves both inputs usable whenever the world is isolated.
def generous (T : Task W O D) (r : W → Bool) (o : O) (d : D) (m : Bool) :=
  ∃ x,T.see x o=d ∧ (active T x → r x=m) ∧ T.want x o

theorem accepts (h : T.Sufficient r) (e : agrees T r f) : serves T (generous T r) f := by
  intro x o
  constructor
  · rintro ⟨y,same,key,yes⟩
    by_contra no
    have edge : T.conflict.Adj y x := ⟨o,same,fun u => no (u.mp yes)⟩
    exact (T.sufficient_iff_proper _).mp h edge
      ((key ⟨x,edge⟩).trans (e x ⟨y,edge.symm⟩).symm)
  · exact fun b => ⟨x,rfl,e x,b⟩

theorem largest (h : T.Sufficient r) (b : W → Bool) :
    serves T (generous T r) b ↔ agrees T r b :=
  ⟨lock (accepts h (fun _ _ => rfl)),accepts h⟩

theorem maximal (h : T.Sufficient r) (rd : serves T d r) (b : W → Bool) (u : serves T d b) :
    serves T (generous T r) b := accepts h (lock rd u)

end Window.Readers
