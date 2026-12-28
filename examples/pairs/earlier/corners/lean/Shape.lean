import Verdict
namespace Shape
open Peaches Peaches.Live

abbrev Gate := Bool → Bool → Bool
def allows (g : Gate) (x e : Bool) := g x e = true
def left (g : Gate) (x : Bool) := ∃ e, allows g x e
def right (g : Gate) (e : Bool) := ∃ x, allows g x e
def wide (g : Gate) : Prop := (∀ x, left g x) ∧ (∀ e, right g e)
def col (g : Gate) (e : Bool) := allows g false e ∧ allows g true e
def row (g : Gate) (x : Bool) := allows g x false ∧ allows g x true
def fork (g : Gate) := ∃ e, col g e
def zero (p : Bool → Bool → Prop) := ∀ x e y f, p x e → p y f → x=y ∧ e=f
def flat (p : Bool → Prop) := ∀ x y, p x → p y → x=y
def keeps (g : Gate) (u v : Bool → Prop) :=
  (∀ x, left g x ↔ u x) ∧ (∀ e, right g e ↔ v e)

theorem projection (g : Gate) (u v : Bool → Prop) (h : keeps g u v) :
    zero (allows g) ↔ flat u ∧ flat v := by
  constructor
  · intro done
    constructor
    · intro x y a b
      obtain ⟨e,he⟩ := (h.1 _).mpr a
      obtain ⟨f,hf⟩ := (h.1 _).mpr b
      exact (done x e y f he hf).1
    · intro e f a b
      obtain ⟨x,hx⟩ := (h.2 _).mpr a
      obtain ⟨y,hy⟩ := (h.2 _).mpr b
      exact (done x e y f hx hy).2
  · rintro ⟨l,r⟩ x e y f i j
    exact ⟨l x y ((h.1 _).mp ⟨e,i⟩) ((h.1 _).mp ⟨f,j⟩),
           r e f ((h.2 _).mp ⟨x,i⟩) ((h.2 _).mp ⟨y,j⟩)⟩

theorem other (g : Gate) (w : wide g) (h : fork g) : ∃ x, row g x := by
  obtain ⟨e,hf,ht⟩ := h
  obtain ⟨x,hx⟩ := w.2 (!e)
  exact ⟨x,by cases x <;> cases e <;> exact ⟨by assumption,by assumption⟩⟩

variable {n a b : Nat} {s : Log n} {g : Gate}
def possible (a b : Nat) (s : Log n) (x : Bool) :=
  ∃ w, Fits a b s w ∧ (Able w ↔ x = true)
def done (g : Gate) (a b : Nat) (s : Log n) :=
  zero fun x e => possible a b s x ∧ allows g x e
def fixed (g : Gate) (e : Bool) (a b : Nat) (s : Log n) :=
  flat fun x => possible a b s x ∧ allows g x e

theorem either_value (live : Both a b s) (x : Bool) : possible a b s x := by
  cases x with
  | false =>
    obtain ⟨w,h,nw⟩ := live.2
    exact ⟨w,h,iff_of_false nw (by decide)⟩
  | true =>
    obtain ⟨w,h,yw⟩ := live.1
    exact ⟨w,h,iff_of_true yw rfl⟩

theorem fixed_iff (e : Bool) :
    fixed g e a b s ↔ ¬(Both a b s ∧ col g e) := by
  constructor
  · rintro f ⟨l,h,t⟩
    exact Bool.noConfusion (f false true ⟨either_value l false,h⟩ ⟨either_value l true,t⟩)
  · have split : possible a b s false → possible a b s true → Both a b s := by
      rintro ⟨u,h,x⟩ ⟨v,k,y⟩
      exact ⟨⟨v,k,y.mpr rfl⟩,⟨u,h,fun z => Bool.noConfusion (x.mp z)⟩⟩
    rintro h x y ⟨i,r⟩ ⟨j,t⟩
    cases x <;> cases y
    · rfl
    · exact (h ⟨split i j,r,t⟩).elim
    · exact (h ⟨split j i,t,r⟩).elim
    · rfl

theorem live_open (wideG : wide g) (live : Both a b s) : ¬done g a b s := by
  intro z
  obtain ⟨e,h⟩ := wideG.1 false
  obtain ⟨f,j⟩ := wideG.1 true
  exact Bool.noConfusion (z false e true f ⟨either_value live _,h⟩ ⟨either_value live _,j⟩).1

/-- Answer truthfully once. This spends neither kind of error. -/
theorem keep {x : Bool} (p : possible a b s x) (i : Fin n) :
    possible a b (pass s i) x ∨ possible a b (miss s i) x := by
  obtain ⟨w,⟨h,k⟩,v⟩ := p
  cases u : w i with
  | true =>
    left
    refine ⟨w,⟨h,Nat.le_trans (total_mono ?_) k⟩,v⟩
    intro j
    by_cases e : j = i
    · subst j; simp [u]
    · simp [pass,mark,e]
  | false =>
    right
    refine ⟨w,⟨Nat.le_trans (total_mono ?_) h,k⟩,v⟩
    intro j
    by_cases e : j = i
    · subst j; simp [u]
    · simp [miss,mark,e]

theorem survives {x : Bool} (p : possible a b s x) (r : row g x) : ¬done g a b s := by
  intro h
  exact Bool.noConfusion (h x false x true ⟨p,r.1⟩ ⟨p,r.2⟩).2
end Shape
