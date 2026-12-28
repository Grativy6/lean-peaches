import Barriers

namespace ThreeAnswers
open ColorCover Panel Barriers
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


-- A link names two seatings. A triangle is three such links.
abbrev Link := Nat × Nat
abbrev Triangle := Link × Link × Link
def validPair (m : Nat) (p : Link) :=
  ((decide (p.1<120) && decide (p.2<120)) && (head p.1 != head p.2)) &&
  (see p.1 0 == see p.2 0 && (m.testBit (see p.1 1) && m.testBit (see p.2 1)))
def valid (m l : Nat) (t : Triangle) :=
  (validPair m t.1 && (validPair m t.2.1 && validPair m t.2.2)) &&
  ((see t.1.2 l == see t.2.1.1 l) &&
    ((see t.2.1.2 l == see t.2.2.1 l) && (see t.2.2.2 l == see t.1.1 l)))

-- A partial prewritten second test assigns the pair values in x to no
-- and those in y to yes. Each link may agree on a different answer.
def joined (k x y : Nat) (p : Link) :=
  (x.testBit (see p.1 k) && x.testBit (see p.2 k)) ||
  (y.testBit (see p.1 k) && y.testBit (see p.2 k))
def together (k x y : Nat) (t : Triangle) :=
  joined k x y t.1 && (joined k x y t.2.1 && joined k x y t.2.2)
def covers (k : Nat) (ts : List Triangle) : List Nat → Nat → Nat → Bool
  | es,x,y => if ts.any (together k x y) then true else
    match es with
    | [] => false
    | e::rest => covers k ts rest (x ||| 2^e) y && covers k ts rest x (y ||| 2^e)
termination_by structural es _ _ => es

theorem coloring_law (k : Nat) (ts : List Triangle) (g : Nat → Bool)
    (ok : covers k ts ten 0 0=true) :
    ∃ t, t∈ts ∧ ∃ x y, Mono g x false ∧ Mono g y true ∧ together k x y t=true := by
  have aux (l : List Nat) (x y : Nat) (a : Mono g x false) (b : Mono g y true)
      (p : covers k ts l x y=true) :
      ∃ t, t∈ts ∧ ∃ x y, Mono g x false ∧ Mono g y true ∧ together k x y t=true := by
    induction l generalizing x y with
    | nil =>
      rw [covers] at p
      split at p
      · rename_i h
        obtain ⟨t,i,v⟩ := List.any_eq_true.mp h
        exact ⟨t,i,x,y,a,b,v⟩
      · contradiction
    | cons e l ih =>
      rw [covers] at p
      split at p
      · rename_i h
        obtain ⟨t,i,v⟩ := List.any_eq_true.mp h
        exact ⟨t,i,x,y,a,b,v⟩
      · cases q : g e
        · exact ih _ _ (up_law a q) b (Bool.and_eq_true_iff.mp p).1
        · exact ih _ _ a (up_law b q) (Bool.and_eq_true_iff.mp p).2
  exact aux ten 0 0 (by intro i h; simp at h) (by intro i h; simp at h) ok

def Separates (k l : Nat) (f g h : Nat → Bool) :=
  ∀ i j, i<120 → j<120 → see i 0=see j 0 →
    f (see i 1)=f (see j 1) → g (see i k)=g (see j k) → h (see i l)=h (see j l) → head i=head j

theorem triangle_law (m k l : Nat) (ts : List Triangle) (f g h : Nat → Bool)
    (b : Bool) (a : Mono f m b)
    (p : ts.all (valid m l)=true) (q : covers k ts ten 0 0=true) : ¬Separates k l f g h := by
  intro sep
  obtain ⟨t,it,x,y,lo,hi,j⟩ := coloring_law _ _ g q
  have test (r : Link) (v : validPair m r=true) (e : joined k x y r=true) :
      h (see r.1 l) ≠ h (see r.2 l) := by
    simp only [validPair,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at v
    simp only [joined,Bool.or_eq_true,Bool.and_eq_true] at e
    intro he
    apply v.1.2
    apply sep r.1 r.2 v.1.1.1 v.1.1.2 v.2.1
      ((a _ v.2.2.1).trans (a _ v.2.2.2).symm) _ he
    exact e.elim (fun z=>(lo _ z.1).trans (lo _ z.2).symm)
      (fun z=>(hi _ z.1).trans (hi _ z.2).symm)
  have v := List.all_eq_true.mp p t it
  simp only [valid,together,Bool.and_eq_true,beq_iff_eq] at v j
  have ab := test _ v.1.1 j.1
  have bc := test _ v.1.2.1 j.2.1
  have ca := test _ v.1.2.2 j.2.2
  rw [v.2.1] at ab
  rw [v.2.2.1] at bc
  rw [v.2.2.2] at ca
  cases d : h (see t.1.1 l) <;> cases e : h (see t.2.1.1 l) <;>
    cases z : h (see t.2.2.1 l) <;> simp [d,e,z] at ab bc ca
end ThreeAnswers
