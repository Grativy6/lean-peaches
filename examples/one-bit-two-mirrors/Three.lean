import Residue

namespace MirrorResidue
variable {m : Nat} {c : Nat → Nat}

/-- If any three eligible colors are available, even two bits cannot
recover the orientation and the selected pair simultaneously. -/
def PairDecoder (m : Nat) (c : Nat → Nat) (allowed : Nat → Prop) (Message : Type) : Prop :=
  ∃ read : Message → Nat → Nat, ∀ a b, allowed a → allowed b → SumFree m (fill m c a b) →
    ∃ msg, read msg = fill m c a b

private theorem pigeon (u v w x y : Bool × Bool) :
    u=v ∨ u=w ∨ u=x ∨ u=y ∨ v=w ∨ v=x ∨ v=y ∨ w=x ∨ w=y ∨ x=y := by
  obtain ⟨u1,u2⟩ := u
  obtain ⟨v1,v2⟩ := v
  obtain ⟨w1,w2⟩ := w
  obtain ⟨x1,x2⟩ := x
  obtain ⟨y1,y2⟩ := y
  revert u1 u2 v1 v2 w1 w2 x1 x2 y1 y2
  decide +kernel

theorem three_eligible_obstruct_two_bits (hm : 0 < m)
    (hs : Reflects m c) (hp : PartialOK m c) {a b d : Nat}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : Eligible m c a) (hb : Eligible m c b) (hd : Eligible m c d)
    {allowed : Nat → Prop} (aa : allowed a) (ab : allowed b) (ad : allowed d) :
    ¬PairDecoder m c allowed (Bool × Bool) := by
  rintro ⟨r, ok⟩
  have obtain_pair (i j : Nat) (ai : allowed i) (aj : allowed j) (hne : i ≠ j) (hi : Eligible m c i)
      (hj : Eligible m c j) : ∃ msg, r msg m = i ∧ r msg (2*m) = j := by
    obtain ⟨msg, e⟩ := ok i j ai aj ((completion_iff hm hs hp).mpr ⟨hne,hi,hj⟩)
    exact ⟨msg, by simp [e,fill,show 2*m ≠ m by omega]⟩
  obtain ⟨u, u₁,u₂⟩ := obtain_pair a b aa ab hab ha hb
  obtain ⟨v, v₁,v₂⟩ := obtain_pair a d aa ad had ha hd
  obtain ⟨w, w₁,w₂⟩ := obtain_pair b a ab aa (Ne.symm hab) hb ha
  obtain ⟨x, x₁,x₂⟩ := obtain_pair b d ab ad hbd hb hd
  obtain ⟨y, y₁,y₂⟩ := obtain_pair d a ad aa (Ne.symm had) hd ha
  rcases pigeon u v w x y with h|h|h|h|h|h|h|h|h|h <;> subst_vars <;> grind

def Among (a b d i : Nat) := i = a ∨ i = b ∨ i = d

theorem three_bits_for_three (m : Nat) (c : Nat → Nat) (a b d : Nat) :
    ∃ read : Bool × Bool × Bool → Nat → Nat,
      ∀ i j, Among a b d i → Among a b d j → i ≠ j →
        ∃ msg, read msg = fill m c i j := by
  let read := fun q : Bool × Bool × Bool =>
    let u := if q.2.1 then b else a
    let v := if q.2.2 then d else b
    orient m c u v q.1
  refine ⟨read, ?_⟩
  intro i j hi hj h
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  all_goals first
    | exact (h rfl).elim
    | exact ⟨(false,false,false), rfl⟩
    | exact ⟨(false,false,true), rfl⟩
    | exact ⟨(false,true,true), rfl⟩
    | exact ⟨(true,false,false), rfl⟩
    | exact ⟨(true,false,true), rfl⟩
    | exact ⟨(true,true,true), rfl⟩

/-- Even if the unordered pair itself is unknown, TWO bits are never
the minimum needed to recover every filling of a fixed symmetric core.
This holds for an arbitrary common palette, in particular for {0,...,5}. -/
theorem two_implies_one {allowed : Nat → Prop} (hm : 0 < m)
    (hs : Reflects m c) (hp : PartialOK m c)
    (h : PairDecoder m c allowed (Bool × Bool)) :
    PairDecoder m c allowed Bool := by
  by_cases existsPair : ∃ a b, allowed a ∧ allowed b ∧ SumFree m (fill m c a b)
  · obtain ⟨a,b,aa,ab,sf⟩ := existsPair
    obtain ⟨hab,ha,hb⟩ := (completion_iff hm hs hp).mp sf
    have two (d : Nat) (ad : allowed d) (hd : Eligible m c d) : d = a ∨ d = b := by
      by_cases da : d = a
      · exact Or.inl da
      by_cases db : d = b
      · exact Or.inr db
      exact (three_eligible_obstruct_two_bits hm hs hp hab (Ne.symm da)
        (Ne.symm db) ha hb hd aa ab ad h).elim
    refine ⟨orient m c a b, ?_⟩
    intro i j ai aj f
    obtain ⟨ne,ei,ej⟩ := (completion_iff hm hs hp).mp f
    rcases two i ai ei with rfl|rfl <;> rcases two j aj ej with rfl|rfl
    all_goals first
      | exact (ne rfl).elim
      | exact ⟨false,rfl⟩
      | exact ⟨true,rfl⟩
  · exact ⟨fun _ => c, fun a b aa ab hsf => (existsPair ⟨a,b,aa,ab,hsf⟩).elim⟩

theorem no_bit_fails_when_fillable {allowed : Nat → Prop} (hm : 0 < m)
    (hs : Reflects m c) (hp : PartialOK m c) {a b : Nat}
    (aa : allowed a) (ab : allowed b) (ok : SumFree m (fill m c a b)) :
    ¬ PairDecoder m c allowed Unit := by
  rintro ⟨read,h⟩
  obtain ⟨⟨⟩,u⟩ := h a b aa ab ok
  obtain ⟨⟨⟩,v⟩ := h b a ab aa ((swap_iff hm hs hp).mp ok)
  have e := congrFun (u.symm.trans v) m
  simp [fill] at e
  exact ((completion_iff hm hs hp).mp ok).1 e

end MirrorResidue
