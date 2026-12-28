import Trio
namespace Fault

abbrev ten (s : Nat) : Prop :=
  s=5 ∨ s=7 ∨ s=9 ∨ s=11 ∨ s=13 ∨ s=15 ∨ s=17 ∨ s=19 ∨ s=23 ∨ s=90
def target (row : Bool) (s : Nat) :=
  if row then s else if s=90 then 2 else if s=23 then 3 else s/2
def lamp : Panel := fun i s =>
  match i with
  | 0 => (s%2)==1
  | 1 => (s/2%2)==1
  | 2 => (s/4%2)==1
  | 3 => (s/8%2)==1
  | 4 => (s/16%2)==1
  | 5 => (s/32%2)==1
  | 6 => (s/64%2)==1
  | _ => false

theorem distinct {s u : Nat} (x : ten s) (y : ten u)
    (a : lamp 1 s=lamp 1 u) (b : lamp 2 s=lamp 2 u)
    (c : lamp 3 s=lamp 3 u) (d : lamp 4 s=lamp 4 u) : s=u := by
  rcases x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases y with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | contradiction

theorem upper (t : Nat) (row : Bool) :
    Win lamp (target row) (4*t+4) (start ten t) := by
  refine lead ten (lamp 1) ⟨1, Or.inl rfl⟩ (fun r => 2*r+3) (by intros; omega) ?_ t _ _ 0 0
    (by omega) (by omega) (by omega) (by intro s k h; simpa [start] using h)
  intro ans r m p cost ok
  have frame : Trio lamp (target row) (fun s => ten s ∧ lamp 1 s = ans)
      (lamp 2) (lamp 3) (lamp 4) := by
    refine ⟨⟨2, Or.inl rfl⟩, ⟨3, Or.inl rfl⟩, ⟨4, Or.inl rfl⟩, ?_, ?_⟩
    · intro s hs
      rcases hs.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro s u hs hu a b c
      exact congrArg _ (distinct hs.1 hu.1 (hs.2.trans hu.2.symm) a b c)
  apply triple m frame p 0 0 0 0 r <;> try omega
  intro s k h
  obtain ⟨d,a,c⟩ := ok s k h
  exact ⟨⟨d,a⟩, by simpa [loss] using c⟩

private def first (r : Bool) : Fan lamp (target r) where
  x := 11
  a := 9
  b := 15
  c := 90
  neqA := by cases r <;> decide
  neqB := by cases r <;> decide
  narrow := by
    rintro q ⟨i, rfl|rfl⟩ <;>
      rcases i with _|_|_|_|_|_|_|i <;> first | decide | simp [lamp,inv,diff]

private def second (r : Bool) : Fan lamp (target r) where
  x := 19
  a := 17
  b := 23
  c := 90
  neqA := by cases r <;> decide
  neqB := by cases r <;> decide
  narrow := by
    rintro q ⟨i, rfl|rfl⟩ <;>
      rcases i with _|_|_|_|_|_|_|i <;> first | decide | simp [lamp,inv,diff]

theorem lower (t : Nat) (row : Bool) :
    ¬Win lamp (target row) (4*t+3) (start ten t) := by
  have base : ∀ i, ten i → Pay (start ten t) i t 0 := fun _ d k h => ⟨d,by omega⟩
  have aa : Account (first row) t (start ten t) 0 := by
    refine ⟨base 11 ?_, 0, 0, 0, base 9 ?_, base 15 ?_, base 90 ?_, Or.inl ?_, rfl⟩
      <;> cases row <;> decide
  have bb : Account (second row) t (start ten t) 0 := by
    refine ⟨base 19 ?_, 0, 0, 0, base 17 ?_, base 23 ?_, base 90 ?_, Or.inl ?_, rfl⟩
      <;> cases row <;> decide
  rw [show 4*t+3=t+(3*(t+1)) by omega]
  refine fork ?_ ?_ aa bb (by omega) (by omega)
  · cases row <;> decide
  · rintro q ⟨i, rfl|rfl⟩ <;> rcases i with _|_|_|_|_|_|_|i <;> simp [spend,first,second,lamp,inv,diff]

-- Four starts indexed 0,1,2,3. Collapse equal columns to 85, 136 and 138.
abbrev four (s : Nat) : Prop := s=0 ∨ s=1 ∨ s=2 ∨ s=3
def block : Panel := fun i s =>
  match i with
  | 0 => 0 < s
  | 1 => 1 < s
  | 2 => 2 < s
  | _ => false
def full (s : Nat) := if s=0 ∨ s=3 then 1 else 0

theorem blockUpper (t : Nat) : Win block full (3*t+2) (start four t) := by
  refine lead four (block 2) ⟨2, Or.inl rfl⟩ (fun r => r+1) (by intros; omega) ?_ t _ _ 0 0
    (by omega) (by omega) (by omega) (by intro s k h; simpa [start] using h)
  intro ans r m p cost ok
  refine lead (fun s => four s ∧ block 2 s = ans) (block 0) ⟨0, Or.inl rfl⟩
    (fun _ => 0) (by intros; omega) ?_ r _ _ 0 0 (by omega) (by omega) (by omega) ?_
  · intro a r n w _ hw
    apply stop
    intro x y i j hx hy
    obtain ⟨⟨u,b⟩,c,_⟩ := hw x _ hx
    obtain ⟨⟨v,B⟩,C,_⟩ := hw y _ hy
    have xx := b.trans B.symm
    have yy := c.trans C.symm
    rcases u with rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl <;>
      first | rfl | contradiction
  · intro s k h
    obtain ⟨d,b,u⟩ := ok s k h
    exact ⟨⟨d,b⟩,by simpa using u⟩

private def leftBranch : Fan block full where
  x := 2
  a := 0
  b := 3
  c := 2
  neqA := by decide
  neqB := by decide
  narrow := by
    rintro q ⟨i,rfl|rfl⟩ <;> rcases i with _|_|_|i <;> first | decide | simp [block,inv,diff]

theorem blockLower (t : Nat) : ¬Win block full (3*t+1) (start four t) := by
  have base : ∀ i, four i → Pay (start four t) i t 0 := fun _ d k h => ⟨d,by omega⟩
  have a : Account leftBranch t (start four t) (t+1) := by
    refine ⟨base 2 (by decide), 0, 0, t+1, base 0 (by decide), base 3 (by decide),
        (by intro k h; omega), Or.inr (by omega), by omega⟩
  rw [show 3*t+1=t+(2*t+1) by omega]
  intro w
  have h := reserve w a
  omega
end Fault
