import Lost
noncomputable section
namespace Signal
variable {h : Hint} {f : Tag} {p m n : Nat}

theorem add_period (R : repeats p f) (c b j) : f c (b+p*j)=f c b := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,R,ih]

theorem by_mod (R : repeats p f) (c b) : f c b=f c (b%p) := by
  have E := add_period R c (b%p) (b/p)
  rw [Nat.mod_add_div] at E
  exact E

theorem ban (A : answers hidden (use h f)) (R : repeats p f) (P : 0<p) (i : Nat) :
    f (h 14) i ≠ f (h 46) 1 := by
  have F := (necessary A).2 (i+p*12) (by omega) rfl
  change f (h 14) (i+p*12)≠f (h 46) 1 at F
  rw [add_period R] at F
  exact F

theorem forced (C : clock hidden h m p) (P : 0<p) :
    repeatable h ∧ 3≤m ∧ (m=3 → h 14≠h 91) := by
  obtain ⟨U,V⟩ := needed (has_clock C)
  obtain ⟨f,B,A,R⟩ := C
  have F := ban A R P
  refine ⟨⟨U,fun H => F 1 (by rw [H])⟩,V,?_⟩
  rintro rfl E
  have X := need A (k:=14) (t:=14) (i:=10) (j:=11) (by decide) rfl
  have Y := need A (k:=14) (t:=91) (i:=10) (j:=1) (by decide) rfl
  have Z := need A (k:=14) (t:=91) (i:=11) (j:=1) (by decide) rfl
  unfold use at X Y Z
  rw [←E] at Y Z
  have a := F 1
  have b := F 10
  have c := F 11
  have x := B (h 14) 1
  have y := B (h 14) 10
  have z := B (h 14) 11
  have d := B (h 46) 1
  omega

def three : Tag := fun c b =>
  (if c then [2,1,1,2,1,2,2,1] else [1,0,1,2,0,2,0,1])[b%8]?.getD 0 % 3
def four : Tag := fun c b =>
  (if c then [3,2,2,3,3,0] else [0,1,2,3,0,1])[b%6]?.getD 0 % 4

theorem cheap (s : Bool) : clock hidden (form s false false) 3 8 := by
  refine ⟨three,fun _ _ => Nat.mod_lt _ (by decide : 0<3),good ?_ ?_,?_⟩
  · cases s <;> decide +kernel
  · intro b _ _
    change three true b ≠ three false 1
    have C : ∀ i : Fin 8, three true i.val ≠ three false 1 := by decide +kernel
    have E := C ⟨b%8,by omega⟩
    simpa only [three,Nat.mod_mod] using E
  · intro c b; simp [three]

theorem regular (s v : Bool) : clock hidden (form s false v) 4 6 := by
  refine ⟨four,fun _ _ => Nat.mod_lt _ (by decide : 0<4),good ?_ ?_,?_⟩
  · cases s <;> cases v <;> decide +kernel
  · intro b _ _
    change four true b ≠ four false 1
    have C : ∀ i : Fin 6, four true i.val ≠ four false 1 := by decide +kernel
    have E := C ⟨b%6,by omega⟩
    simpa only [four,Nat.mod_mod] using E
  · intro c b; simp [four]

theorem side {a b c : Bool} (A : a≠b) (B : b≠c) : xor c a=false := by
  revert A B;cases a <;> cases b <;> cases c <;> decide

theorem cheap_shape (C : economical h) : shape h=form (whereAt h 27) false false := by
  obtain ⟨⟨P,R⟩,E⟩ := C
  rw [normal P]
  unfold whereAt
  rw [side P.1 R,side P.1 E]

theorem quick (C : economical h) : clock hidden h 3 8 := by
  apply roll
  rw [cheap_shape C]
  exact cheap _

theorem wider (C : repeatable h) : clock hidden h 4 6 := by
  obtain ⟨P,R⟩ := C
  apply roll
  rw [normal P]
  unfold whereAt
  rw [side P.1 R]
  exact regular _ _

def cycling (h : Hint) (m : Nat) := ∃ p,0<p ∧ clock hidden h m p
theorem more (C : clock hidden h m p) (H : m≤n) : clock hidden h n p := by
  obtain ⟨f,B,T⟩ := C
  exact ⟨f,fun c b => Nat.lt_of_lt_of_le (B c b) H,T⟩

theorem period_price (h : Hint) (m : Nat) :
    cycling h m ↔ (economical h ∧ 3≤m) ∨ (repeatable h ∧ 4≤m) := by
  constructor
  · rintro ⟨p,P,C⟩
    obtain ⟨A,B,D⟩ := forced C P
    by_cases E : m=3
    · exact .inl ⟨⟨A,D E⟩,B⟩
    exact .inr ⟨A,by omega⟩
  · rintro (⟨C,H⟩|⟨C,H⟩)
    · exact ⟨8,by decide,more (quick C) H⟩
    · exact ⟨6,by decide,more (wider C) H⟩

end Signal
