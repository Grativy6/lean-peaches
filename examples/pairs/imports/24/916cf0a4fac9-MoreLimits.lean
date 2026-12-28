import TwoWires
import Dyadic
noncomputable section
namespace Signal.Plus
open Window.Spill

def roster (k : Nat) := seven k ∨ ∃ m : Nat,k=2^m
def expanded (m : Nat) :=
  ∃ (f : Nat → Nat) (g : Nat → Nat → Nat → Nat → Nat),
    (∀ b,f b<m) ∧ ∀ k,roster k → ∀ b j,g k (seen k b) (f b) j=seen k (b+j)

abbrev Address := Nat → Nat
abbrev Word := Nat → Nat → Nat
def solves (h : Address) (f : Word) :=
  ∃ g : Nat → Nat → Nat → Nat, ∀ k,roster k → ∀ b j,
    g (seen k b) (f (h k) b) j=seen k (b+j)
def design (a m : Nat) (h : Address) (f : Word) :=
  (∀ k,h k<a) ∧ (∀ c b,f c b<m) ∧ solves h f
def price (a m : Nat) := ∃ h f,design a m h f
def cycle (a m p : Nat) := ∃ h f,design a m h f ∧ ∀ c b,f c (b+p)=f c b

def isPow (x : Nat) := 2^x.log2==x
theorem powers (i : Nat) : isPow (2^i)=true := by simp [isPow,Nat.log2_two_pow]
theorem outside {k} (K : seven k) : isPow k=false := by
  rcases K with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem expanded_iff (m : Nat) : expanded m ↔ 3≤m := by
  constructor
  · rintro ⟨f,g,B,G⟩
    exact (width m).mp ⟨f,B,g,fun k K b j => G k (.inl K) b j⟩
  intro L
  obtain ⟨g,G⟩ := shared_works
  refine ⟨fun b => b%3,fun k n x j => if isPow k then n else g k n x j,
    fun b => Nat.lt_of_lt_of_le (Nat.mod_lt b (by decide : 0<3)) L,?_⟩
  rintro k (K|⟨i,rfl⟩) b j
  · dsimp only
    rw [outside K];exact G k K b j
  · simp [powers,uniform]

theorem schedule : answers hidden (use guide three) := by
  apply good
  · decide +kernel
  intro b _ _
  change three (guide 14) b ≠ three (guide 46) 1
  rw [show guide 14=true by decide, show guide 46=false by decide]
  have C : ∀ i : Fin 8, three true i.val ≠ three false 1 := by decide +kernel
  simpa only [three,Nat.mod_mod] using C ⟨b%8,by omega⟩

theorem free : records.all (fun x => !isPow (level x) ||
    (decide (x.2 < cut x.1) && !(three (guide x.1) x.2 == 0)))=true := by decide +kernel

theorem reserved {k b} (K : seven k) (L : isPow (seen k b)=true) : three (guide k) b≠0 := by
  have F := List.all_eq_true.mp free (stop (k,b)) ((member _).mpr ⟨K,min_le_right _ _⟩)
  rw [knows K] at L
  simp only [L,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    beq_eq_false_iff_ne] at F
  rw [reset F.1] at F
  exact F.2

def group (k : Nat) := if isPow k then 2 else if guide k then 1 else 0
def dial (c b : Nat) := if c=2 then 0 else three (c==1) b
theorem pattern (k b : Nat) (K : seven k) : dial (group k) b=three (guide k) b := by
  unfold dial group
  rw [outside K]
  cases guide k <;> rfl

theorem reach : design 3 3 group dial := by
  refine ⟨?_,?_,?_⟩
  · intro k; unfold group; split_ifs <;> decide
  · intro c b; unfold dial; split
    · decide
    exact Nat.mod_lt _ (by decide : 0<3)
  obtain ⟨g,G⟩ := schedule
  refine ⟨fun n t j => if isPow n=true ∧ t=0 then n else g 0 n t j,?_⟩
  rintro k (K|⟨i,rfl⟩) b j
  · dsimp only
    rw [pattern _ _ K]
    have D : ¬(isPow (seen k b)=true ∧ three (guide k) b=0) := fun H => reserved K H.1 H.2
    rw [ite_eq_right D]
    exact G k K b j
  · simp [uniform,group,dial,powers]

theorem repeat8 (c b : Nat) : dial c (b+8)=dial c b := by
  simp [dial,three]

variable {h : Address} {f : Word} {a m : Nat}

theorem restriction (G : solves h f) : answers hidden (fun k => f (h k)) := by
  obtain ⟨g,T⟩ := G
  exact ⟨fun _ => g,fun k K b j => T _ (.inl K) b j⟩

theorem split_at {k i : Nat} (G : solves h f) (K : seven k) (E : seen k 0=2^i)
    (N : seen k 1≠2^i) (b : Nat) : f (h k) 0 ≠ f (h (2^i)) b := by
  obtain ⟨g,T⟩ := G
  intro F
  apply N
  have U := T (2^i) (.inr ⟨i,rfl⟩) b 1
  rw [uniform,uniform] at U
  have A := T k (.inl K) 0 1
  rw [E,F] at A
  exact A.symm.trans U

theorem eight (G : solves h f) (b : Nat) :
    f (h 11) 0≠f (h 8) b ∧ f (h 14) 0≠f (h 8) b := by
  constructor
  · exact split_at (i:=3) (k:=11) G (by unfold seven;decide)
      (by rw [rows11];decide) (by rw [rows11];decide) b
  · exact split_at (i:=3) (k:=14) G (by unfold seven;decide)
      (by rw [rows14];decide) (by rw [rows14];decide) b

theorem sixty_four (G : solves h f) (b : Nat) :
    f (h 91) 0≠f (h 64) b ∧ f (h 123) 0≠f (h 64) b := by
  constructor
  · exact split_at (i:=6) (k:=91) G (by unfold seven;decide)
      (by rw [rows91];decide) (by rw [rows91];decide) b
  · exact split_at (i:=6) (k:=123) G (by unfold seven;decide)
      (by rw [rows123];decide) (by rw [rows123];decide) b

theorem first_pair (W : solves h f) : f (h 11) 0≠f (h 14) 0 :=
  need (restriction W) (k:=11) (t:=14) (i:=0) (j:=0) (by decide) rfl

theorem lower (D : design a m h f) : 3≤a ∧ 3≤m := by
  obtain ⟨U,V,W⟩ := D
  have N := first_pair W
  obtain ⟨A,B⟩ := eight W 0
  have tri {x y z d : Nat} (a : x<d) (b : y<d) (c : z<d) (e : x≠y) (g : x≠z) (t : y≠z) :
      3≤d := by omega
  exact ⟨tri (U 11) (U 14) (U 8) (fun H => N (by rw [H])) (fun H => A (by rw [H]))
    (fun H => B (by rw [H])),tri (V _ _) (V _ _) (V _ _) N A B⟩

theorem bill (a m : Nat) : price a m ↔ 3≤a ∧ 3≤m := by
  constructor
  · exact fun ⟨_,_,D⟩ => lower D
  rintro ⟨A,B⟩
  obtain ⟨U,V,W⟩ := reach
  exact ⟨group,dial,fun k => Nat.lt_of_lt_of_le (U k) A,
    fun c b => Nat.lt_of_lt_of_le (V c b) B,W⟩

theorem third {x y z t : Nat} (X : x<3) (Y : y<3) (Z : z<3) (T : t<3)
    (P : x≠y) (A : x≠z) (B : y≠z) (C : x≠t) (D : y≠t) : z=t := by omega

theorem quiet (D : design 3 3 h f) {i : Nat} (I : i=8 ∨ i=64) (b c : Nat) :
    f (h i) b=f (h i) c := by
  obtain ⟨_,V,W⟩ := D
  rcases I with rfl|rfl
  · exact third (V _ _) (V _ _) (V _ _) (V _ _) (first_pair W)
      (eight W b).1 (eight W b).2 (eight W c).1 (eight W c).2
  · have N : f (h 91) 0≠f (h 123) 0 :=
      need (restriction W) (k:=91) (t:=123) (i:=0) (j:=0) (by decide) rfl
    exact third (V _ _) (V _ _) (V _ _) (V _ _) N
      (sixty_four W b).1 (sixty_four W b).2 (sixty_four W c).1 (sixty_four W c).2

theorem unused (D : design 3 3 h f) {k} (K : seven k) : h k≠h 8 := by
  have L := D.1
  have A := D.2.2
  have T := restriction A
  have V (t i j : Nat) (M : ((t,i),(t,j))∈wires) {r} (R : r=8 ∨ r=64) : h t≠h r := by
    intro E
    have F : f (h t) i ≠ f (h t) j := need T M rfl
    rw [E] at F
    exact F (quiet D R _ _)
  rcases K with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact V 11 9 10 (by decide) (.inl rfl)
  · exact V 14 6 7 (by decide) (.inl rfl)
  · exact V 29 8 9 (by decide) (.inl rfl)
  · exact V 46 9 11 (by decide) (.inl rfl)
  · exact V 27 12 13 (by decide) (.inl rfl)
  · exact V 91 14 15 (by decide) (.inl rfl)
  · have H : h 11≠h 14 := fun E => first_pair A (by rw [E])
    have R := third (L 11) (L 14) (L 8) (L 64) H
      (V 11 9 10 (by decide) (.inl rfl)) (V 14 6 7 (by decide) (.inl rfl))
      (V 11 9 10 (by decide) (.inr rfl)) (V 14 6 7 (by decide) (.inr rfl))
    exact fun E => (sixty_four A 0).2 (by rw [E,R])

theorem minimum {p} (C : cycle 3 3 p) (P : 0<p) : 8≤p := by
  obtain ⟨h,f,D,R⟩ := C
  have U := D.1
  have V := D.2.1
  have W := D.2.2
  have A : h 11≠h 14 := fun E => first_pair W (by rw [E])
  let q := fun k => h k == h 14
  let g : Tag := fun c => f (if c then h 14 else h 11)
  apply Short.least (h:=q) _ P
  obtain ⟨r,T⟩ := restriction W
  refine ⟨g,fun _ _ => V _ _,⟨r,?_⟩,fun _ _ => R _ _⟩
  intro k K b j
  have L : (if q k then h 14 else h 11) = h k := by
    by_cases H : h k=h 14
    · simp [q,H]
    rw [ite_eq_right (by simp [q,H])]
    exact third (U 8) (U 14) (U 11) (U k)
      (Ne.symm (unused D (by unfold seven;decide))) (Ne.symm (unused D (by unfold seven;decide)))
      (Ne.symm A) (Ne.symm (unused D K)) (Ne.symm H)
  unfold use g
  rw [L]
  exact T k K b j

end Signal.Plus
