import Combined
namespace Lamps.Four

def fourList := [3,5,6,7,9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,29,30,33,34,35,36,37,38,40,41,42,45,46,48,49,50,53,54,57,58,61,62]
def fiveList := [1,3,5,6,7,9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,28,30,33,34,35,36,37,38,40,41,42,44,46,48,49,50,52,54,56,58,60,62]

def unpack : Nat → Nat → Word
  | 0, _ => []
  | k+1, a => (a%2==1)::unpack k (a/2)

def key (h q : Nat) (x : Word) := wt (x.drop h) % q
def accepts (h : Nat) (x : Word) := wt x==1 || (wt x==2 && (h==2 || !x.headD false))

def data (h q : Nat) (bits : List Nat) : Plan :=
  let first := fun i => unpack 6 (bits[i]?.getD 0)
  ⟨first, key h q, fun j i => !(j==key h q (first i)) || accepts h (first i)⟩

def check (n : Nat) (p : Plan) : Bool :=
  (List.range n).all (fun i => decide (0<wt (p.first i)) &&
    (List.range n).all (fun j => i==j || !inclB (p.first j) (p.first i) ||
      (!reply p i && p.ask (p.pick (p.first i)) j)))

theorem converse (x y : Word) (L : x.length=y.length) (H : below x y) :
    inclB x y=true := by
  induction x generalizing y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => simp at L
    | cons b y =>
      rw [inclB,Bool.and_eq_true]
      have K : a=true → b=true := H 0
      exact ⟨by cases a <;> cases b <;> simp_all,ih y (by simpa using L) (fun i => H (i+1))⟩

theorem width (a d : Nat) : (unpack d a).length=d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => rw [unpack,List.length_cons,ih]

theorem pass {m n h q : Nat} {bits : List Nat}
    (E : check m (data h q bits)=true) (P : 0<q) (K : n≤m) : together n h q := by
  let p := data h q bits
  have W (i : Nat) : (p.first i).length=6 := width _ _
  refine ⟨p,⟨fun _ _ => W _,?_,sufficient ?_⟩,?_⟩
  · intro x
    exact Nat.mod_lt _ P
  · change check m p =true at E
    unfold check at E
    rw [List.all_eq_true] at E
    constructor
    · intro i I
      have U := E i (List.mem_range.mpr (by omega))
      rw [Bool.and_eq_true] at U
      exact .inl (nonempty _ (of_decide_eq_true U.1))
    · intro i j I J N L
      have U := E i (List.mem_range.mpr (by omega))
      rw [Bool.and_eq_true] at U
      have V := List.all_eq_true.mp U.2 j (List.mem_range.mpr (by omega))
      simpa [N,converse _ _ ((W j).trans (W i).symm) L] using V
  · intro x y H
    change key h q x=key h q y
    unfold key
    rw [H]

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem verified4 : check 41 (data 2 3 fourList)=true := by decide +kernel
theorem verified5 : check 42 (data 1 3 fiveList)=true := by decide +kernel
theorem verified2 : check 41 (data 1 2 fiveList)=true := by decide +kernel

theorem exact4 (n : Nat) : room n 2 ↔ n≤41 :=
  ⟨limit,fun H => ⟨3,pass verified4 (by decide) H⟩⟩
theorem exact5 (n : Nat) : room n 1 ↔ n≤42 :=
  ⟨five,fun H => ⟨3,pass verified5 (by decide) H⟩⟩
theorem joint (n : Nat) : together n 1 2 ↔ n≤41 := ⟨budget,pass verified2 (by decide)⟩

theorem relax {n h q k b : Nat} (T : together n h q) (H : k≤h) (K : q≤b) :
    together n k b := by
  obtain ⟨p,⟨W,B,C⟩,R⟩ := T
  refine ⟨p,⟨W,fun x => Nat.lt_of_lt_of_le (B x) K,C⟩,?_⟩
  intro x y E
  apply R
  have M := congrArg (List.drop (h-k)) E
  simpa only [List.drop_drop,show k+(h-k)=h by omega] using M

theorem any (n q : Nat) : together n 0 q ↔ allows n 6 q := by
  constructor
  · exact fun ⟨p,P,_⟩ => ⟨p,P⟩
  · exact fun ⟨p,P⟩ => ⟨p,P,fun x y E => congrArg p.pick (by simpa using E)⟩

theorem frontier (h q : Nat) :
    together 42 h q ↔ (h=0 ∧ 2≤q) ∨ (h=1 ∧ 3≤q) := by
  constructor
  · intro H
    by_cases big : 2≤h
    · have R : room 42 2 := ⟨q,relax H big (Nat.le_refl _)⟩
      have := limit R
      omega
    by_cases one : h=1
    · by_cases k : q≤2
      · have := budget (relax H (by omega) k)
        omega
      omega
    by_cases l : q≤1
    · have V := relax H (Nat.zero_le _) l
      rw [any,capacity _ _ _ (by decide)] at V
      change 42≤35 at V
      omega
    omega
  · rintro (⟨rfl,Q⟩|⟨rfl,Q⟩)
    · apply relax (h:=0) _ (Nat.le_refl _) Q
      rw [any,capacity _ _ _ (by decide)]
      change 42≤50
      decide
    · exact relax (pass verified5 (by decide) (Nat.le_refl 42)) (Nat.le_refl _) Q

end Lamps.Four
