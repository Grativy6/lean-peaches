import Std

/- Compare two counts on the Boolean cube, one symmetric chain at a time. -/
namespace Lamps

abbrev Word := List Bool

def litAt (x : Word) (i : Nat) := x[i]?.getD false = true
def below (x y : Word) := ∀ i, litAt x i → litAt y i

def wt : Word → Nat
  | [] => 0
  | false::x => wt x
  | true::x => wt x + 1

theorem extend {x y : Word} {a b : Bool}
    (h : a=true → b=true) (t : below x y) : below (a::x) (b::y) := by
  rintro (_ | i)
  · exact h
  · exact t i

def run : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + run n (fun i => f (i+1))

theorem run_add (n : Nat) (f g : Nat → Nat) :
    run n (fun i => f i + g i) = run n f + run n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ih]
    omega

theorem unitSum {n : Nat} {f : Nat → Nat} (H : ∀ i, i<n → f i≤1) : run n f ≤ n := by
  induction n generalizing f with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [run]
    have l := ih (f:=fun i => f (i+1)) (fun i j => H _ (by omega))
    have a := H 0 (by omega)
    omega

theorem segment {n b w : Nat} {f : Nat → Nat} (B : b+w≤n)
    (A : ∀ i, b≤i → i<b+w → 1≤f i) : w≤run n f := by
  induction n generalizing f b w with
  | zero => omega
  | succ n ih =>
    rw [run]
    cases w with
    | zero => omega
    | succ w =>
      cases b with
      | zero =>
        have h := ih (f:=fun i => f (i+1)) (b:=0) (w:=w) (by omega)
          (fun i _ l => A _ (by omega) (by omega))
        have k := A 0 (by omega) (by omega)
        omega
      | succ b =>
        have h := ih (f:=fun i => f (i+1)) (b:=b) (w:=w+1) (by omega)
          (fun i j l => A _ (by omega) (by omega))
        omega

def mass : Nat → (Word → Nat) → Nat
  | 0, f => f []
  | d+1, f => mass d (fun x => f (false::x) + f (true::x))

structure Chain (d b n : Nat) (c : Nat → Word) : Prop where
  center : 2*b+n=d+1
  size : ∀ i, i<n → (c i).length=d ∧ wt (c i)=b+i
  nest : ∀ i j, i≤j → j<n → below (c i) (c j)

def long (c : Nat → Word) : Nat → Word
  | 0 => false::c 0
  | i+1 => true::c i

def short (c : Nat → Word) (i : Nat) : Word := false::c (i+1)

variable {d b n : Nat} {c : Nat → Word}

theorem longer (C : Chain d b (n+1) c) : Chain (d+1) b (n+2) (long c) where
  center := by have := C.center; omega
  size := by
    rintro (_|i) I
    · simpa only [long,List.length_cons,wt] using
        And.intro (congrArg Nat.succ (C.size 0 (by omega)).1) (C.size 0 (by omega)).2
    · obtain ⟨L,W⟩ := C.size i (by omega)
      simp only [long,List.length_cons,wt,L,W,Nat.add_assoc,and_self]
  nest := by
    rintro (_|i) (_|j) I J
    · exact extend (by simp) (C.nest 0 0 (by omega) (by omega))
    · exact extend (by simp) (C.nest 0 j (by omega) (by omega))
    · omega
    · exact extend (by simp) (C.nest i j (by omega) (by omega))

theorem shorter (C : Chain d b (n+1) c) : Chain (d+1) (b+1) n (short c) where
  center := by have := C.center; omega
  size := by
    intro i I
    obtain ⟨L,W⟩ := C.size (i+1) (by omega)
    simp only [short,List.length_cons,wt,L,W,true_and]
    omega
  nest i j I J := extend (by simp) (C.nest _ _ (by omega) (by omega))

theorem compare_cube {f g : Word → Nat}
    (h : ∀ b n c, Chain d b n c → run n (fun i => f (c i)) ≤ run n (fun i => g (c i))) :
    mass d f ≤ mass d g := by
  induction d generalizing f g with
  | zero =>
    have C : Chain 0 0 1 (fun _ => []) :=
      ⟨rfl,fun _ e => ⟨rfl,by rw [wt]; omega⟩,fun _ _ _ _ _ k => k⟩
    simpa only [mass,run,Nat.add_zero] using h _ _ _ C
  | succ d ih =>
    rw [mass,mass]
    apply ih
    rintro b (_|n) c C
    · exact Nat.le_refl _
    have A := h _ _ _ (longer C)
    have B := h _ _ _ (shorter C)
    simp only [run,long,short] at A B ⊢
    rw [run_add,run_add]
    omega

def ind (xs : List Word) (x : Word) : Nat := if x∈xs then 1 else 0
theorem small (xs : List Word) (x : Word) : ind xs x ≤ 1 := by
  unfold ind
  split <;> decide
theorem found {xs : List Word} {x : Word} : ind xs x = 1 ↔ x∈xs := by
  simp [ind]

theorem mass_add (d : Nat) (f g : Word → Nat) :
    mass d (fun x => f x + g x) = mass d f + mass d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    rw [mass,mass,mass,←ih]
    congr 1
    funext
    omega

theorem mass_zero (d : Nat) : mass d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem unit (x : Word) : mass x.length (ind [x]) = 1 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons,mass,←ih]
    congr 1
    funext y
    cases a <;> simp [ind]

theorem number {xs : List Word} (N : xs.Nodup) (L : ∀ x ∈ xs, List.length x=d) :
    mass d (ind xs) = xs.length := by
  induction xs with
  | nil =>
    rw [show ind [] = fun _ => 0 by funext; simp [ind]]
    exact mass_zero d
  | cons x xs ih =>
    obtain ⟨M,R⟩ := List.nodup_cons.mp N
    have H : ind (x::xs) = fun y => ind [x] y + ind xs y := by
      funext y
      by_cases e : y=x
      · subst y; simp [ind,M]
      · simp [ind,e]
    have a := unit x
    rw [L x (by simp)] at a
    rw [H,mass_add,a,ih R (by intros; apply L; simp_all),List.length_cons,Nat.add_comm]

theorem visits {f : Nat → Nat} (h : ∀ i,i<n → f i ≤ 1) :
    run n f = ((List.range n).filter (fun i => f i==1)).length := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [run,List.range_succ_eq_map,List.filter_cons,List.filter_map,
      ih (f:=fun i => f (i+1)) (fun i k => h _ (by omega))]
    have t := h 0 (by omega)
    by_cases e : f 0=1
    · simp only [e,beq_self_eq_true,ite_true,List.length_cons,List.length_map,Nat.add_comm 1]
      rfl
    · have z : f 0=0 := by omega
      simp only [z,Nat.zero_add,show (0==1:Bool)=false from rfl,Bool.false_eq_true,
        ite_false,List.length_map]
      rfl

theorem separate {f paint : Nat → Nat} {q : Nat} (L : ∀ i, i<n → f i≤1)
    (B : ∀ i, i<n → f i=1 → paint i<q)
    (D : ∀ i j, i<j → j<n → f i=1 → f j=1 → paint i≠paint j) : run n f ≤ q := by
  rw [visits L]
  let s := (List.range n).filter (fun i => f i==1)
  have P (i) : i∈s ↔ i<n ∧ f i=1 := by simp [s]
  have inc : s.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have U : (s.map paint).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ inc
    intro i j I J lt
    exact D _ _ lt ((P _).mp J).1 ((P _).mp I).2 ((P _).mp J).2
  have sub : s.map paint ⊆ List.range q := by
    intro x X
    obtain ⟨i,I,rfl⟩ := List.mem_map.mp X
    exact List.mem_range.mpr (B i ((P _).mp I).1 ((P _).mp I).2)
  simpa only [List.length_map,List.length_range] using U.length_le_of_subset sub

end Lamps
