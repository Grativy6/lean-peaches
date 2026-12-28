import Paths
namespace Lamps

def low (d q : Nat) := (d+1-q)/2
def layer (d q : Nat) (x : Word) := low d q ≤ wt x ∧ wt x ≤ low d q+q
def light (d q : Nat) (x : Word) :=
  if low d q ≤ wt x ∧ wt x ≤ low d q+q then 1 else 0
def seats (d q : Nat) := mass d (light d q)

theorem active {d q : Nat} {x : Word} (H : layer d q x) : light d q x=1 :=
  ite_eq_left H

theorem color_bound {d q : Nat} {xs : List Word} (paint : Word → Nat)
    (N : xs.Nodup) (L : ∀ x ∈ xs, List.length x = d)
    (B : ∀ x ∈ xs, paint x ≤ q)
    (P : ∀ x ∈ xs, ∀ y ∈ xs, below x y → x≠y → paint x≠paint y) :
    xs.length ≤ seats d q := by
  rw [←number N L]
  apply compare_cube
  intro b n c H
  have E := H.center
  refine Nat.le_trans (m:=min n (q+1)) ?_ ?_
  · apply Nat.le_min.mpr
    constructor
    · exact unitSum (by intros; apply small)
    · apply separate (paint:=fun i => paint (c i)) (by intros;apply small)
      · intro i _ A
        exact Nat.lt_succ_of_le (B _ (found.mp A))
      · intro i j h k a v
        apply P _ (found.mp a) _ (found.mp v) (H.nest _ _ (by omega) k)
        intro eq
        have e := (H.size _ (show i<n by omega)).2
        rw [eq,(H.size _ k).2] at e
        omega
  · apply segment (b:=low d q-b)
    · unfold low; omega
    intro i A Z
    unfold low at A Z
    apply Nat.le_of_eq
    symm
    apply active
    unfold layer low
    rw [(H.size i (by omega)).2]
    omega

def words : Nat → List Word
  | 0 => [[]]
  | d+1 => (words d).map (false::·) ++ (words d).map (true::·)

theorem words_in (x : Word) (d : Nat) : x∈words d ↔ x.length=d := by
  induction d generalizing x with
  | zero => simp [words]
  | succ d ih =>
    cases x with
    | nil => simp [words]
    | cons b x => cases b <;> simp [words,ih]

theorem distinct (d : Nat) : (words d).Nodup := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
    · exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih
    · exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih
    · intro a A b B
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp A
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp B
      simp

def menu (d q : Nat) := (words d).filter (fun x => light d q x == 1)

theorem menu_in {x : Word} {d q : Nat} : x∈menu d q ↔ x.length=d ∧ layer d q x := by
  simp [menu,light,layer,words_in]

theorem clean (d q : Nat) : (menu d q).Nodup :=
  List.Nodup.sublist List.filter_sublist (distinct _)

theorem mass_ext (d : Nat) (f g : Word → Nat)
    (h : ∀ x : Word,x.length=d → f x=g x) : mass d f=mass d g := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    apply ih
    intro x L
    rw [h _ (by simp [L]),h (true::x) (by simp [L])]

theorem total (d q : Nat) : seats d q = (menu d q).length := by
  rw [←number (clean d q) (d:=d) (fun _ h => (menu_in.mp h).1)]
  apply mass_ext
  intro x L
  simp [ind,menu_in,L,layer,light]

def tag (k : Nat) (x : Word) := if wt x=k then 1 else 0
def ways (d k : Nat) := mass d (tag k)

theorem choose_zero (d : Nat) : ways d 0=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ways,mass,←ih]
    apply mass_ext
    intro x _
    simp [tag,wt]
    rfl

theorem choose_succ (d k : Nat) : ways (d+1) (k+1) = ways d k + ways d (k+1) := by
  rw [ways,mass,ways,ways,← mass_add]
  apply mass_ext
  intro x _
  simp [tag,wt,Nat.add_comm]
  rfl

theorem price (d q : Nat) :
    seats d q = run (q+1) (fun i => ways d (low d q+i)) := by
  have all (b n : Nat) :
      mass d (fun x => if b ≤ wt x ∧ wt x < b+n then 1 else 0) =
      run n (fun i => ways d (b+i)) := by
    induction n generalizing b with
    | zero =>
      rw [show (fun x => if b ≤ wt x ∧ wt x < b+0 then 1 else 0) = (fun _ => 0) by
        funext x;split <;> omega]
      exact mass_zero d
    | succ n ih =>
      rw [run,Nat.add_zero,show (fun i => ways d (b+(i+1))) =
          (fun i => ways d (b+1+i)) by funext; congr 1; omega,←ih,ways,←mass_add]
      apply mass_ext
      intro x _
      unfold tag
      split <;> split <;> split <;> omega
  unfold seats light
  rw [←all]
  apply mass_ext
  intro x _
  split <;> split <;> omega

theorem constant (d k : Nat) : mass d (fun _ => k) = 2^d*k := by
  induction d generalizing k with
  | zero => simp [mass]
  | succ d ih =>
    rw [mass,ih,Nat.pow_succ,Nat.mul_assoc, Nat.two_mul]

theorem smaller {f g : Word → Nat} (d : Nat) (H : ∀ x : Word, x.length=d → f x≤g x)
    (B : f (List.replicate d false)<g (List.replicate d false)) : mass d f < mass d g := by
  induction d generalizing f g with
  | zero => exact B
  | succ d ih =>
    rw [mass,mass]
    apply ih
    · intro x L
      exact Nat.add_le_add (H _ (by simp [L])) (H _ (by simp [L]))
    · exact Nat.add_lt_add_of_lt_of_le (by simpa only [List.replicate_succ] using B)
        (H _ (by simp))

theorem all_seats (d q : Nat) : 2^d ≤ seats d q ↔ d≤q := by
  have A := constant d 1
  rw [Nat.mul_one] at A
  constructor
  · intro h
    apply Decidable.byContradiction
    intro ne
    have z : wt (List.replicate d false) = 0 := by
      clear h ne A
      induction d with
      | zero => rfl
      | succ d ih => rw [List.replicate_succ,wt,ih]
    have t : seats d q < 2^d := by
      rw [←A]
      apply smaller
      · intros;unfold light;split <;> decide
      · unfold light low
        rw [z]
        split <;> omega
    omega
  · intro h
    have U (x : Word) : wt x ≤ x.length := by
      induction x with
      | nil => exact Nat.le_refl _
      | cons a x ih => cases a <;> simp only [wt,List.length_cons] <;> omega
    rw [←A]
    apply Nat.le_of_eq
    apply mass_ext
    intro x L
    apply Eq.symm
    apply active
    have := U x
    unfold layer low
    omega

end Lamps
