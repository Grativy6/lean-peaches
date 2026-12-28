import TwoTurns
namespace Warning
open FirstOffer

-- The newest ID contributes one choice among n. Store a bit only
-- for each other ID. Words and the ranges below are little-endian.
def digit (v : Nat) : Nat → Bool
  | 0 => decide (v%2=1)
  | j+1 => digit (v/2) j
def bits : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | k+1,f => (if f 0 then 1 else 0) + 2*bits k (fun j => f (j+1))

theorem size_bits (n : Nat) (f : Nat → Bool) : bits n f < 2^n := by
  induction n generalizing f with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (fun j => f (j+1))
    rw [bits,Nat.pow_succ]
    split <;> omega

theorem bit_eq (n : Nat) (f : Nat → Bool) (j : Nat) (hj : j<n) :
    digit (bits n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    rw [bits]
    cases j with
    | zero =>
      rw [digit]
      cases h : f 0 <;> simp <;> omega
    | succ j =>
      rw [digit,show ((if f 0 then 1 else 0) + 2*bits n (fun u => f (u+1)))/2 =
          bits n (fun u => f (u+1)) by split <;> omega]
      exact ih _ _ (by omega)

theorem word_eq (n v : Nat) (f : Nat → Bool) (small : v<2^n)
    (h : ∀ j, j<n → f j=digit v j) : bits n f=v := by
  induction n generalizing v f with
  | zero => simp [bits] at *;omega
  | succ n ih =>
    rw [Nat.pow_succ] at small
    have tail := ih (v/2) (fun j => f (j+1)) (by omega)
        (fun j hj => h (j+1) (by omega))
    rw [bits,tail,h 0 (by omega),digit]
    split <;> simp_all <;> omega

theorem bits_same (n : Nat) (f g : Nat → Bool) (h : ∀ i, i<n → f i=g i) :
    bits n f=bits n g :=
  word_eq n _ _ (size_bits n g) fun i hi => (h i hi).trans (bit_eq _ _ _ hi).symm

def B (n : Nat) := 2^(n-1)
def price (n : Nat) := 1+B n*n
def expandID (i j : Nat) := if j<i then j else j+1
def place (i j : Nat) := if j<i then j else j-1
def flags (h : List Nat) (i j : Nat) := decide (expandID i j ∈ h)
def encode (n : Nat) : List Nat → Nat
  | [] => 0
  | i::t => B n*i + bits (n-1) (flags (i::t) i) + 1
def earlier (n i v : Nat) :=
  (List.range n).filter (fun j => decide (j≠i) && digit v (place i j))
def decode (n : Nat) : Nat → List Nat
  | 0 => []
  | x+1 => (x/B n)::earlier n (x/B n) (x%B n)

theorem positive (n : Nat) : 0<B n := Nat.pow_pos (by decide)
theorem move {n i j : Nat} (hi : i<n) (hj : j<n-1) :
    expandID i j<n ∧ expandID i j≠i ∧ place i (expandID i j)=j := by
  unfold place expandID
  split <;> first | omega | split <;> omega
theorem back {n i j : Nat} (hi : i<n) (hj : j<n) (ne : j≠i) :
    place i j<n-1 ∧ expandID i (place i j)=j := by
  unfold place expandID
  split <;> first | omega | split <;> omega
theorem membership (n i v j : Nat) :
    j∈earlier n i v ↔ j<n ∧ j≠i ∧ digit v (place i j)=true := by
  simp [earlier]

theorem fits_code (n : Nat) {h : List Nat} (vh : valid n h) : encode n h < price n := by
  cases h with
  | nil => simp [encode,price];omega
  | cons i t =>
    have m := Nat.mul_le_mul_left (B n) (show i+1 ≤ n from vh i (by simp))
    rw [Nat.mul_succ] at m
    have s : bits (n-1) (flags (i::t) i)<B n := size_bits _ _
    rw [encode,price];omega

theorem word_valid (n q : Nat) (h : q<price n) :
    valid n (decode n q) ∧ allowed (decode n q) := by
  cases q with
  | zero => exact ⟨by simp [decode,valid],trivial⟩
  | succ x =>
    rw [price] at h
    have hi := Nat.div_lt_of_lt_mul (show x<B n*n by omega)
    rw [decode]
    constructor
    · exact valid_cons hi fun i mem => ((membership _ _ _ _).mp mem).1
    · have unique : (earlier n (x/B n) (x%B n)).Nodup :=
        List.Pairwise.filter _ List.nodup_range
      have simple : ∀ l : List Nat, l.Nodup → allowed l := by
        intro l
        induction l with
        | nil => exact fun _ => trivial
        | cons y ys ih =>
          intro nodup
          obtain ⟨u,v⟩ := List.nodup_cons.mp nodup
          exact ⟨Or.inl u,ih v⟩
      exact ⟨Or.inl (fun e => ((membership _ _ _ _).mp e).2.1 rfl),simple _ unique⟩

theorem decode_code (n : Nat) {h : List Nat} (validH : valid n h) :
    same n (decode n (encode n h)) h := by
  cases h with
  | nil => exact ⟨rfl,fun _ _ => Iff.rfl⟩
  | cons i t =>
    have hi := validH i (by simp)
    have small : bits (n-1) (flags (i::t) i)<B n := size_bits _ _
    rw [encode,decode,Nat.mul_add_mod,Nat.mod_eq_of_lt small,Nat.mul_add_div (positive n),
        Nat.div_eq_of_lt small,Nat.add_zero]
    refine ⟨rfl,?_⟩
    intro j hj
    by_cases eq : j=i
    · simp [eq]
    · obtain ⟨short,inv⟩ := back hi hj eq
      rw [List.mem_cons,membership,bit_eq _ _ _ short]
      simp [flags,inv,eq,hj]

theorem code_decode (n q : Nat) (h : q<price n) : encode n (decode n q)=q := by
  cases q with
  | zero => rfl
  | succ x =>
    rw [price] at h
    have hi := Nat.div_lt_of_lt_mul (show x<B n*n by omega)
    let i:=x/B n
    let v:=x%B n
    have b : bits (n-1) (flags (i::earlier n i v) i)=v := by
      apply word_eq _ _ _ (Nat.mod_lt _ (positive n))
      intro j hj
      obtain ⟨lt,ne,inv⟩ := move hi hj
      change place i (expandID i j)=j at inv
      unfold flags
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,List.mem_cons,membership,inv]
      simp [i,v,ne,lt];rfl
    rw [decode,encode,b,Nat.div_add_mod]

theorem same_code (n : Nat) {h g : List Nat} (vh : valid n h)
    (e : same n h g) : encode n h=encode n g := by
  cases h with
  | nil => cases g <;> simp_all [same,encode]
  | cons i t =>
    cases g with
    | nil => simp [same] at e
    | cons j v =>
      have eq : i=j := Option.some.inj e.1
      subst j
      rw [encode,encode]
      have m : bits (n-1) (flags (i::t) i)=bits (n-1) (flags (i::v) i) := by
        apply bits_same
        intro k hk
        have u := e.2 (expandID i k) (move (vh i (by simp)) hk).1
        exact decide_eq_decide.mpr u
      rw [m]
end Warning
