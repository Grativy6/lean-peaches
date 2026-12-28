import Std
namespace Tally

def sum : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => sum n f + f n
def square (n : Nat) (f : Nat → Nat → Nat) := sum n fun i => sum n (f i)
def one (i x : Nat) := if i=x then 1 else 0

variable {m n : Nat} {f g : Nat → Nat}

theorem mono (p : ∀ i, i<n → f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => p _ (by omega)) (p n (by omega))

theorem same (p : ∀ i, i<n → f i = g i) : sum n f = sum n g :=
  Nat.le_antisymm (mono fun i h => Nat.le_of_eq (p i h))
    (mono fun i h => Nat.le_of_eq (p i h).symm)

theorem point (p : ∀ i, i<n → f i ≤ g i) (equal : sum n f=sum n g)
    (i : Nat) (hi : i<n) : f i=g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have old : ∀ j, j<n → f j≤g j := fun j hj => p j (by omega)
    have a := mono old
    have b := p n (by omega)
    rw [sum,sum] at equal
    by_cases e : i=n
    · subst i;omega
    · exact ih old (by omega) (by omega)

theorem add (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i+g i)=sum n f+sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,sum,sum];omega

theorem mul (n k : Nat) (f : Nat → Nat) :
    sum n (fun i => k*f i)=k * sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,sum,Nat.mul_add]

theorem constant (n k : Nat) : sum n (fun _ => k)=k*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,Nat.mul_succ]

theorem unit (i : Nat) (hi : i<n) : sum n (one i)=1 := by
  have general : ∀ r, sum r (one i) = if i<r then 1 else 0 := by
    intro r
    induction r with
    | zero => simp [sum]
    | succ r ih => rw [sum,ih];unfold one;split <;> split <;> split <;> omega
  rw [general];simp [hi]

theorem commute (n m : Nat) (a : Nat → Nat → Nat) :
    sum m (fun q => sum n (a q))=sum n (fun i => sum m fun q => a q i) := by
  induction m with
  | zero => simp [sum,constant]
  | succ m ih =>
    rw [sum,ih]
    exact (add n (fun i => sum m (fun q => a q i)) (a m)).symm

theorem transfer (n m : Nat) (a : Nat → Nat → Nat → Nat) :
    sum m (fun q => square n (a q))=square n (fun i j => sum m fun q => a q i j) := by
  unfold square
  rw [commute]
  exact same fun i _ => commute n m (fun q => a q i)

theorem sMono {a b : Nat → Nat → Nat} (p : ∀ i, i<n → ∀ j, j<n → a i j≤b i j) :
    square n a≤square n b := mono fun i hi => mono (p i hi)
theorem sPoint {a b : Nat → Nat → Nat} (p : ∀ i, i<n → ∀ j, j<n → a i j≤b i j)
    (e : square n a=square n b) :
    ∀ i, i<n → ∀ j, j<n → a i j=b i j := by
  intro i hi j hj
  exact point (p i hi) (point (f:=fun i => sum n (a i)) (g:=fun i => sum n (b i))
    (fun i hi => mono (p i hi)) e i hi) j hj

def pair (f : Nat → Nat) (i j : Nat) := if i=j then 0 else f i * f j
theorem pairs (f : Nat → Nat) (binary : ∀ i, i<n → f i≤1) :
    square n (pair f) + sum n f=sum n f * sum n f := by
  have row : ∀ i, i<n → sum n (pair f i) + f i = f i * sum n f := by
    intro i hi
    have e : sum n (fun j => pair f i j + f i * one i j)=sum n (fun j => f i*f j) := by
      apply same
      intro j hj
      by_cases eq : i=j
      · subst j
        have u := binary i hi
        have : f i=0 ∨ f i=1 := by omega
        rcases this with k|k <;> simp [pair,one,k]
      · simp [pair,one,eq]
    rw [add,mul,unit i hi,Nat.mul_one,mul] at e
    exact e
  have e := same row
  rw [add] at e
  have v : sum n (fun i => f i*sum n f)=sum n f*sum n f := by
    have u := same (n:=n) (f:=fun i => f i*sum n f) (g:=fun i => sum n f*f i)
      (by intro i _;rw [Nat.mul_comm])
    rw [u,mul]
  exact e.trans v

theorem offCost (n k : Nat) :
    square n (fun i j => if i=j then 6 else k) = 6*n + k*(n*(n-1)) := by
  have row : ∀ i, i<n → sum n (fun j => if i=j then 6 else k)=6+k*(n-1) := by
    intro i hi
    have aux := same (n:=n) (f:=fun j => (if i=j then 6 else k) + k*one i j)
      (g:=fun j => k+6*one i j) (by intro j _;unfold one;split <;> simp [Nat.add_comm])
    rw [add,add,mul,mul,unit _ hi,constant,Nat.mul_one,Nat.mul_one] at aux
    have : k*n=k*(n-1)+k := by rw [←Nat.mul_succ,show (n-1).succ=n by omega]
    omega
  unfold square
  rw [same row,constant,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (n-1)]
end Tally
