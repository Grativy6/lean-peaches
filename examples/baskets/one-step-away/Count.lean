import Radius
namespace OneStep
open RunNames Retired CompleteTable Keep Roof QuietLine

def times (a b : Nat) := a*b
def lead (b : Bool) (s : Seen) : Seen
  | 0 => b
  | i+1 => s i
def tail (s : Seen) : Seen := fun i => s (i+1)
def mass : Nat → Rule → Nat
  | 0,f => f empty
  | n+1,f => mass n (fun x => f (lead false x)) + mass n (fun x => f (lead true x))
def volume : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | n+1,k+1 => volume n (k+1) + volume n k
def ball (n k : Nat) (x y : Seen) := if Dist n x y ≤ k then 1 else 0
def score (n k : Nat) : Frame → Rule
  | [],_ => 0
  | x::xs,s => ball n k x s + score n k xs s
def load (n : Nat) (r : Frame) (k : Nat) := score n k (empty :: r)
def stableOn (n : Nat) (f : Rule) :=
  ∀ x y, (∀ i, i < n → x i = y i) → f x = f y

def MassLaw : Prop :=
allN (fun n => allFrame (fun r => allN (fun k =>
  eqN (mass n (load n r k)) (times (successor (size r)) (volume n k)))))

def BoundLaw : Prop :=
allN (fun n => allFrame (fun r => allN (fun k =>
  implies (Covers n r k) (leN (power n) (times (successor (size r)) (volume n k))))))

def TightLaw : Prop :=
allN (fun n => allFrame (fun r => allN (fun k =>
  implies (eqN (power n) (times (successor (size r)) (volume n k)))
    (iffP (Covers n r k) (allSeen (fun x => eqN (load n r k x) one))))))

def BallLaw : Prop :=
allN (fun n => eqN (volume n one) (successor n))

def FloorLaw : Prop :=
allN (fun n => allN (fun m => implies (Tailored n m zero zero one)
  (leN (power n) (times (successor m) (successor n)))))

theorem gap_lead (n : Nat) (x : Seen) (b : Bool) (s : Seen) :
    gap (n+1) x (lead b s) = gap n (tail x) s + (if x 0 && !b then 1 else 0) ∧
    gap (n+1) (lead b s) x = gap n s (tail x) + (if b && !x 0 then 1 else 0) := by
  unfold gap
  induction n with
  | zero => simp [count,lead]
  | succ n ih =>
    rw [count,ih.1,count,count,ih.2,count]
    constructor <;> exact Nat.add_right_comm _ _ _

theorem dist_lead (n : Nat) (x : Seen) (b : Bool) (s : Seen) :
    Dist (n+1) x (lead b s) = Dist n (tail x) s + (if x 0 = b then 0 else 1) := by
  obtain ⟨u,v⟩ := gap_lead n x b s
  unfold Dist addN
  rw [u,v]
  cases x 0 <;> cases b <;> simp <;> omega

theorem mass_add (n : Nat) (f g : Rule) :
    mass n (fun s => f s + g s) = mass n f + mass n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [mass,mass,mass,ih _ (fun x => g (lead false x)),ih _ (fun x => g (lead true x))]
    omega

theorem constant_mass (n k : Nat) : mass n (fun _ => k) = power n * k := by
  unfold power
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,ih,Nat.pow_succ]
    rw [Nat.mul_comm (2^n) 2,Nat.mul_assoc];omega

theorem mass_ge {n : Nat} {f g : Rule} (h : ∀ x, f x ≤ g x) : mass n f ≤ mass n g := by
  induction n generalizing f g with
  | zero => exact h empty
  | succ n ih => exact Nat.add_le_add (ih (fun s => h (lead false s))) (ih (fun s => h (lead true s)))

theorem one_mass (n : Nat) (k : Nat) (x : Seen) : mass n (ball n k x) = volume n k := by
  induction n generalizing k x with
  | zero => simp [volume,mass,ball,Dist,addN,gap,count]
  | succ n ih =>
    have split (b : Bool) : (fun s => ball (n+1) k x (lead b s)) =
        if x 0 = b then ball n k (tail x) else
          match k with
          | 0 => fun _ => 0
          | l+1 => ball n l (tail x) := by
      funext s
      unfold ball
      rw [dist_lead]
      by_cases e : x 0 = b
      · simp [e]
      · cases k <;> simp [e]
    have base : volume n 0 = 1 := by cases n <;> rfl
    rw [mass, split false, split true]
    cases x 0 <;> cases k <;> simp [ih,volume,base,constant_mass,Nat.add_comm]

theorem score_mass (n k : Nat) (r : Frame) : mass n (score n k r) = r.length * volume n k := by
  induction r with
  | nil =>
    change mass n (fun _ => 0) = _
    simp [constant_mass]
  | cons x xs ih =>
    change mass n (fun s => ball n k x s + score n k xs s) = _
    rw [mass_add,one_mass,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem mass_law : MassLaw := fun n r k => score_mass n k (empty::r)

theorem score_pos (n k : Nat) (s : Seen) (r : Frame) :
    1 ≤ score n k r s ↔ ∃ x ∈ r, Dist n x s ≤ k := by
  induction r with
  | nil => simp [score]
  | cons x xs ih =>
    rw [score]
    by_cases e : Dist n x s ≤ k
    · simp [ball,e]
    · simp [ball,e,ih]

theorem near_iff (n k : Nat) (r : Frame) (s : Seen) :
    Near n r s k ↔ 1 ≤ load n r k s := (score_pos n k s (empty::r)).symm

theorem bound_law : BoundLaw := by
  intro n r k h
  have low := mass_ge (n:=n) (f:=fun _ => 1) (g:=load n r k)
    (fun s => (near_iff n k r s).mp (h s))
  rw [constant_mass,Nat.mul_one,show mass n (load n r k) = _ from mass_law n r k] at low
  exact low

theorem stable_score (n k : Nat) (r : Frame) : stableOn n (score n k r) := by
  intro x y same
  have e (s : Seen) : Dist n s x = Dist n s y := by
    unfold Dist addN gap
    induction n with
    | zero => rfl
    | succ n ih =>
      specialize ih (fun i m => same i (Nat.lt_succ_of_lt m))
      rw [count,count,count,count]
      rw [same n (Nat.lt_succ_self n)]
      omega
  induction r with
  | nil => rfl
  | cons a l ih => rw [score,score,ih,ball,ball,e]

theorem stable_side {n : Nat} {f : Rule} (stable : stableOn (n+1) f) (b : Bool) :
    stableOn n (fun z => f (lead b z)) := by
  intro x y h
  apply stable
  intro i m
  cases i with
  | zero => rfl
  | succ j => exact h _ (Nat.lt_of_succ_lt_succ m)

theorem every_one (n : Nat) (f : Rule) (stable : stableOn n f) (each : ∀ s, 1 ≤ f s)
    (equal : mass n f = power n) (s : Seen) : f s = 1 := by
  induction n generalizing f s with
  | zero =>
    have z := stable s empty (fun _ h => (Nat.not_lt_zero _ h).elim)
    exact z.trans equal
  | succ n ih =>
    have bottom (b : Bool) : power n ≤ mass n (fun x => f (lead b x)) := by
      have t := mass_ge (n:=n) (f:=fun _ => 1) (g:=fun x => f (lead b x)) (fun x => each _)
      simpa [constant_mass] using t
    have v (b : Bool) : mass n (fun x => f (lead b x)) = power n := by
      have a := bottom true
      have c := bottom false
      rw [mass] at equal
      unfold power at *
      rw [Nat.pow_succ] at equal
      cases b <;> omega
    have eq : f s = f (lead (s 0) (tail s)) := by
      apply stable
      rintro (_|i) _
      · rfl
      · rfl
    exact eq.trans (ih _ (stable_side stable (s 0)) (fun _ => each _) (v (s 0)) (tail s))

theorem tight_law : TightLaw := by
  intro n r k eq
  constructor
  · intro h s
    have each : ∀ z, 1 ≤ load n r k z := fun z => (near_iff _ _ _ _).mp (h z)
    exact every_one n _ (stable_score n k (empty::r)) each
      (Eq.trans (mass_law n r k) (Eq.symm eq)) s
  · exact fun h s => (near_iff _ _ _ _).mpr (Nat.le_of_eq (Eq.symm (h s)))

theorem ball_law : BallLaw := by
  intro n
  change volume n 1 = n+1
  induction n with
  | zero => rfl
  | succ n ih =>
    have z : volume n 0 = 1 := by cases n <;> rfl
    rw [volume,ih,z]

theorem floor_law : FloorLaw := by
  intro n m h
  obtain ⟨r,len,ok⟩ := (order_law n m 0 0 1).mp h
  have w : Covers n r 1 := (uniform_law n r 0 0 1).mp ok
  have low : power n ≤ (r.length+1) * volume n 1 := bound_law n r 1 w
  rw [show volume n 1 = n+1 from ball_law n] at low
  exact Nat.le_trans low (Nat.mul_le_mul_right _ (Nat.succ_le_succ len))
end OneStep
