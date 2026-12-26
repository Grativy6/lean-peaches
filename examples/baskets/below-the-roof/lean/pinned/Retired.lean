import RunNames

/-! One old entitlement is permanently retired per identified receipt.
    Desks may see arbitrary subsets. Each value is an absolute ceiling. -/
namespace Retired
open RunNames
abbrev Seen := Nat → Bool
abbrev Rule := Seen → Nat
def allSeen (p : Seen → Prop) := ∀ x,p x
def allRule (p : Rule → Prop) := ∀ f,p f
def someRule (p : Rule → Prop) := ∃ f,p f
def empty : Seen := fun _ => false
def subN (x y : Nat) := x-y
def least (x y : Nat) := min x y
def someSeen (p : Seen → Prop) := ∃ x,p x
def count : Nat → Seen → Nat
  | 0,_ => 0
  | n+1,x => count n x + (if x n then 1 else 0)
def singleton (k : Nat) : Seen := fun i => decide (i=k)
def firstTwo : Seen := fun i => decide (i < 2)

def Part : Nat → Seen → Seen → Prop :=
fun n x y => allN (fun i => implies (ltN i n) (implies (eqB (x i) lit) (eqB (y i) lit)))

def Join : Seen → Seen → Seen :=
fun x y i => orB (x i) (y i)

def Meet : Seen → Seen → Seen :=
fun x y i => andB (x i) (y i)

def Exact : Nat → Rule → Rule → Prop :=
fun n a b => allSeen (fun s => eqN (addN (a s) (b s)) (count n s))

def Safe : Nat → Rule → Rule → Prop :=
fun n a b => allSeen (fun s => allSeen (fun x => allSeen (fun y =>
  implies (Part n x s) (implies (Part n y s) (leN (addN (a x) (b y)) (count n s))))))

def Up : Nat → Rule → Prop :=
fun n a => allSeen (fun x => allSeen (fun s => implies (Part n x s) (leN (a x) (a s))))

def Ready : Nat → Rule → Rule → Prop :=
fun n a b => both (Exact n a b) (Safe n a b)

def UnitBound : Nat → Rule → Prop :=
fun n a => allSeen (fun x => allSeen (fun s => implies (Part n x s)
  (both (leN (a x) (a s)) (leN (addN (a s) (count n x)) (addN (a x) (count n s))))))

def Other : Nat → Rule → Rule :=
fun n a x => subN (count n x) (a x)

def Named : Nat → Seen → Rule :=
fun n owners x => count n (Meet owners x)

def Reserve : Nat → Nat → Rule :=
fun n limit x => least limit (count n x)

def Bad : Nat → Rule :=
fun n x => choose (sameN (count n x) one) one zero

def ValidLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun b => implies (Exact n a b)
  (iffP (Safe n a b) (both (Up n a) (Up n b))))))

def ExtensionLaw : Prop :=
allN (fun n => allRule (fun a =>
  iffP (someRule (fun b => Ready n a b))
    (both (eqN (a empty) zero) (UnitBound n a))))

def OtherLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun b =>
  implies (Ready n a b) (allSeen (fun x => eqN (b x) (Other n a x))))))

def BoundsLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun b => implies (Ready n a b)
  (allSeen (fun x => allSeen (fun y => both
    (leN (count n (Meet x y)) (addN (a x) (b y)))
    (leN (addN (a x) (b y)) (count n (Join x y)))))))))

def NamedLaw : Prop :=
allN (fun n => allSeen (fun owners =>
  Ready n (Named n owners) (Other n (Named n owners))))

def ExtremesLaw : Prop :=
allN (fun n => allSeen (fun x => allSeen (fun y =>
  both (eqN (addN (Named n (fun i => notB (x i)) x) (Other n (Named n (fun i => notB (x i))) y))
             (count n (Meet x y)))
       (eqN (addN (Named n x x) (Other n (Named n x) y)) (count n (Join x y))))))

def ReserveLaw : Prop :=
allN (fun n => allN (fun limit =>
  Ready n (Reserve n limit) (Other n (Reserve n limit))))

def FlexibleLaw : Prop :=
deny (someSeen (fun owners =>
  allSeen (fun x => eqN (Reserve two one x) (Named two owners x))))

def CounterLaw : Prop :=
both (Exact two (Bad two) (Other two (Bad two)))
     (deny (Safe two (Bad two) (Other two (Bad two))))

private theorem sub_self (n : Nat) (x : Seen) : Part n x x := fun _ _ h => h

private theorem blank (n : Nat) : count n empty=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,ih];rfl

private theorem bottom (n : Nat) (x : Seen) : Part n empty x := by
  intro _ _ h
  cases h

private theorem less {n : Nat} {x y : Seen} (h : Part n x y) : count n x ≤ count n y := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have v := ih (fun i hi => h _ (Nat.lt_succ_of_lt hi))
    have u := h n (Nat.lt_succ_self _)
    rw [count,count]
    cases e : x n
    · simp
      omega
    · have s : y n = true := u e
      simp [s,v]

theorem valid_law : ValidLaw := by
  intro n a b agree
  constructor
  · intro safe
    constructor
    · intro x s h
      have u : a x+b s≤count n s := safe s x s h (sub_self _ _)
      have t : a s+b s=count n s := agree s
      unfold leN
      omega
    · intro x s h
      have u : a s+b x≤count n s := safe s s x (sub_self _ _) h
      have t : a s+b s=count n s := agree s
      unfold leN
      omega
  · rintro ⟨f,g⟩ s x y hx hy
    exact Nat.le_trans (Nat.add_le_add (f x s hx) (g y s hy)) (Nat.le_of_eq (agree s))

private theorem companion {n : Nat} {a : Rule}
    (z : a empty = zero) (u : UnitBound n a) : Ready n a (Other n a) := by
  have small (x : Seen) : a x ≤ count n x := by
    have e := (u empty x (bottom _ _)).2
    unfold leN addN at e
    rw [blank,z] at e
    exact (show a x ≤ count n x by simpa [zero] using e)
  have full : Exact n a (Other n a) := by
    intro x
    exact Nat.add_sub_of_le (small x)
  refine ⟨full,(valid_law _ _ _ full).mpr ⟨fun _ _ h => (u _ _ h).1,?_⟩⟩
  intro x s h
  have e := (u x s h).2
  unfold leN addN at e
  unfold leN Other subN
  omega

theorem extension_law : ExtensionLaw := by
  intro n a
  constructor
  · rintro ⟨b,h,s⟩
    obtain ⟨u,v⟩ := (valid_law _ _ _ h).mp s
    constructor
    · have e : a empty+b empty = count n empty := h empty
      rw [blank] at e
      change a empty=0
      omega
    · intro x y part
      have f : a x + b x = count n x := h x
      have g : a y + b y = count n y := h y
      have t : b x≤b y := v x y part
      exact ⟨u x y part,by unfold leN addN;omega⟩
  · exact fun h => ⟨_,companion h.1 h.2⟩

theorem other_law : OtherLaw := by
  intro n a b h x
  have e : a x+b x = count n x := h.1 x
  unfold eqN Other subN
  omega

theorem bounds_law : BoundsLaw := by
  intro n a b ready x y
  obtain ⟨u,v⟩ := (valid_law n a b ready.1).mp ready.2
  constructor
  · have left : Part n (Meet x y) x := fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1
    have right : Part n (Meet x y) y := fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).2
    exact Nat.le_trans (Nat.le_of_eq (Eq.symm (ready.1 (Meet x y))))
      (Nat.add_le_add (u _ _ left) (v _ _ right))
  · have left : Part n x (Join x y) := fun _ _ h => (Bool.or_eq_true _ _).mpr (.inl h)
    have right : Part n y (Join x y) := fun _ _ h => (Bool.or_eq_true _ _).mpr (.inr h)
    exact ready.2 _ _ _ left right

private theorem by_owner (n : Nat) (x y : Seen) :
    Named n x y + Named n (fun i => notB (x i)) y = count n y := by
  unfold Named
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,count]
    cases e : x n <;> cases w : y n <;> simp [Meet,andB,notB,e,w] at * <;> omega

private theorem named_up (n : Nat) (owners : Seen) : Up n (Named n owners) := by
  intro a b sub
  apply less
  intro i hi h
  obtain ⟨u,v⟩ := (Bool.and_eq_true _ _).mp h
  exact (Bool.and_eq_true _ _).mpr ⟨u,sub i hi v⟩

theorem named_law : NamedLaw := by
  intro n own
  let p := Named n own
  let q := Named n (fun i => notB (own i))
  have h : Exact n p q := by_owner n own
  have u := (valid_law _ _ _ h).mpr ⟨named_up n _,named_up n _⟩
  have same (x : Seen) : q x=Other n p x := other_law n p q ⟨h,u⟩ x
  refine ⟨?_,?_⟩
  · intro x
    exact (congrArg (fun m => addN (p x) m) (same x).symm).trans (h x)
  · intro s x y a b
    exact Nat.le_trans (Nat.le_of_eq
      (congrArg (fun m => addN (p x) m) (same y).symm)) (u s x y a b)

private theorem union_count (n : Nat) (x y : Seen) :
    count n x + count n y = count n (Meet x y) + count n (Join x y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,count,count]
    cases e : x n <;> cases w : y n <;> simp [Meet,Join,orB,andB,e,w] at * <;> omega

private theorem identical (n : Nat) (x : Seen) : Named n x x = count n x := by
  unfold Named
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,ih]
    simp [Meet,andB]

theorem extremes_law : ExtremesLaw := by
  intro n x y
  have a := by_owner n x x
  have b := by_owner n x y
  have c := union_count n x y
  have l := identical n x
  have u := less (show Part n (Meet x y) y from fun _ _ h => ((Bool.and_eq_true _ _).mp h).2)
  have e : count n (Meet x y) = Named n x y := rfl
  unfold both eqN addN Other subN
  omega

theorem reserve_law : ReserveLaw := by
  intro n lim
  apply companion
  · unfold Reserve
    rw [blank]
    exact Nat.min_zero _
  · intro x y e
    have := less e
    unfold Reserve least leN addN both
    omega

theorem flexible_law : FlexibleLaw := by
  rintro ⟨own,h⟩
  have a := h (singleton 0)
  have b := h (singleton 1)
  have c := h firstTwo
  change (1:Nat) = count 2 (Meet own (singleton 0)) at a
  change (1:Nat) = count 2 (Meet own (singleton 1)) at b
  change (1:Nat) = count 2 (Meet own firstTwo) at c
  cases u : own 0 <;> cases v : own 1 <;>
    simp [Meet,firstTwo,singleton,count,andB,u,v] at a b c

theorem counter_law : CounterLaw := by
  have sum : Exact two (Bad two) (Other two (Bad two)) := by
    intro s
    apply Nat.add_sub_of_le
    unfold Bad
    by_cases h : count two s = one
    · simp [sameN,h,choose]
    · simp [sameN,h,choose,zero]
  refine ⟨sum,?_⟩
  intro safe
  have seen : Part two (singleton 0) firstTwo := by
    intro i hi _
    exact decide_eq_true hi
  have bad : 1 ≤ 0 := ((valid_law _ _ _ sum).mp safe).1 _ _ seen
  omega

end Retired
