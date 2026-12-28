import Roof
import Faces

namespace OneStep
open RunNames Retired CompleteTable Keep Roof QuietLine

abbrev Frame := List Seen
def size (r : Frame) := r.length
def someFrame (p : Frame → Prop) := ∃ r, p r
def allFrame (p : Frame → Prop) := ∀ r, p r
def center (r : Frame) (x : Seen) := x ∈ empty :: r
def writeRows (r : Frame) (a : Rule) : Ledger := r.map (fun x => (x,a x))

def Near : Nat → Frame → Seen → Nat → Prop :=
fun n r s k => someSeen (fun x => both (center r x) (leN (Dist n x s) k))

def Covers : Nat → Frame → Nat → Prop :=
fun n r k => allSeen (fun s => Near n r s k)

def Works : Nat → Frame → Nat → Nat → Nat → Prop :=
fun n r p q w => allRule (fun a => implies (Allowed n a)
  (CanPause n (writeRows r a) p q w))

def FixedSize : Nat → Nat → Nat → Nat → Nat → Prop :=
fun n m p q w => someFrame (fun r =>
  both (leN (size r) m) (Works n r p q w))

def Tailored : Nat → Nat → Nat → Nat → Nat → Prop :=
fun n m p q w => allRule (fun a => implies (Allowed n a)
  (someFrame (fun r => both (leN (size r) m) (CanPause n (writeRows r a) p q w))))

def PointLaw : Prop :=
allN (fun n => allFrame (fun r => allSeen (fun s => allN (fun k =>
  iffP (Near n r s k) (allRule (fun a => implies (Allowed n a)
    (leN (Width n (writeRows r a) s) k)))))))

def BalancedLaw : Prop :=
allN (fun n => allFrame (fun r => allSeen (fun s => allN (fun k =>
  iffP (Near n r s k) (leN (Width n (writeRows r (HalfRule n)) s) k)))))

def DistanceLaw : Prop :=
allN (fun n => allFrame (fun r => allSeen (fun s =>
  someSeen (fun x => both (center r x)
    (both (eqN (Dist n x s) (Width n (writeRows r (HalfRule n)) s))
       (allSeen (fun y => implies (center r y) (leN (Dist n x s) (Dist n y s)))))))))

def WorstLaw : Prop :=
allN (fun n => allFrame (fun r => allSeen (fun s => allRule (fun a =>
  implies (Allowed n a) (leN (Width n (writeRows r a) s)
     (Width n (writeRows r (HalfRule n)) s))))))

def UniformLaw : Prop :=
allN (fun n => allFrame (fun r => allN (fun p => allN (fun q => allN (fun w =>
  iffP (Works n r p q w) (Covers n r (addN (addN p q) w)))))))

def OrderLaw : Prop :=
allN (fun n => allN (fun m => allN (fun p => allN (fun q => allN (fun w =>
  iffP (Tailored n m p q w) (FixedSize n m p q w))))))

theorem wrote {n : Nat} {a : Rule} (ha : Allowed n a) (r : Frame) :
    Completion n (writeRows r a) a := by
  refine ⟨?_,ha⟩
  intro x u mem
  obtain ⟨y,_,e⟩ := List.mem_map.mp mem
  cases e
  rfl

theorem position {r : Frame} {a : Rule} {x : Seen} {u : Nat}
    (h : Source (writeRows r a) x u) : center r x := by
  rcases List.mem_cons.mp h with eq|mem
  · cases eq
    exact List.mem_cons_self
  · obtain ⟨_,m,e⟩ := List.mem_map.mp mem
    cases e
    exact List.mem_cons_of_mem _ m

theorem fromCenter {n : Nat} {a : Rule} (ha : Allowed n a) (s : Seen)
    {r : Frame} {x : Seen} (m : center r x) :
    Width n (writeRows r a) s ≤ Dist n x s := by
  obtain ⟨u,row⟩ : ∃ u, Source (writeRows r a) x u := by
    rcases List.mem_cons.mp m with e|hit
    · subst x; exact ⟨_,List.mem_cons_self⟩
    · exact ⟨a x,List.mem_cons_of_mem _ (List.mem_map_of_mem hit)⟩
  obtain ⟨_,lo,hi⟩ := anchors (n:=n) ⟨_,wrote ha r⟩ row row s
  unfold Width Dist subN addN
  omega

theorem balance_identity (n : Nat) (x s : Seen) :
    count n x + gap n s x = count n s + gap n x s := by
  unfold gap
  induction n with
  | zero => rfl
  | succ n h =>
    rw [count,count,count,count]
    cases a : x n <;> cases b : s n <;> simp [a,b] at * <;> omega

-- Two different rows attaining the bounds cannot improve on the nearest
-- row of a floor-half table. Rounding costs less than a whole step.
theorem closeOne (n : Nat) (r : Frame) (s : Seen) :
    Near n r s (Width n (writeRows r (HalfRule n)) s) := by
  have c := wrote (ceiling_law n).1 r
  obtain ⟨x,u,y,v,r1,r2,lo,hi,_⟩ := witness_law n _ ⟨_,c⟩ s
  have a : count n x / 2 = u := source_value c r1
  have b : count n y / 2 = v := source_value c r2
  have m := balance_identity n x s
  have k := balance_identity n y s
  unfold eqN addN at lo hi
  by_cases smaller : Dist n x s ≤ Dist n y s
  · refine ⟨x,position r1,?_⟩
    unfold Dist addN at smaller
    unfold leN Width Dist addN subN
    omega
  · refine ⟨y,position r2,?_⟩
    unfold Dist addN at smaller
    unfold leN Width Dist addN subN
    omega

theorem balanced_law : BalancedLaw := by
  intro n r s k
  constructor
  · rintro ⟨_,mem,lim⟩
    exact Nat.le_trans (fromCenter (ceiling_law n).1 s mem) lim
  · intro h
    obtain ⟨x,m,d⟩ := closeOne n r s
    exact ⟨x,m,Nat.le_trans d h⟩

theorem distance_law : DistanceLaw := by
  intro n r s
  obtain ⟨x,m,d⟩ := closeOne n r s
  have bound := @fromCenter n _ (ceiling_law n).1 s r
  exact ⟨x,m,Nat.le_antisymm d (bound m),fun _ y => Nat.le_trans d (bound y)⟩

theorem worst_law : WorstLaw := by
  intro n r s a h
  obtain ⟨_,m,u⟩ := closeOne n r s
  exact Nat.le_trans (fromCenter h s m) u

theorem point_law : PointLaw := by
  intro n r s k
  constructor
  · rintro ⟨x,m,u⟩ a ok
    exact Nat.le_trans (fromCenter ok s m) u
  · intro h
    exact (balanced_law n r s k).mpr (h _ (ceiling_law n).1)

theorem uniform_law : UniformLaw := by
  intro n r p q w
  constructor
  · intro h s
    apply (point_law n r s _).mpr
    intro a ok
    exact (trade_law n _ ⟨_,wrote ok r⟩ p q w).mp (h a ok) s
  · intro h a ok
    apply (trade_law n _ ⟨_,wrote ok r⟩ p q w).mpr
    exact fun s => (point_law n r s _).mp (h s) a ok

theorem order_law : OrderLaw := by
  intro n m p q w
  constructor
  · intro tailored
    have ok := (ceiling_law n).1
    obtain ⟨r,len,c⟩ := tailored _ ok
    refine ⟨r,len,(uniform_law n r p q w).mpr ?_⟩
    intro s
    exact (balanced_law n r s _).mpr ((trade_law n _ ⟨_,wrote ok r⟩ p q w).mp c s)
  · rintro ⟨r,len,fit⟩ a ok
    exact ⟨r,len,fit a ok⟩

end OneStep
