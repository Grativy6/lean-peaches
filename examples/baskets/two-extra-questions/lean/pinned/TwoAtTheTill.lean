import CallSheet

/-! What can be ruled out about one or two named replies from a total alone? -/
namespace TwoAtTheTill
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet

def seven : Nat := 7
def nine : Nat := 9
def upTo (n : Nat) (p : Nat → Bool) := (List.range (n+1)).all p
def ladder : Nat → Row
  | 0 => []
  | n+1 => (n+1)::ladder n
def visible (a p : Nat) : Row → Bool
  | [] => true
  | z::s => if a=s.length+1 then decide (z=p) else visible a p s
def free (a b : Nat) : Nat → Nat → Bool
  | 0,x => decide (x=0)
  | n+1,x =>
    if a=n+1 ∨ b=n+1 then free a b n x
    else free a b n x || (decide (n+1≤x) && free a b n (x-(n+1)))
def listEq (s t : History) := s=t
def singleton (s : Row) : History := [s]

def OpenSlot : Nat → Nat → Nat → Nat → Prop :=
fun k a b x => eqB (free a b k x) lit

def Tick : Nat → Nat → Nat :=
fun a p => choose (sameN p zero) zero a

def Deposit : Nat → Nat → Nat → Nat :=
fun k a p => choose (atLeast k a) (Tick a p) zero

def Paid : Nat → Nat → Nat → Nat → Nat → Nat :=
fun k a b p q => addN (Deposit k a p) (Deposit k b q)

def Mark : Nat → Nat → Nat → Nat → Row → Bool :=
fun a b p q s => andB (visible a p s) (visible b q s)

def RowOK : Nat → Nat → Row → Prop :=
fun k x s => both (inRoll s (history k)) (eqN (assess (ladder k) s) (addN (triangle k) x))

def Witness : Nat → Nat → Nat → Nat → Nat → Nat → Row → Prop :=
fun k a b p q x s => both (RowOK k x s) (eqB (Mark a b p q s) lit)

def Extends : Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun k a b p q x => someRow (Witness k a b p q x)

def Remainder : Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun k a b p q x => someN (fun y =>
   both (OpenSlot k a b y) (eqN x (addN (Paid k a b p q) y)))

def Slot : Nat → Nat → Prop :=
fun k a => both (ltN zero a) (leN a k)

def Names : Nat → Nat → Nat → Prop :=
fun k a b => both (ltN zero a) (both (ltN a b) (leN b k))

def OneOpen : Nat → Nat → Prop :=
fun k x => allN (fun a => implies (Slot k a)
   (allN (fun p => implies (leN p one) (Extends k a zero p zero x))))

def TwoOpen : Nat → Nat → Prop :=
fun k x => allN (fun a => allN (fun b => implies (Names k a b)
  (allN (fun p => allN (fun q => implies (leN p one)
     (implies (leN q one) (Extends k a b p q x)))))))

def Reserve : Nat → Nat :=
fun k => minus (times two k) one

def SingleRange : Nat → Nat → Prop :=
fun k x => both (leN k x)
  (both (leN x (triangle (minus k one))) (implies (eqN k four) (eqN x five)))

def DoubleRange : Nat → Nat → Prop :=
fun k x => both (leN (Reserve k) x) (leN x (triangle (minus k two)))

def SingleTest : Nat → Nat → Bool :=
fun k x => andB (atLeast x k)
  (andB (atLeast (triangle (minus k one)) x) (orB (notB (sameN k four)) (sameN x five)))

def DoubleTest : Nat → Nat → Bool :=
fun k x => andB (atLeast x (Reserve k)) (atLeast (triangle (minus k two)) x)

def Room : Nat → Nat → Nat → Nat → Nat → Prop :=
fun k a b l h => allN (fun y =>
  implies (leN l y) (implies (leN y h) (OpenSlot k a b y)))

def TestRoom : Nat → Nat → Nat → Nat → Nat → Bool :=
fun k a b l h => upTo h (fun y => orB (notB (atLeast y l)) (free a b k y))

def Solo : Nat → Nat → Bool :=
fun k t => andB (atLeast t (triangle k)) (SingleTest k (minus t (triangle k)))

def Duo : Nat → Nat → Bool :=
fun k t => andB (atLeast t (triangle k)) (DoubleTest k (minus t (triangle k)))

def View42 : Nat → Nat → Nat → Nat → History :=
fun a b p q => whereTrue (Ways capExample one midBill) (Mark a b p q)

def Spread : Nat → Nat → Nat → Nat → Nat :=
fun a b p q => number (View42 a b p q)

def Rare : Row :=
push zero (push zero (push one (push one (push one (push one (push zero blank))))))

def RowSweep : Nat → Bool :=
fun k => upTo k (fun a => orB (sameN a zero)
   (TestRoom k a zero (minus k a) (triangle (minus k one))))

def PairSweep : Nat → Bool :=
fun k => upTo k (fun b => upTo b (fun a =>
   orB (orB (sameN a zero) (sameN a b))
     (TestRoom k a b (minus (Reserve k) (addN a b)) (triangle (minus k two)))))

def CellLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun h => allN (fun l =>
  iffP (eqB (TestRoom k a b l h) lit) (Room k a b l h))))))

def SkipLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun x =>
  implies (either (eqN a (successor k)) (eqN b (successor k)))
  (iffP (OpenSlot (successor k) a b x) (OpenSlot k a b x))))))

def FreeLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun x =>
  implies (neN a (successor k)) (implies (neN b (successor k))
  (iffP (OpenSlot (successor k) a b x)
    (either (OpenSlot k a b x)
      (both (leN (successor k) x) (OpenSlot k a b (minus x (successor k)))))))))))

def ExcessLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun x =>
  implies (OpenSlot k a b x) (leN x (triangle k))))))

def OrdinaryLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun x =>
  implies (either (eqN a zero) (ltN k a))
   (implies (either (eqN b zero) (ltN k b))
     (iffP (OpenSlot k a b x) (leN x (triangle k))))))))

def SoloRoomLaw : Prop :=
allN (fun k => allN (fun a =>
  implies (leN five k) (implies (Slot k a) (Room k a zero (minus k a) (triangle (minus k one))))))

def DuoRoomLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b =>
  implies (leN seven k) (implies (Names k a b) (Room k a b (minus (Reserve k) (addN a b)) (triangle (minus k two)))))))

def RepliesLaw : Prop :=
allN (fun k => allN (fun a => allN (fun b => allN (fun p => allN (fun q => allN (fun x =>
  implies (neN a b) (implies (leN p one) (implies (leN q one)
    (iffP (Extends k a b p q x) (Remainder k a b p q x))))))))))

def TestOneLaw : Prop :=
allN (fun k => allN (fun x =>
  iffP (eqB (SingleTest k x) lit) (SingleRange k x)))

def TestTwoLaw : Prop :=
allN (fun k => allN (fun x =>
  iffP (eqB (DoubleTest k x) lit) (DoubleRange k x)))

def FourLaw : Prop :=
both (deny (Extends four two zero one zero four)) (deny (Extends four two zero zero zero six))

def OneLineLaw : Prop :=
allN (fun k => allN (fun x =>
  implies (ltN zero k) (iffP (OneOpen k x) (SingleRange k x))))

def AnyPairLaw : Prop :=
allN (fun k => allN (fun x =>
  implies (leN two k) (iffP (TwoOpen k x) (DoubleRange k x))))

def BreakLaw : Prop :=
allN (fun k => allN (fun x =>
  implies (leN two k) (implies (TwoOpen k x) (leN seven k))))

def BuyerLaw : Prop :=
allN (fun k => allN (fun t =>
  implies (leN two k) (both
   (iffP (eqB (Solo k t) lit) (someN (fun x => both (eqN t (addN (triangle k) x)) (OneOpen k x))))
   (iffP (eqB (Duo k t) lit) (someN (fun x => both (eqN t (addN (triangle k) x)) (TwoOpen k x)))))))

def AtSevenLaw : Prop :=
allRows (fun s =>
  iffP (RowOK seven (times two seven) s) (inRoll s (Ways capExample one midBill)))

def FirstPairLaw : Prop :=
TwoOpen seven (times two seven)

def ScopeLaw : Prop :=
allN (fun a => allN (fun b => allN (fun p => allN (fun q => allRows (fun s =>
  iffP (inRoll s (View42 a b p q)) (Witness seven a b p q (times two seven) s))))))

def FullExposureLaw : Prop :=
listEq (View42 six seven zero zero) (singleton Rare)

def BothKnownLaw : Prop :=
allRows (fun s =>
  implies (Witness seven six seven zero zero (times two seven) s) (eqR s Rare))

def FourPricesLaw : Prop :=
both (eqN (Spread six seven zero zero) one) (both (eqN (Spread six seven one zero) three)
   (both (eqN (Spread six seven zero one) three) (eqN (Spread six seven one one) one)))

def SweepLaw : Prop :=
both (eqB (RowSweep five) lit) (both (eqB (PairSweep seven) lit) (eqB (PairSweep eight) lit))



private theorem first_aux (n : Nat) (p : Nat → Bool) :
    upTo n p=true ↔ ∀ i, i≤n → p i=true := by
  unfold upTo
  simp only [List.all_eq_true,List.mem_range,Nat.lt_succ_iff]

theorem cell_law : CellLaw := by
  intro k a b h l
  unfold TestRoom Room allN implies eqB iffP lit OpenSlot leN orB notB atLeast
  rw [first_aux]
  simp only [Bool.or_eq_true]
  constructor
  · intro f y x z
    exact (f y z).resolve_left (by simp [x])
  · intro f y z
    by_cases x : l≤y
    · exact Or.inr (f y x z)
    · exact Or.inl (by simp [x])

theorem skip_law : SkipLaw := by
  intro k a b x h
  unfold OpenSlot successor
  rw [free,ite_eq_left (show a=k+1 ∨ b=k+1 from h)]
  exact Iff.rfl

theorem free_law : FreeLaw := by
  intro k a b x h z
  have g : ¬(a=k+1 ∨ b=k+1) := fun w => w.elim h z
  unfold OpenSlot successor iffP eqB lit either both leN minus
  rw [free,ite_eq_right g]
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem excess_law : ExcessLaw := by
  intro k a b x
  change OpenSlot k a b x → x≤triangle k
  induction k generalizing x with
  | zero =>
    change decide (x=0)=true → x≤0
    intro p;exact Nat.le_of_eq (of_decide_eq_true p)
  | succ k ih =>
    intro h
    rw [triangle]
    by_cases e : a=k+1 ∨ b=k+1
    · have t := ih _ ((skip_law k a b x e).mp h)
      omega
    · rcases (free_law k a b x (fun f => e (Or.inl f)) (fun f => e (Or.inr f))).mp h with p|⟨_,p⟩
      · have t := ih _ p;omega
      · have t := ih _ p;unfold minus successor at t;omega

private theorem tri_size (k : Nat) : k≤triangle k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => rw [triangle];omega

private theorem span_step {k a b l h x : Nat} (pa : a≠k+1) (pb : b≠k+1)
    (v : Room k a b l h) (join : (k+1)+l≤h+1) (lo : l≤x) (hi : x≤k+1+h) :
    OpenSlot (k+1) a b x := by
  apply (free_law k a b x pa pb).mpr
  by_cases g : x≤h
  · exact Or.inl (v x lo g)
  · exact Or.inr ⟨(show k+1≤x by omega),
      v (x-(k+1)) (show l≤x-(k+1) by omega) (show x-(k+1)≤h by omega)⟩

theorem ordinary_law : OrdinaryLaw := by
  intro k a b x pa pb
  refine ⟨excess_law k a b x,?_⟩
  change a=0 ∨ k<a at pa
  change b=0 ∨ k<b at pb
  change x≤triangle k → OpenSlot k a b x
  induction k generalizing x with
  | zero =>
    intro h;have e : x=0 := Nat.eq_zero_of_le_zero h
    subst x;rfl
  | succ k ih =>
    intro h
    rw [triangle] at h
    have room : Room k a b 0 (triangle k) := fun y _ hy =>
      ih y (by omega) (by omega) hy
    exact span_step (by omega) (by omega) room (by have := tri_size k;omega)
      (Nat.zero_le _) h

private theorem absent {k a b : Nat} (h : k<b) (x : Nat) :
    OpenSlot k a b x ↔ OpenSlot k a 0 x := by
  suffices free a b k x = free a 0 k x by
    unfold OpenSlot
    rw [this]
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [free]
    have f : b≠k+1 := by omega
    have d := ih (by omega : k<b)
    simp [f,d]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem sweep_law : SweepLaw := by
  exact ⟨rfl,rfl,rfl⟩

private theorem one_base {n a : Nat} (p : RowSweep n=true) (g : 0<a) (l : a≤n) :
    Room n a 0 (n-a) (triangle (n-1)) := by
  have t := (first_aux n _).mp p a l
  change (decide (a=0) || TestRoom n a 0 (n-a) (triangle (n-1)))=true at t
  rw [Bool.or_eq_true,decide_eq_true_eq] at t
  exact (cell_law _ _ _ _ _).mp (t.resolve_left (Nat.ne_of_gt g))

private theorem two_base {n a b : Nat} (p : PairSweep n=true) (g : 0<a) (l : a<b) (t : b≤n) :
    Room n a b (Reserve n-(a+b)) (triangle (n-2)) := by
  have u := (first_aux b _).mp ((first_aux n _).mp p b t) a (Nat.le_of_lt l)
  change ((decide (a=0) || decide (a=b)) || TestRoom n a b (Reserve n-(a+b)) (triangle (n-2)))=true at u
  simp only [Bool.or_eq_true,decide_eq_true_eq] at u
  exact (cell_law _ _ _ _ _).mp (u.resolve_left (by omega))

private theorem one_span (n : Nat) (p : 5≤n) : 2*n-1≤triangle (n-1) := by
  induction p with
  | refl => decide
  | @step k hk ih =>
    change 5≤k at hk
    have e : triangle (k+1-1)=k+triangle (k-1) := by
      rw [show k+1-1=(k-1)+1 by omega,triangle];omega
    rw [e];omega

private theorem two_span (n : Nat) (p : 8≤n) : 3*n-4≤triangle (n-2) := by
  induction p with
  | refl => decide
  | @step k hk ih =>
    change 8≤k at hk
    have e : triangle (k+1-2)=k-1+triangle (k-2) := by
      rw [show k+1-2=(k-2)+1 by omega,triangle, show k-2+1=k-1 by omega]
    rw [e];omega

theorem solo_room_law : SoloRoomLaw := by
  intro k a L slot
  change 5≤k at L
  change 0<a ∧ a≤k at slot
  change Room k a 0 (k-a) (triangle (k-1))
  induction L with
  | refl => exact one_base (n:=5) sweep_law.1 slot.1 slot.2
  | @step n h ih =>
    intro y lo hi
    change n+1-a≤y at lo
    change y≤triangle n at hi
    by_cases top : a=n+1
    · apply (skip_law n a 0 y (Or.inl top)).mpr
      exact (ordinary_law n a 0 y (Or.inr (show n<a by omega)) (Or.inl rfl)).mpr hi
    have p := ih ⟨slot.1,by omega⟩
    have z := one_span n h
    have g : triangle n=n+triangle (n-1) := by
      cases n with
      | zero => omega
      | succ t => rw [triangle];rfl
    exact span_step top (by omega) p (by omega) (by omega) (by omega)

theorem duo_room_law : DuoRoomLaw := by
  intro k a b L nm
  change 7≤k at L
  change 0<a ∧ a<b ∧ b≤k at nm
  change Room k a b (Reserve k-(a+b)) (triangle (k-2))
  induction L with
  | refl => exact two_base (n:=7) sweep_law.2.1 nm.1 nm.2.1 nm.2.2
  | @step n h ih =>
    change 7≤n at h
    by_cases first : n=7
    · subst n;exact two_base (n:=8) sweep_law.2.2 nm.1 nm.2.1 nm.2.2
    intro y lo hi
    change 2*(n+1)-1-(a+b)≤y at lo
    change y≤triangle (n-1) at hi
    by_cases top : b=n+1
    · apply (skip_law n a b y (Or.inr top)).mpr
      apply (absent (a:=a) (show n<b by omega) y).mpr
      have p := solo_room_law n a (show 5≤n by omega) ⟨nm.1,show a≤n by omega⟩
      exact p y (show n-a≤y by omega) hi
    have p := ih ⟨nm.1,nm.2.1,by omega⟩
    have z := two_span n (by omega)
    have g : triangle (n-1)=(n-1)+triangle (n-2) := by
      rw [show n-1=(n-2)+1 by omega,triangle]
    unfold Reserve minus times two one at p
    exact span_step (by omega) top p (by omega) (by omega) (by omega)

private theorem late (s : Row) (a p : Nat) (h : s.length<a) : visible a p s=true := by
  induction s with
  | nil => rfl
  | cons x r ih =>
    rw [List.length_cons] at h
    rw [visible,ite_eq_right (by omega : a≠r.length+1)]
    exact ih (by omega)

private theorem see (s : Row) (a p k z : Nat) (e : s.length=k) :
    visible a p (z::s)=true ↔ (a=k+1 → z=p) ∧ visible a p s=true := by
  rw [visible,e]
  by_cases h : a=k+1
  · have l := late s a p (by omega)
    rw [l];simp [h]
  · simp [h]

private theorem tail_pay (s : Row) (k : Nat) (h : s.length=k) :
    triangle k≤assess (ladder k) s := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases s with
    | nil => simp at h
    | cons z t =>
      rw [List.length_cons] at h
      have g := ih t (Nat.succ.inj h)
      rw [ladder,assess,triangle]
      split <;> omega

private theorem pay_as (k z : Nat) (s : Row) :
    assess (ladder (k+1)) (z::s) = (k+1)+Tick (k+1) z+assess (ladder k) s := by
  rw [ladder,assess]
  unfold Tick choose sameN zero
  by_cases e : z=0 <;> simp [e,Nat.two_mul]

private theorem next_witness (k a b p q x : Nat) : Extends (k+1) a b p q x ↔
    ∃ z y, z≤1 ∧ (a=k+1 → z=p) ∧ (b=k+1 → z=q) ∧
      Extends k a b p q y ∧ x=Tick (k+1) z+y := by
  constructor
  · rintro ⟨s,⟨h,e⟩,m⟩
    obtain ⟨l,bin⟩ := (shapes_law _ _).mp h
    change s.length=k+1 at l
    cases s with
    | nil => simp at l
    | cons z s =>
      rw [List.length_cons] at l
      have d := Nat.succ.inj l
      have start := bin z List.mem_cons_self
      have old : binary s := fun v f => bin v (List.mem_cons_of_mem z f)
      change (visible a p (z::s) && visible b q (z::s))=true at m
      rw [Bool.and_eq_true,see _ _ _ k z d,see _ b _ k z d] at m
      have bill := tail_pay s k d
      let y := assess (ladder k) s-triangle k
      refine ⟨z,y,start,m.1.1,m.2.1,⟨s,⟨(shapes_law k s).mpr ⟨d,old⟩,?_⟩,?_⟩,?_⟩
      · change assess (ladder k) s=triangle k+y
        unfold y;omega
      · exact (Bool.and_eq_true _ _).mpr ⟨m.1.2,m.2.2⟩
      · change assess (ladder (k+1)) (z::s)=triangle (k+1)+x at e
        rw [pay_as,triangle] at e
        unfold y;omega
  · rintro ⟨z,y,l,u,v,⟨s,⟨h,e⟩,m⟩,f⟩
    obtain ⟨len,bin⟩ := (shapes_law _ _).mp h
    change s.length=k at len
    refine ⟨z::s,⟨(shapes_law _ _).mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · exact congrArg Nat.succ len
    · intro a h
      rcases List.mem_cons.mp h with rfl|g
      · exact l
      · exact bin _ g
    · change assess (ladder (k+1)) (z::s)=triangle (k+1)+x
      change assess (ladder k) s=triangle k+y at e
      rw [pay_as,triangle,e,f];omega
    · change (visible a p (z::s) && visible b q (z::s))=true
      change (visible a p s && visible b q s)=true at m
      rw [Bool.and_eq_true] at m
      rw [Bool.and_eq_true,see _ _ _ k z len,see _ b _ k z len]
      exact ⟨⟨u,m.1⟩,v,m.2⟩

private theorem deposit_zero (a p : Nat) : Deposit 0 a p=0 := by
  by_cases u : a=0
  · subst a;cases p <;> rfl
  · simp [Deposit,atLeast,choose,zero,u]

private theorem deposit_step (a p k : Nat) :
    Deposit (k+1) a p=Deposit k a p+(if a=k+1 then Tick (k+1) p else 0) := by
  unfold Deposit atLeast choose zero
  simp only [decide_eq_true_eq]
  by_cases f : a=k+1
  · subst a;simp;omega
  split <;> split <;> omega

private theorem charge_step {k a b p q z : Nat} (apart : a≠b)
    (u : a=k+1 → z=p) (v : b=k+1 → z=q) :
    Paid (k+1) a b p q = Paid k a b p q +
      (if a=k+1 ∨ b=k+1 then Tick (k+1) z else 0) := by
  unfold Paid addN
  rw [deposit_step,deposit_step b]
  by_cases e : a=k+1
  · have n : b≠k+1 := by omega
    simp [e,n,u e,Nat.add_right_comm]
  by_cases f : b=k+1
  · simp [e,f,v f,Nat.add_assoc]
  · simp [e,f]

theorem replies_law : RepliesLaw := by
  intro k a b p q x ab hp hq
  change a≠b at ab
  change p≤1 at hp
  change q≤1 at hq
  change Extends k a b p q x ↔ ∃ y, OpenSlot k a b y ∧ x=Paid k a b p q+y
  induction k generalizing x with
  | zero =>
    have t : Paid 0 a b p q=0 := by unfold Paid addN;rw [deposit_zero,deposit_zero]
    rw [t]
    constructor
    · rintro ⟨s,⟨h,e⟩,_⟩
      change s∈[[]] at h
      rw [List.mem_singleton] at h
      subst s
      change 0=0+x at e
      exact ⟨0,rfl,by omega⟩
    · rintro ⟨y,h,e⟩
      have f : y=0 := of_decide_eq_true h
      have g : x=0 := by omega
      rw [g]
      exact ⟨[],⟨List.mem_singleton.mpr rfl,rfl⟩,rfl⟩
  | succ n ih =>
    rw [next_witness]
    constructor
    · rintro ⟨z,y,hz,u,v,hy,r⟩
      obtain ⟨w,hw,f⟩ := (ih y).mp hy
      have g := charge_step ab u v
      by_cases seen : a=n+1 ∨ b=n+1
      · rw [ite_eq_left seen] at g
        exact ⟨w,(skip_law _ _ _ _ seen).mpr hw,by omega⟩
      rw [ite_eq_right seen] at g
      have step := free_law n a b
      by_cases l : z=0
      · subst z
        have d : Tick (n+1) 0=0 := rfl
        exact ⟨w,(step w (fun e => seen (Or.inl e)) (fun e => seen (Or.inr e))).mpr
             (Or.inl hw),by omega⟩
      · have zz : z=1 := by omega
        subst z
        have d : Tick (n+1) 1=n+1 := rfl
        refine ⟨n+1+w,(step _ (fun e => seen (Or.inl e)) (fun e => seen (Or.inr e))).mpr ?_,by omega⟩
        right
        exact ⟨Nat.le_add_right _ _,by unfold minus successor;rw [Nat.add_sub_cancel_left];exact hw⟩
    · rintro ⟨w,h,e⟩
      by_cases seen : a=n+1 ∨ b=n+1
      · let z := if a=n+1 then p else q
        have u : a=n+1 → z=p := fun y => ite_eq_left y
        have v : b=n+1 → z=q := fun y => ite_eq_right (by omega)
        have hz : z≤1 := by unfold z;split <;> omega
        have g := charge_step ab u v
        rw [ite_eq_left seen] at g
        exact ⟨z,Paid n a b p q+w,hz,u,v,(ih _).mpr
          ⟨w,(skip_law _ _ _ _ seen).mp h,rfl⟩,by omega⟩
      have u : ∀ z, a=n+1 → z=p := fun _ t => False.elim (seen (Or.inl t))
      have v : ∀ z, b=n+1 → z=q := fun _ t => False.elim (seen (Or.inr t))
      have g := charge_step ab (u 0) (v 0)
      rw [ite_eq_right seen] at g
      rcases (free_law n a b w (fun z => seen (Or.inl z)) (fun z => seen (Or.inr z))).mp h with t|⟨l,t⟩
      · exact ⟨0,Paid n a b p q+w,by decide,u _,v _,(ih _).mpr ⟨w,t,rfl⟩,
          by change x=0+_;omega⟩
      · change n+1≤w at l
        exact ⟨1,Paid n a b p q+(w-(n+1)),by decide,u _,v _,(ih _).mpr ⟨_,t,rfl⟩,
          by change x=n+1+_;omega⟩

theorem test_one_law : TestOneLaw := by
  intro k x
  unfold iffP SingleTest eqB lit SingleRange leN both andB atLeast orB sameN notB implies eqN
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  by_cases e : k=four <;> simp [e]

theorem test_two_law : TestTwoLaw := by
  intro k x
  unfold iffP DoubleTest eqB lit DoubleRange leN both andB atLeast
  simp only [Bool.and_eq_true,decide_eq_true_eq]

private theorem remainder_at {k a b p q : Nat} (x : Nat) (ab : a≠b) (hp : p≤1) (hq : q≤1) :
    Extends k a b p q x ↔ Paid k a b p q≤x ∧ OpenSlot k a b (x-Paid k a b p q) := by
  change Extends k a b p q x ↔ _
  rw [show Extends k a b p q x ↔ Remainder k a b p q x from replies_law _ _ _ _ _ _ ab hp hq]
  constructor
  · rintro ⟨y,h,e⟩
    change x=Paid k a b p q+y at e
    rw [e,Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _,h⟩
  · rintro ⟨l,u⟩
    exact ⟨_,u,Eq.symm (Nat.add_sub_of_le l)⟩

private theorem ticks {k a b p q : Nat} (l : a≤k) (h : b≤k) :
    Paid k a b p q=Tick a p+Tick b q := by
  simp [Paid,addN,Deposit,choose,atLeast,l,h]

private theorem single_cost {k a : Nat} (h : a≤k) (p : Nat) : Paid k a 0 p 0=Tick a p := by
  rw [ticks h (Nat.zero_le _)]
  rfl

private theorem tick_range (a p : Nat) : Tick a p≤a := by
  cases p with
  | zero => exact Nat.zero_le _
  | succ j => exact Nat.le_refl _

theorem four_law : FourLaw := by
  constructor
  · intro z
    have f := ((remainder_at (k:=4) (a:=2) (b:=0) 4 (by decide) (by decide : 1≤1)
      (by decide : 0≤1)).mp z).2
    have bad : false=true := f
    contradiction
  · intro z
    have f := ((remainder_at (k:=4) (a:=2) (b:=0) 6 (by decide) (by decide : 0≤1)
      (by decide : 0≤1)).mp z).2
    have bad : false=true := f
    contradiction

private theorem top_slot (k x : Nat) (p : 0<k) (h : OneOpen k x) :
    k≤x ∧ x≤triangle (k-1) := by
  have f := h k ⟨p,Nat.le_refl _⟩
  have a := (remainder_at (k:=k) (a:=k) (b:=0) x (by omega) (by decide : 1≤1) (by decide : 0≤1)).mp
    (f 1 (Nat.le_refl _))
  have b := (remainder_at (k:=k) (a:=k) (b:=0) x (by omega) (by decide : 0≤1) (by decide : 0≤1)).mp
    (f 0 (Nat.zero_le _))
  rw [single_cost (Nat.le_refl _) 1] at a
  rw [single_cost (Nat.le_refl _) 0] at b
  refine ⟨a.1,?_⟩
  have u : OpenSlot k k 0 x := b.2
  cases k with
  | zero => omega
  | succ n =>
    exact excess_law _ _ _ _ ((skip_law n (n+1) 0 x (Or.inl rfl)).mp u)

private theorem small_single {k a p x : Nat} (l : 1≤a) (h : a≤k) (q : p≤1)
    (m : (k=3 ∧ x=3) ∨ (k=4 ∧ x=5)) : OpenSlot k a 0 (x-Tick a p) := by
  have c : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  have d : p=0 ∨ p=1 := by omega
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases c with rfl|rfl|rfl|rfl <;> rcases d with rfl|rfl <;> first | rfl | omega

theorem one_line_law : OneLineLaw := by
  intro k x h
  change 0<k at h
  constructor
  · intro v
    obtain ⟨g,l⟩ := top_slot k x h v
    refine ⟨g,l,?_⟩
    intro e
    change k=4 at e
    subst k
    change x≤6 at l
    change x=5
    have t := v 2 ⟨(by decide : 0<2),(by decide : 2≤4)⟩
    rcases (show x=4 ∨ x=5 ∨ x=6 by omega) with rfl|u|rfl
    · exact False.elim (four_law.1 (t 1 (Nat.le_refl _)))
    · exact u
    · exact False.elim (four_law.2 (t 0 (Nat.zero_le _)))
  · rintro ⟨g,l,f⟩ a ⟨p,q⟩ z t
    change 0<a at p
    change a≤k at q
    change k≤x at g
    change x≤triangle (k-1) at l
    apply (remainder_at _ (Nat.ne_of_gt p) t (by decide : 0≤1)).mpr
    rw [single_cost q]
    have b := tick_range a z
    refine ⟨by omega,?_⟩
    by_cases u : 5≤k
    · apply solo_room_law k a u ⟨p,q⟩
      · change k-a≤x-Tick a z;omega
      · change x-Tick a z≤triangle (k-1);omega
    · apply small_single p q t
      rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl
      · change x≤0 at l;omega
      · change x≤1 at l;omega
      · change x≤3 at l;omega
      · exact Or.inr ⟨rfl,f rfl⟩

private theorem two_edges {k x : Nat} (g : 2≤k) (h : TwoOpen k x) :
    DoubleRange k x := by
  obtain ⟨n,rfl⟩ : ∃ n,k=n+2 := ⟨k-2,by omega⟩
  have a : 0<n+1 := by omega
  have l : n+1<n+2 := by omega
  have r : n+2≤n+2 := by omega
  have f := h (n+1) (n+2) ⟨a,l,r⟩
  have high := (replies_law (n+2) (n+1) (n+2) 1 1 x (Nat.ne_of_lt l)
    (Nat.le_refl _) (Nat.le_refl _)).mp (f 1 1 (Nat.le_refl _) (Nat.le_refl _))
  have low := (replies_law (n+2) (n+1) (n+2) 0 0 x (Nat.ne_of_lt l)
    (Nat.zero_le _) (Nat.zero_le _)).mp (f 0 0 (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨s,_,e⟩ := high
  obtain ⟨t,p,z⟩ := low
  unfold eqN addN at e z
  rw [ticks (Nat.le_of_lt l) r] at e z
  change x=n+1+(n+2)+s at e
  change x=0+t at z
  rw [Nat.zero_add] at z
  have h1 := (skip_law (n+1) _ _ _ (Or.inr rfl)).mp p
  have h2 := (skip_law n _ _ _ (Or.inl rfl)).mp h1
  have y : t≤triangle n := excess_law _ _ _ _ h2
  change 2*(n+2)-1≤x ∧ x≤triangle n
  omega

private theorem seven_min {k x : Nat} (l : 2≤k) (w : DoubleRange k x) : 7≤k := by
  change 2*k-1≤x ∧ x≤triangle (k-2) at w
  rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ 7≤k by omega) with rfl|rfl|rfl|rfl|rfl|g
  all_goals first | assumption | simp [triangle] at w <;> omega

theorem any_pair_law : AnyPairLaw := by
  intro k x g
  refine ⟨two_edges g,?_⟩
  intro w a b nm p q hp hq
  have L := seven_min g w
  have r := duo_room_law k a b L nm
  change 0<a ∧ a<b ∧ b≤k at nm
  have c : Paid k a b p q=Tick a p+Tick b q := ticks (by omega) nm.2.2
  apply (remainder_at x (by omega : a≠b) hp hq).mpr
  have d := tick_range a p
  have e := tick_range b q
  change 2*k-1≤x ∧ x≤triangle (k-2) at w
  refine ⟨by omega,r _ ?_ ?_⟩
  · change 2*k-1-(a+b)≤x-Paid k a b p q;omega
  · change x-Paid k a b p q≤triangle (k-2);omega

theorem break_law : BreakLaw := by
  intro k x g h
  exact seven_min g (two_edges g h)

theorem buyer_law : BuyerLaw := by
  intro k t g
  have p := Nat.lt_of_lt_of_le (by decide : 0<2) g
  unfold Solo Duo andB eqB lit atLeast iffP someN both eqN addN minus
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rw [show SingleTest k _=true ↔ SingleRange k (t-triangle k) from test_one_law _ _,
      show DoubleTest k _=true ↔ DoubleRange k (t-triangle k) from test_two_law _ _]
  constructor
  · constructor
    · intro h
      exact ⟨_,(Nat.add_sub_of_le h.1).symm,(one_line_law _ _ p).mpr h.2⟩
    · rintro ⟨x,e,h⟩
      rw [e,Nat.add_sub_cancel_left]
      exact ⟨Nat.le_add_right _ _,(one_line_law _ _ p).mp h⟩
  · constructor
    · intro h
      exact ⟨_,(Nat.add_sub_of_le h.1).symm,(any_pair_law _ _ g).mpr h.2⟩
    · rintro ⟨x,e,h⟩
      rw [e,Nat.add_sub_cancel_left]
      exact ⟨Nat.le_add_right _ _,(any_pair_law _ _ g).mp h⟩

theorem at_seven_law : AtSevenLaw := by
  intro s
  exact (statements_law capExample one s midBill).symm

theorem first_pair_law : FirstPairLaw := by
  exact (any_pair_law 7 14 (by decide : 2≤7)).mpr
    ⟨(by decide : 13≤14),(by decide : 14≤15)⟩

theorem scope_law : ScopeLaw := by
  intro a b p q s
  unfold View42 inRoll whereTrue iffP Witness both eqB lit
  rw [List.mem_filter]
  exact and_congr (Iff.symm (at_seven_law s)) Iff.rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem full_exposure_law : FullExposureLaw := by
  rfl

theorem both_known_law : BothKnownLaw := by
  intro s h
  have f := (scope_law _ _ _ _ _).mpr h
  unfold inRoll at f
  rw [show View42 six seven zero zero = [Rare] from full_exposure_law] at f
  exact List.mem_singleton.mp f

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem four_prices_law : FourPricesLaw := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end TwoAtTheTill
