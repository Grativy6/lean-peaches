import OneMoreBit

/-! Count distinct two-height reports requiring a call and price their aggregate. -/
namespace CallSheet
open RunNames LineItems BlindTables SecondPeak OneMoreBit

abbrev Entry := Nat × Nat
abbrev Ledger := List Entry
def make (x y : Nat) : Entry := (x,y)
def left (e : Entry) := e.1
def right (e : Entry) := e.2
def entryEq (x y : Entry) := x=y
def bothEntries (p : Entry → Prop) := ∀ e, p e
def walk (start : Entry) (advance : Entry → Entry) : Nat → Entry
  | 0 => start
  | n+1 => advance (walk start advance n)
def ramp (f : Nat → Entry) : Nat → Ledger
  | 0 => []
  | n+1 => f (n+1)::ramp f n
def groups (f : Nat → Ledger) : Nat → Ledger
  | 0 => []
  | n+1 => f n ++ groups f n
def adding (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n+adding f n
def triangle : Nat → Nat
  | 0 => 0
  | n+1 => n+1+triangle n
def seat (e : Entry) (r : Ledger) := e ∈ r
def different (r : Ledger) := r.Nodup
def cards (r : Ledger) := r.length
def selectFees (f : Entry → Nat) (s : Ledger) := s.map f
def sumPossible (p : Entry → Nat → Prop) : Ledger → Nat → Prop
  | [],x => x=0
  | e::s,x => ∃ m y, p e m ∧ sumPossible p s y ∧ x=m+y
def dense : Row → Prop
  | [] => True
  | x::t => x≤mass t+1 ∧ dense t
def chooseFee : Row → Nat → Prop
  | [],x => x=0
  | w::t,x => ∃ y, chooseFee t y ∧ (x=w+y ∨ x=2*w+y)
def fitsIn (p : Nat → Prop) (count : Nat) : Prop :=
  ∃ code read : Nat → Nat, ∀ x, p x → code x<count ∧ read (code x)=x
abbrev History := List Row
def history : Nat → History
  | 0 => [[]]
  | n+1 => (history n).map (List.cons 0) ++ (history n).map (List.cons 1)
def inRoll (r : Row) (s : History) := r ∈ s
def noRepeat (s : History) := s.Nodup
def number (s : History) := s.length
def assess : Row → Row → Nat
  | w::t,b::s => (if b=0 then w else 2*w)+assess t s
  | _,_ => 0
def whereTrue (s : History) (p : Row → Bool) := s.filter p
def binary (s : Row) := ∀ a∈s, a≤1
def capExample : Nat := 512
def midBill : Nat := 42

def BackC : Nat → Nat → Nat :=
fun c d => minus (times three c) (successor (times two d))

def BackD : Nat → Nat → Nat :=
fun c d => minus (successor (times three d)) (times four c)

def NextRoot : Entry → Entry :=
fun e => make (FirstNext (left e) (right e)) (OtherNext (left e) (right e))

def AtRoot : Nat → Entry :=
walk (make six eight) NextRoot

def RootC : Nat → Nat :=
fun i => left (AtRoot i)

def RootD : Nat → Nat :=
fun i => right (AtRoot i)

def Period : Nat → Nat :=
fun i => times two (times (RootC i) (RootC i))

def Peak : Nat → Nat → Nat :=
fun i n => times n (Period i)

def NextHigh : Nat → Nat → Nat :=
fun i n => minus (Peak i n) (times n two)

def Report : Nat → Nat → Entry :=
fun i n => make (Peak i n) (NextHigh i n)

def Length : Nat → Nat → Nat :=
fun b i => ratio b (Period i)

def Closed : Nat → Nat → Prop :=
fun b k => ltN b (Period k)

def Legal : Nat → Nat → Nat → Prop :=
fun b i n => both (ltN zero n) (leN n (Length b i))

def FlatList : Nat → Nat → Ledger :=
fun b i => ramp (Report i) (Length b i)

def Book : Nat → Nat → Ledger :=
fun b => groups (FlatList b)

def Callback : Nat → Nat → Nat → Prop :=
fun b h j => both (leN h b) (Tie h j)

def Count : Nat → Nat → Nat :=
fun b => adding (Length b)

def Lower : Entry → Nat :=
fun e => ratio (Delta (left e) (right e)) two

def Baseline : Nat → Nat → Nat :=
fun b => adding (fun i => triangle (Length b i))

def Given : Nat → Nat → Row :=
fun b k => selectFees Lower (Book b k)

def Charged : Entry → Nat → Prop :=
fun e => Feasible (left e) (right e)

def Invoice : Nat → Nat → Nat → Prop :=
fun b k => sumPossible Charged (Book b k)

def Interval : Nat → Nat → Prop :=
fun w t => both (leN w t) (leN t (times two w))

def Width : Nat → Nat → Nat → Prop :=
fun b k l => fitsIn (Invoice b k) (power l)

def Replies : Nat → Nat → History :=
fun b k => history (Count b k)

def Bill : Nat → Nat → Row → Nat :=
fun b k s => assess (Given b k) s

def Ways : Nat → Nat → Nat → History :=
fun b k x => whereTrue (Replies b k) (fun r => sameN (Bill b k r) x)

def Multiplicity : Nat → Nat → Nat → Nat :=
fun b k x => number (Ways b k x)

def LineUp : Row → Nat → Row → Row :=
fun a d z => unite a (push d z)

def WholeFile : Nat → Nat → Nat → Prop :=
fun b k l => CanLabel (number (Replies b k)) (power l)

def DownLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d) (both (ltN (BackC c d) c)
  (both (eqN c (FirstNext (BackC c d) (BackD c d)))
   (both (eqN d (OtherNext (BackC c d) (BackD c d)))
     (either (both (eqN (BackC c d) one) (eqN (BackD c d) one))
         (Overlap (BackC c d) (BackD c d))))))))

def SeedsLaw : Prop :=
allN (fun i =>
  Overlap (RootC i) (RootD i))

def AllSeedsLaw : Prop :=
allN (fun c => allN (fun d =>
  iffP (Overlap c d) (someN (fun i => entryEq (AtRoot i) (make c d)))))

def RiseLaw : Prop :=
allN (fun i => allN (fun j =>
  implies (ltN i j) (ltN (Period i) (Period j))))

def StartLaw : Prop :=
allN (fun i =>
  ltN i (Period i))

def StopLaw : Prop :=
allN (fun b =>
  someN (fun k => Closed b k))

def EntryLaw : Prop :=
allN (fun i => allN (fun n =>
  implies (ltN zero n) (both (Tie (Peak i n) (NextHigh i n)) (eqN (Lower (Report i n)) n))))

def AllSlotsLaw : Prop :=
allN (fun h => allN (fun j =>
  iffP (Tie h j) (someN (fun i => someN (fun n => both (ltN zero n) (entryEq (Report i n) (make h j)))))))

def IndexLaw : Prop :=
allN (fun i => allN (fun j => allN (fun n => allN (fun m =>
  implies (ltN zero n) (implies (ltN zero m) (implies (entryEq (Report i n) (Report j m)) (both (eqN i j) (eqN n m))))))))

def PositionLaw : Prop :=
allN (fun b => allN (fun i => allN (fun n =>
  iffP (Legal b i n) (both (ltN zero n) (leN (Peak i n) b)))))

def BracketLaw : Prop :=
allN (fun b => allN (fun i => allN (fun k =>
  iffP (eqN (Length b i) k)
   (both (leN (Peak i k) b) (ltN b (Peak i (successor k)))))))

def EnumerateLaw : Prop :=
allN (fun b => allN (fun k => bothEntries (fun e =>
  iffP (seat e (Book b k))
 (someN (fun i => someN (fun n => both (ltN i k)
    (both (Legal b i n) (entryEq e (Report i n)))))))))

def OnceLaw : Prop :=
allN (fun b => allN (fun k =>
  different (Book b k)))

def EverythingLaw : Prop :=
allN (fun b => allN (fun k => allN (fun h => allN (fun j =>
  implies (Closed b k) (iffP (seat (make h j) (Book b k)) (Callback b h j))))))

def RosterLaw : Prop :=
allN (fun b => allN (fun k =>
  eqN (cards (Book b k)) (Count b k)))

def CutLaw : Prop :=
allN (fun b => allN (fun k =>
  iffP (Closed b k) (allN (fun h => allN (fun j => implies (Callback b h j) (seat (make h j) (Book b k)))))))

def ChargeLaw : Prop :=
allN (fun b => allN (fun k => bothEntries (fun e => allN (fun x =>
  implies (seat e (Book b k)) (iffP (Charged e x) (either (eqN x (Lower e)) (eqN x (times two (Lower e)))))))))

def ReduceLaw : Prop :=
allN (fun b => allN (fun k => allN (fun x =>
  iffP (Invoice b k x) (chooseFee (Given b k) x))))

def TriangleLaw : Prop :=
allN (fun n =>
  eqN (times two (triangle n)) (times n (successor n)))

def SumLaw : Prop :=
allN (fun b => allN (fun k =>
  eqN (mass (Given b k)) (Baseline b k)))

def DenseLaw : Prop :=
allN (fun b => allN (fun k =>
  dense (Given b k)))

def DenseRangeLaw : Prop :=
allRows (fun r => allN (fun t =>
  implies (dense r) (iffP (chooseFee r t) (Interval (mass r) t))))

def JointLaw : Prop :=
allN (fun b => allN (fun k => allN (fun x =>
  iffP (Invoice b k x) (Interval (Baseline b k) x))))

def JointBitsLaw : Prop :=
allN (fun b => allN (fun k => allN (fun l =>
  iffP (Width b k l) (leN (successor (Baseline b k)) (power l)))))

def ShapesLaw : Prop :=
allN (fun n => allRows (fun r =>
  iffP (inRoll r (history n)) (both (eqN (total r) n) (binary r))))

def ListLaw : Prop :=
allN (fun n =>
  both (noRepeat (history n)) (eqN (number (history n)) (power n)))

def HistoryLaw : Prop :=
allN (fun b => allN (fun k =>
  both (noRepeat (Replies b k)) (eqN (number (Replies b k)) (power (Count b k)))))

def IndividualBitsLaw : Prop :=
allN (fun b => allN (fun k => allN (fun l =>
  iffP (WholeFile b k l) (leN (Count b k) l))))

def StatementsLaw : Prop :=
allN (fun b => allN (fun k => allRows (fun r => allN (fun x =>
  iffP (inRoll r (Ways b k x))
    (both (inRoll r (Replies b k)) (eqN (Bill b k r) x))))))

def CoverageLaw : Prop :=
allN (fun b => allN (fun k => allN (fun x =>
  iffP (Invoice b k x) (someRow (fun r => inRoll r (Ways b k x))))))

def DifferenceLaw : Prop :=
allN (fun b => allN (fun k => allRows (fun a => allN (fun w => allRows (fun z => allRows (fun s => allRows (fun u =>
  implies (eqR (Given b k) (LineUp a w z))
    (implies (inRoll s (history (total a))) (implies (inRoll u (history (total z)))
       (both (inRoll (LineUp s zero u) (Replies b k))
         (both (inRoll (LineUp s one u) (Replies b k))
           (both (ltN zero w)
             (eqN (Bill b k (LineUp s one u)) (addN w (Bill b k (LineUp s zero u))))))))))))))))

def FortyTwoLaw : Prop :=
both (Closed capExample one) (both (eqN (Count capExample one) (addN six one))
   (eqN (Multiplicity capExample one midBill) eight))



private theorem first_aux (u v : Nat) :
    2*(FirstNext u v * FirstNext u v) + v*(v+1) =
    OtherNext u v * (OtherNext u v + 1) + 2*(u*u) := by
  have a : FirstNext u v=u+u+u+(v+v)+1 := by
    unfold FirstNext successor addN times three two; omega
  have b : OtherNext u v=u+u+u+u+(v+v+v)+1 := by
    unfold OtherNext successor addN times four three; omega
  rw [a,b]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm v u]
  omega

private theorem smaller {c d : Nat} (w : Overlap c d) :
    c≤d ∧ 2*d+1<3*c ∧ 4*c≤3*d+1 := by
  have b : 6≤c := (fundamental_law _ _ w).1
  have t : 2*(c*c)=d*(d+1) := w.2.2
  have q := Nat.mul_le_mul b b
  constructor
  · by_cases h : d<c
    · have k := Nat.mul_le_mul (show d≤c by omega) (show d+1≤c by omega)
      omega
    · omega
  rw [Nat.mul_succ] at t
  constructor
  · by_cases e : 3*c≤2*d+1
    · have l : c+c+c≤d+d+1 := by omega
      have i := Nat.mul_le_mul l l
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at i
      omega
    · omega
  · by_cases e : 3*d+1<4*c
    · have l : d+d+d+1+1≤c+c+c+c := by omega
      have i := Nat.mul_le_mul l l
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at i
      omega
    · omega

theorem down_law : DownLaw := by
  intro c d w
  obtain ⟨l,e,q⟩ := smaller w
  have a : 0<BackC c d ∧ BackC c d<c := by
    unfold BackC minus times successor two three;omega
  have ec : c=FirstNext (BackC c d) (BackD c d) := by
    unfold FirstNext BackC BackD minus three two four times addN successor;omega
  have ed : d=OtherNext (BackC c d) (BackD c d) := by
    unfold OtherNext BackC BackD minus three two four times addN successor;omega
  have p := first_aux (BackC c d) (BackD c d)
  rw [← ec,← ed] at p
  have T : 2*(c*c)=d*(d+1) := w.2.2
  have idn : 2*(BackC c d*BackC c d)=BackD c d*(BackD c d+1) := by omega
  refine ⟨a.2,ec,ed,?_⟩
  generalize BackC c d=u at a idn ⊢
  generalize BackD c d=v at idn ⊢
  have h : 1≤u := a.1
  by_cases e : u=1
  · have j : v=1 := by
      subst u
      rw [Nat.mul_succ v v] at idn
      by_cases z : v=0
      · subst v;omega
      · have k := Nat.mul_le_mul (show 1≤v by omega) (show 1≤v by omega)
        omega
    exact Or.inl ⟨e,j⟩
  · have g := Nat.mul_le_mul (show 2≤u by omega) (show 2≤u by omega)
    have h2 : 2≤v := by
      by_cases v1 : v≤1
      · have k := Nat.mul_le_mul v1 (show v+1≤2 by omega)
        omega
      · omega
    exact Or.inr ⟨show 2≤u by omega,h2,idn⟩

private theorem root_step (i : Nat) : AtRoot (i+1) = NextRoot (AtRoot i) := rfl

theorem seeds_law : SeedsLaw := by
  intro i
  induction i with
  | zero => exact ⟨(by decide : 2≤6),(by decide : 2≤8),rfl⟩
  | succ i ih => exact (renew_law _ _ ih).1

theorem all_seeds_law : AllSeedsLaw := by
  intro c d
  constructor
  · induction c using Nat.strongRecOn generalizing d with
    | ind c ih =>
      intro w
      obtain ⟨z,f,g,t⟩ := down_law c d w
      unfold eqN at f g
      rcases t with ⟨x,y⟩|p
      · unfold eqN at x y
        rw [x,y] at f g
        exact ⟨0,Prod.ext f.symm g.symm⟩
      · obtain ⟨i,r⟩ := ih _ z _ p
        unfold entryEq at r
        refine ⟨i+1,?_⟩
        change AtRoot (i+1)=make c d
        rw [root_step,r]
        exact Prod.ext f.symm g.symm
  · rintro ⟨i,r⟩
    have h := seeds_law i
    change Overlap (left (AtRoot i)) (right (AtRoot i)) at h
    unfold entryEq at r
    rw [r] at h
    exact h

private theorem root_rise (i : Nat) : RootC i<RootC (i+1) :=
  (renew_law _ _ (seeds_law i)).2.1

private theorem root_order {i j : Nat} (e : i<j) : RootC i<RootC j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases x : i=j
    · subst i; exact root_rise j
    · exact Nat.lt_trans (ih (by omega)) (root_rise _)

private theorem positive (i : Nat) : 0<RootC i :=
  Nat.lt_of_lt_of_le (by decide : 0<2) (seeds_law i).1

theorem rise_law : RiseLaw := by
  intro i j e
  have p := root_order (i:=i) (j:=j) e
  have a := Nat.mul_lt_mul_of_pos_left p (positive i)
  have b := Nat.mul_le_mul_right (RootC j) (Nat.le_of_lt p)
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le a b) (by decide : 0<2)

theorem start_law : StartLaw := by
  intro i
  change i<Period i
  induction i with
  | zero => exact (by decide : 0<72)
  | succ i ih =>
    have a : Period i<Period (i+1) := rise_law i _ (Nat.lt_succ_self _)
    omega

theorem stop_law : StopLaw := by
  intro b
  exact ⟨b,start_law b⟩

private theorem atleast (i : Nat) : 2≤Period i := by
  have p := positive i
  exact Nat.le_mul_of_pos_right 2 (Nat.mul_pos p p)

private theorem paid (i n : Nat) : Peak i n=NextHigh i n+n*2 := by
  exact (Nat.sub_add_cancel (Nat.mul_le_mul_left n (atleast i))).symm

private theorem per (i n : Nat) : Peak i n=n*2*(RootC i*RootC i) :=
  (Nat.mul_assoc _ _ _).symm

theorem entry_law : EntryLaw := by
  intro i n p
  constructor
  · exact (tie_law _ _).mpr ⟨_,_,n,seeds_law i,p,per i n,paid i n⟩
  · change (Peak i n-NextHigh i n)/2=n
    have h := paid i n
    rw [show Peak i n-NextHigh i n=n*2 by omega]
    exact Nat.mul_div_cancel _ (by decide)

theorem all_slots_law : AllSlotsLaw := by
  intro h j
  constructor
  · intro e
    obtain ⟨c,d,n,t,hp,x,y⟩ := (tie_law h j).mp e
    obtain ⟨i,w⟩ := (all_seeds_law c d).mp t
    have c1 : RootC i=c := congrArg left (show AtRoot i=make c d from w)
    have a : Peak i n=h := by rw [per,c1];exact Eq.symm x
    have b := paid i n
    change h=j+n*2 at y
    exact ⟨i,n,hp,Prod.ext a (show NextHigh i n=j by omega)⟩
  · rintro ⟨i,n,p,q⟩
    have a : Peak i n=h := congrArg left (show Report i n=make h j from q)
    have b : NextHigh i n=j := congrArg right (show Report i n=make h j from q)
    rw [←a,←b]
    exact (entry_law _ _ p).1

theorem index_law : IndexLaw := by
  intro i j n m pn pm q
  have a : Peak i n=Peak j m := congrArg left (show Report i n=Report j m from q)
  have b : NextHigh i n=NextHigh j m := congrArg right (show Report i n=Report j m from q)
  have l := paid i n
  have r := paid j m
  have eq : n=m := by omega
  subst m
  have e : Period i=Period j := Nat.mul_left_cancel (show 0<n from pn) a
  refine ⟨?_,rfl⟩
  change i=j
  by_cases u : i<j
  · have f : Period i<Period j := rise_law _ _ u
    omega
  by_cases v : j<i
  · have f : Period j<Period i := rise_law _ _ v
    omega
  omega

private theorem p_pos (i : Nat) : 0<Period i := Nat.lt_of_lt_of_le (by decide) (atleast i)

theorem position_law : PositionLaw := by
  intro b i n
  change (0<n ∧ n≤b/Period i) ↔ 0<n ∧ n*Period i≤b
  rw [Nat.le_div_iff_mul_le (p_pos i)]

theorem bracket_law : BracketLaw := by
  intro b i k
  change (b/Period i=k ↔ k*Period i≤b ∧ b<(k+1)*Period i)
  rw [←Nat.le_div_iff_mul_le (p_pos i),←Nat.div_lt_iff_lt_mul (p_pos i)]
  omega

private theorem one_group (i n : Nat) (e : Entry) :
    e∈ramp (Report i) n ↔ ∃ z, 0<z ∧ z≤n ∧ e=Report i z := by
  induction n with
  | zero =>
    constructor
    · exact fun f => False.elim (List.not_mem_nil f)
    · rintro ⟨z,a,b,_⟩;omega
  | succ n ih =>
    rw [ramp,List.mem_cons,ih]
    constructor
    · rintro (x|⟨z,g,q,u⟩)
      · exact ⟨n+1,Nat.succ_pos _,Nat.le_refl _,x⟩
      · exact ⟨z,g,by omega,u⟩
    · rintro ⟨z,g,q,u⟩
      by_cases s : z=n+1
      · subst z; exact Or.inl u
      · exact Or.inr ⟨z,g,by omega,u⟩

private theorem step_book (b k : Nat) :
    Book b (k+1) = FlatList b k ++ Book b k := rfl

theorem enumerate_law : EnumerateLaw := by
  intro b k e
  change e∈Book b k ↔ ∃ i n, i<k ∧ Legal b i n ∧ e=Report i n
  induction k with
  | zero =>
    change e∈([] : Ledger) ↔ _
    simp
  | succ k ih =>
    rw [step_book,List.mem_append,ih,FlatList,one_group]
    constructor
    · rintro (⟨z,t,l,s⟩|⟨i,n,g,f,q⟩)
      · exact ⟨k,z,by omega,⟨t,l⟩,s⟩
      · exact ⟨i,n,by omega,f,q⟩
    · rintro ⟨i,n,g,f,q⟩
      by_cases u : i=k
      · subst i;exact Or.inl ⟨n,f.1,f.2,q⟩
      · exact Or.inr ⟨i,n,by omega,f,q⟩

private theorem one_unique (i n : Nat) : (ramp (Report i) n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [ramp,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro h
    obtain ⟨z,p,k,t⟩ := (one_group _ _ _).mp h
    have q : n+1=z := (index_law i i _ _ (Nat.succ_pos n) p t).2
    omega

theorem once_law : OnceLaw := by
  intro b k
  change (Book b k).Nodup
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [step_book,List.nodup_append]
    refine ⟨one_unique _ _,ih,?_⟩
    intro x hx y hy g
    obtain ⟨n,p,_,l⟩ := (one_group k (Length b k) x).mp hx
    obtain ⟨i,m,f,z,r⟩ := (enumerate_law b k y).mp hy
    have h : k=i := (index_law k i n m p z.1 (l.symm.trans (g.trans r))).1
    exact Nat.ne_of_lt f h.symm

private theorem close_upper {b k i n : Nat} (w : Closed b k)
    (p : Legal b i n) : i<k := by
  have k0 : b<Period k := w
  have pn : 0<n := p.1
  have h : Peak i n≤b := ((position_law _ _ _).mp p).2
  have m : Period i≤Peak i n := Nat.le_mul_of_pos_left _ pn
  by_cases y : k<i
  · have t : Period k<Period i := rise_law _ _ y
    omega
  · by_cases eq : k=i
    · subst i;omega
    · omega

theorem everything_law : EverythingLaw := by
  intro b k h j w
  constructor
  · intro he
    obtain ⟨i,n,_,p,e⟩ := (enumerate_law _ _ _).mp he
    have a : h=Peak i n := congrArg left (show make h j=Report i n from e)
    have z : j=NextHigh i n := congrArg right (show make h j=Report i n from e)
    rw [a,z]
    exact ⟨((position_law _ _ _).mp p).2,(entry_law i n p.1).1⟩
  · rintro ⟨u,t⟩
    obtain ⟨i,n,g,e⟩ := (all_slots_law _ _).mp t
    have a : Peak i n=h := congrArg left (show Report i n=make h j from e)
    have legal : Legal b i n := (position_law _ _ _).mpr ⟨g,a.symm ▸ u⟩
    exact (enumerate_law _ _ _).mpr ⟨i,n,close_upper w legal,legal,Eq.symm e⟩

private theorem ramp_length (f : Nat → Entry) (k : Nat) : (ramp f k).length=k := by
  induction k with
  | zero => rfl
  | succ n ih => rw [ramp,List.length_cons,ih]

theorem roster_law : RosterLaw := by
  intro b k
  change (Book b k).length=adding (Length b) k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [step_book,List.length_append,FlatList,ramp_length,ih,adding]

theorem cut_law : CutLaw := by
  intro b k
  constructor
  · intro h i j e
    exact (everything_law _ _ _ _ h).mpr e
  · intro all
    change b<Period k
    by_cases l : Period k≤b
    · have x : Peak k 1≤b := by change 1*Period k≤b;rw [Nat.one_mul];exact l
      have h := all (Peak k 1) (NextHigh k 1) ⟨x,(entry_law k 1 (Nat.succ_pos _)).1⟩
      obtain ⟨i,n,g,t,u⟩ := (enumerate_law b k (Report k 1)).mp h
      have a : k=i := (index_law k i 1 n (Nat.succ_pos _) t.1 u).1
      exact False.elim (Nat.ne_of_lt g a.symm)
    · omega

private theorem two_prices {h j : Nat} (w : Tie h j) :
    ∀ x, Feasible h j x ↔ x=(h-j)/2 ∨ x=2*((h-j)/2) := by
  obtain ⟨c,d,n,_,pn,_,e⟩ := (tie_law h j).mp w
  change h=j+n*2 at e
  have only : ∀ x, Feasible h j x → x=(h-j)/2 ∨ x=2*((h-j)/2) := by
    rintro x ⟨r,s,v,f,z⟩
    obtain ⟨a,b⟩ := direction_law h j r s v w f
    change timesAll r=x at z
    cases u : Twin v
    · have m : timesAll r=h-j := a.mp u
      omega
    · have m : timesAll r=(h-j)/2 := b.mp u
      omega
  intro x
  refine ⟨only x,?_⟩
  intro p
  obtain ⟨a,b,l,fa,fb⟩ := w
  have q := only a fa
  have r := only b fb
  change b<a at l
  rcases (show x=a ∨ x=b by omega) with rfl|rfl <;> assumption

theorem charge_law : ChargeLaw := by
  intro b k e x p
  obtain ⟨i,n,_,g,r⟩ := (enumerate_law b k e).mp p
  unfold entryEq at r
  subst e
  exact two_prices (entry_law i n g.1).1 x

private theorem reduce_book (s : Ledger)
    (p : ∀ e∈s, ∀ x, Charged e x ↔ x=Lower e ∨ x=2*Lower e) (x : Nat) :
    sumPossible Charged s x ↔ chooseFee (s.map Lower) x := by
  induction s generalizing x with
  | nil => rfl
  | cons e t ih =>
    have h := p e List.mem_cons_self
    have k := ih (fun z f => p z (List.mem_cons_of_mem _ f))
    rw [sumPossible,List.map_cons,chooseFee]
    constructor
    · rintro ⟨m,y,a,u,z⟩
      refine ⟨y,(k _).mp u,?_⟩
      rcases (h _).mp a with rfl|rfl <;> simp [z]
    · rintro ⟨y,g,u|u⟩
      · exact ⟨_,_,(h _).mpr (Or.inl rfl),(k _).mpr g,u⟩
      · exact ⟨_,_,(h _).mpr (Or.inr rfl),(k _).mpr g,u⟩

theorem reduce_law : ReduceLaw := by
  intro b k x
  exact reduce_book (Book b k) (fun e he t => charge_law b k e t he) x

theorem triangle_law : TriangleLaw := by
  intro n
  change 2*triangle n=n*(n+1)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

private theorem mass_join (a b : Row) : mass (a++b)=mass a+mass b := by
  induction a with
  | nil => simp [mass]
  | cons x t ih => simp only [List.cons_append,mass,ih,Nat.add_assoc]

private theorem ramp_fees (i n : Nat) :
    mass ((ramp (Report i) n).map Lower)=triangle n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : Lower (Report i (n+1))=n+1 := (entry_law i _ (Nat.succ_pos n)).2
    rw [ramp,List.map_cons,mass,triangle,ih,a]

theorem sum_law : SumLaw := by
  intro b k
  change mass ((Book b k).map Lower)=adding (fun i => triangle (Length b i)) k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [step_book,List.map_append,mass_join,FlatList,ramp_fees,ih,adding]

private theorem large_triangle (n : Nat) : n≤triangle n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => rw [triangle];omega

private theorem ramp_dense (i n : Nat) (r : Row) (p : dense r) :
    dense ((ramp (Report i) n).map Lower ++ r) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    have a : Lower (Report i (n+1))=n+1 := (entry_law i _ (Nat.succ_pos n)).2
    rw [ramp,List.map_cons,List.cons_append,dense,a,mass_join,ramp_fees]
    exact ⟨by have := large_triangle n;omega,ih⟩

theorem dense_law : DenseLaw := by
  intro b k
  change dense ((Book b k).map Lower)
  induction k with
  | zero => exact True.intro
  | succ k ih =>
    rw [step_book,List.map_append]
    exact ramp_dense _ _ _ ih

theorem dense_range_law : DenseRangeLaw := by
  intro r t ok
  unfold iffP Interval both leN times two
  induction r generalizing t with
  | nil => rw [chooseFee,mass];omega
  | cons w r ih =>
    rw [dense] at ok
    obtain ⟨p,f⟩ := ok
    rw [chooseFee,mass]
    constructor
    · rintro ⟨y,h,e⟩
      have d := (ih y f).mp h
      omega
    · intro h
      by_cases z : t≤w+2*mass r
      · exact ⟨t-w,(ih _ f).mpr (by omega),Or.inl (by omega)⟩
      · exact ⟨t-2*w,(ih _ f).mpr (by omega),Or.inr (by omega)⟩

theorem joint_law : JointLaw := by
  intro b k x
  have t := (reduce_law b k x).trans (dense_range_law _ x (dense_law b k))
  rw [show mass (Given b k)=Baseline b k from sum_law b k] at t
  exact t

theorem joint_bits_law : JointBitsLaw := by
  intro b k l
  constructor
  · rintro ⟨code,read,f⟩
    have prices (x : Nat) (d : x<Baseline b k+1) : Invoice b k (Baseline b k+x) :=
      (joint_law _ _ _).mpr (by unfold Interval both leN times two;omega)
    apply (capacity_law _ _).mp
    refine ⟨fun x => code (Baseline b k+x),fun x e => (f _ (prices x e)).1,
      (label_law _ _).mpr ?_⟩
    intro i j hi hj same
    have p := (f _ (prices i hi)).2
    have q := (f _ (prices j hj)).2
    change code (Baseline b k+i)=code (Baseline b k+j) at same
    rw [same,q] at p
    exact Eq.symm (Nat.add_left_cancel p)
  · intro h
    change Baseline b k+1≤power l at h
    refine ⟨fun x => x-Baseline b k, fun i => Baseline b k+i,?_⟩
    intro x hx
    have p := (joint_law _ _ _).mp hx
    unfold Interval both leN times two at p
    change x-Baseline b k<power l ∧ Baseline b k+(x-Baseline b k)=x
    omega

private theorem bit_split (x : Nat) (t : Row) :
    binary (x::t) ↔ x≤1 ∧ binary t := by
  simp [binary]

private theorem head_bit (n x : Nat) (r : Row) :
    x::r ∈ history (n+1) ↔ x≤1 ∧ r∈history n := by
  rw [history,List.mem_append]
  simp only [List.mem_map,List.cons.injEq]
  constructor
  · rintro (⟨a,h,e,f⟩|⟨a,h,e,f⟩)
    all_goals subst a; exact ⟨by omega,h⟩
  · rintro ⟨p,h⟩
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · exact Or.inl ⟨_,h,rfl,rfl⟩
    · exact Or.inr ⟨_,h,rfl,rfl⟩

theorem shapes_law : ShapesLaw := by
  intro n r
  change r∈history n ↔ r.length=n ∧ binary r
  induction n generalizing r with
  | zero => cases r <;> simp [history,binary]
  | succ n ih =>
    cases r with
    | nil => simp [history]
    | cons x r =>
      rw [head_bit,ih,bit_split,List.length_cons]
      exact ⟨fun ⟨p,e,b⟩ => ⟨by omega,p,b⟩,fun ⟨e,p,b⟩ => ⟨p,by omega,b⟩⟩

private theorem prefixed {s : History} (x : Nat) (p : s.Nodup) :
    (s.map (List.cons x)).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons h t ih =>
    rw [List.nodup_cons] at p
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih p.2⟩
    intro h0
    obtain ⟨a,l,g⟩ := List.mem_map.mp h0
    exact p.1 ((List.cons.inj g).2 ▸ l)

theorem list_law : ListLaw := by
  intro n
  change (history n).Nodup ∧ (history n).length=2^n
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history,List.nodup_append,List.length_append,List.length_map,List.length_map,ih.2,
      Nat.pow_succ,Nat.mul_two]
    refine ⟨⟨prefixed 0 ih.1,prefixed 1 ih.1,?_⟩,rfl⟩
    intro x hx y hy e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    cases e

theorem history_law : HistoryLaw := by
  intro b k
  exact list_law (Count b k)

theorem individual_bits_law : IndividualBitsLaw := by
  intro b k l
  have h : number (Replies b k)=power (Count b k) := (history_law b k).2
  unfold WholeFile
  rw [h]
  exact (capacity_law _ _).trans (Nat.pow_le_pow_iff_right (by decide : 1<2))

theorem statements_law : StatementsLaw := by
  intro b k r x
  unfold Ways inRoll whereTrue both iffP sameN eqN
  rw [List.mem_filter,decide_eq_true_eq]

private theorem possible_hist (r : Row) (x : Nat) :
    chooseFee r x ↔ ∃ s∈history r.length, assess r s=x := by
  induction r generalizing x with
  | nil => simp [history,chooseFee,assess,eq_comm]
  | cons w t ih =>
    rw [chooseFee,List.length_cons]
    constructor
    · rintro ⟨y,p,e⟩
      obtain ⟨s,g,z⟩ := (ih y).mp p
      rcases e with l|l
      · exact ⟨0::s,(head_bit _ _ _).mpr ⟨by decide,g⟩,by simp [assess,z,l]⟩
      · exact ⟨1::s,(head_bit _ _ _).mpr ⟨by decide,g⟩,by simp [assess,z,l]⟩
    · rintro ⟨s,q,e⟩
      cases s with
      | nil => simp [history] at q
      | cons a s =>
        obtain ⟨h,g⟩ := (head_bit _ _ _).mp q
        refine ⟨_,(ih _).mpr ⟨s,g,rfl⟩,?_⟩
        rw [assess] at e
        split at e <;> omega

private theorem line_count (b k : Nat) : (Given b k).length=Count b k := by
  unfold Given selectFees
  rw [List.length_map];exact roster_law b k

theorem coverage_law : CoverageLaw := by
  intro b k x
  change Invoice b k x ↔ ∃ r, inRoll r (Ways b k x)
  rw [show Invoice b k x ↔ chooseFee (Given b k) x from reduce_law b k x,
    possible_hist,line_count]
  exact ⟨fun ⟨s,h,g⟩ => ⟨s,(statements_law _ _ _ _).mpr ⟨h,g⟩⟩,
      fun ⟨s,h⟩ => ⟨s,(statements_law _ _ _ _).mp h⟩⟩

private theorem positive_charge {b k : Nat} {w : Nat} (h : w∈Given b k) : 0<w := by
  obtain ⟨e,he,l⟩ := List.mem_map.mp h
  obtain ⟨i,n,_,p,r⟩ := (enumerate_law b k e).mp he
  have g : Lower (Report i n)=n := (entry_law _ _ p.1).2
  change e=Report i n at r
  change Lower e=w at l
  rw [r,g] at l
  exact l ▸ (show 0<n from p.1)

private theorem inserted {s u : Row} {n k : Nat} (hs : s∈history n) (hu : u∈history k)
    {d : Nat} (hd : d≤1) : s++d::u ∈ history (n+(k+1)) := by
  obtain ⟨a,b⟩ := (shapes_law n s).mp hs
  obtain ⟨c,f⟩ := (shapes_law k u).mp hu
  apply (shapes_law _ _).mpr
  unfold eqN total at *
  refine ⟨by rw [List.length_append,List.length_cons,a,c],?_⟩
  intro y g
  rcases List.mem_append.mp g with e|e
  · exact b y e
  · exact (bit_split _ _).mpr ⟨hd,f⟩ y e

private theorem price_flip {s a : Row} (p : s.length=a.length) (w : Nat) (z u : Row) :
    assess (a++w::z) (s++1::u)=w+assess (a++w::z) (s++0::u) := by
  induction a generalizing s with
  | nil =>
    have k := List.length_eq_zero_iff.mp p
    subst s
    simp [assess,Nat.two_mul,Nat.add_assoc]
  | cons i a ih =>
    cases s with
    | nil => simp at p
    | cons y s =>
      rw [List.length_cons,List.length_cons] at p
      have g := ih (Nat.succ.inj p)
      simp only [List.cons_append,assess]
      omega

theorem difference_law : DifferenceLaw := by
  intro b k a w z s u h hs hu
  change Given b k=a++w::z at h
  have p := line_count b k
  rw [h,List.length_append,List.length_cons] at p
  unfold Replies Bill
  rw [←p,h]
  refine ⟨inserted hs hu (hd:=(by decide : 0≤1)),inserted hs hu (hd:=Nat.le_refl _),?_,?_⟩
  · apply positive_charge (b:=b) (k:=k)
    rw [h]
    simp
  · exact price_flip ((shapes_law _ _).mp hs).1 _ _ _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
theorem forty_two_law : FortyTwoLaw := by
  refine ⟨(by decide : 512<2450),rfl,?_⟩
  change number (Ways 512 1 42)=8
  rfl

end CallSheet
