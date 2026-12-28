import LineItems

/-! The first reader keeps an exact number of bits. One load per (total, observed header). -/
namespace OnePast
open RunNames LineItems

abbrev Matrix := Nat → View
def allMatrix (p : Matrix → Prop) := ∀ f,p f
def someMatrix (p : Matrix → Prop) := ∃ f,p f
def addUp (v : View) : Nat → Nat
  | 0 => 0
  | i+1 => addUp v i + v i

def splitPairs (v : View) : Nat → Nat
  | 0 => 0
  | i+1 => splitPairs v i + addUp v i * v i

def minus (a b : Nat) := a-b
def times (a b : Nat) := a*b
def quotient (a b : Nat) := a/b
def residue (a b : Nat) := a%b
def under (a b : Nat) := decide (a<b)

def LiveGroups : Nat → View → Prop :=
fun n c => allN (fun i => implies (ltN i n) (ltN zero (c i)))

def Up : Nat → Nat :=
fun x => choose (sameN x zero) zero one

def Partial : Nat → Nat → Nat :=
fun s x => choose (under x s) (Up x) zero

def Need : Nat → Nat → Nat :=
fun s m => addN (quotient m s) (Up (residue m s))

def Square : Nat → Nat :=
fun m => times m m

def Best : Nat → Nat → Nat :=
fun s m => addN (times (quotient m s) (Square s)) (Square (residue m s))

def Loss : Nat → Nat → Nat :=
fun s m => quotient (minus (Square m) (Best s m)) two

def Used : Nat → View → Nat :=
fun h r => addUp (fun j => Up (r j)) h

def PartialCount : Nat → Nat → View → Nat :=
fun h s r => addUp (fun j => Partial s (r j)) h

def Squares : Nat → View → Nat :=
fun h r => addUp (fun j => Square (r j)) h

def Bounded : Nat → Nat → View → Prop :=
fun h s r => allN (fun j => implies (ltN j h) (leN (r j) s))

def Run : Nat → Nat → Nat → View :=
fun s m l j => choose (under j l) zero
  (choose (under j (addN l (quotient m s))) s
    (choose (sameN j (addN l (quotient m s))) (residue m s) zero))

def Demand : Nat → Nat → View → Nat :=
fun n s c => addUp (fun i => Need s (c i)) n

def Packed : Nat → View → Matrix :=
fun s c i => Run s (c i) (Demand i s c)

def Report : Nat → Nat → Nat → View → Matrix → Prop :=
fun n h s c p => both (LiveGroups n c) (both
  (allN (fun i => implies (ltN i n) (both (eqN (addUp (p i) h) (c i)) (Bounded h s (p i)))))
  (allN (fun j => implies (ltN j h)
    (leN (addUp (fun i => Up (p i j)) n) one))))

def Heads : Nat → Nat → Matrix → Nat :=
fun n h p => addUp (fun i => Used h (p i)) n

def Exposed : Nat → Nat → Matrix → Nat :=
fun n h p => addUp (fun i => splitPairs (p i) h) n

def Floor : Nat → Nat → View → Nat :=
fun n s c => addUp (fun i => Loss s (c i)) n

def Possible : Nat → Nat → Nat → View → Prop :=
fun n h s c => someMatrix (fun p => Report n h s c p)

def Private : Nat → Nat → Nat → View → Prop :=
fun n h s c => someMatrix (fun p => both (Report n h s c p) (eqN (Exposed n h p) zero))

def Tight : Nat → Nat → Nat → Matrix → Prop :=
fun n h s p => allN (fun i => implies (ltN i n)
  (leN (PartialCount h s (p i)) one))

def Binary : Nat → Nat → Nat → View → Prop :=
fun n b k c => both (leN k b) (Possible n (power k) (power (minus b k)) c)

def Quiet : Nat → Nat → Nat → View → Prop :=
fun n b k c => both (leN k b) (Private n (power k) (power (minus b k)) c)

def Mark : Nat → Nat → Nat :=
fun x y => choose (sameN x y) one zero

def Hits : Nat → View → View :=
fun m f j => addUp (fun x => Mark (f x) j) m

def Differences : Nat → View → Nat :=
fun m f => addUp (fun x => minus x (Hits x f (f x))) m

def Letters : Nat → Nat → Nat → View → Matrix → Matrix → Prop :=
fun n h s c u v => both (LiveGroups n c) (both
  (allN (fun i => implies (ltN i n) (allN (fun x => implies (ltN x (c i))
    (both (ltN (u i x) h) (ltN (v i x) s))))))
  (allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
    implies (ltN i n) (implies (ltN j n) (implies (ltN x (c i)) (implies (ltN y (c j))
    (implies (eqN (u i x) (u j y)) (both (eqN i j) (implies (eqN (v i x) (v j y)) (eqN x y)))))))))))))

def Loads : View → Matrix → Matrix :=
fun c u i => Hits (c i) (u i)

def Seen : Nat → View → Matrix → Nat :=
fun n c u => addUp (fun i => Differences (c i) (u i)) n

def Give : Nat → View → Matrix :=
fun s c i x => addN (Demand i s c) (quotient x s)

def Keep : Nat → Matrix :=
fun s _ x => residue x s

def NeedLaw : Prop :=
allN (fun s => allN (fun m => allN (fun h =>
  implies (ltN zero s) (iffP (leN (Need s m) h) (leN m (times h s))))))

def PairLaw : Prop :=
allN (fun h => allMap (fun r =>
  eqN (Square (addUp r h)) (addN (Squares h r) (times two (splitPairs r h)))))

def HeadLaw : Prop :=
allN (fun h => allN (fun s => allMap (fun r =>
  implies (ltN zero s) (implies (Bounded h s r)
    (leN (Need s (addUp r h)) (Used h r))))))

def SquareLaw : Prop :=
allN (fun h => allN (fun s => allMap (fun r =>
  implies (ltN zero s) (implies (Bounded h s r)
    (both (leN (Squares h r) (Best s (addUp r h)))
    (iffP (eqN (Squares h r) (Best s (addUp r h))) (leN (PartialCount h s r) one)))))))

def RunLaw : Prop :=
allN (fun h => allN (fun s => allN (fun m => allN (fun l =>
  implies (ltN zero s) (implies (leN (addN l (Need s m)) h)
    (both (Bounded h s (Run s m l)) (both (eqN (addUp (Run s m l) h) m)
    (both (eqN (Used h (Run s m l)) (Need s m)) (eqN (Squares h (Run s m l)) (Best s m))))))))))

def PriceLaw : Prop :=
allN (fun s => allN (fun m =>
  implies (ltN zero s) (eqN (Square m) (addN (Best s m) (times two (Loss s m))))))

def ZeroLaw : Prop :=
allN (fun s => allN (fun m =>
  implies (ltN zero s) (iffP (eqN (Loss s m) zero) (leN m s))))

def RowLaw : Prop :=
allN (fun h => allN (fun s => allMap (fun r =>
  implies (ltN zero s) (implies (Bounded h s r)
    (both (leN (Loss s (addUp r h)) (splitPairs r h))
    (iffP (eqN (splitPairs r h) (Loss s (addUp r h))) (leN (PartialCount h s r) one)))))))

def SharingLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun p =>
  implies (Report n h s c p) (leN (Heads n h p) h))))))

def NecessaryLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun p =>
  implies (ltN zero s) (implies (Report n h s c p)
    (both (leN (Demand n s c) (Heads n h p)) (leN (Floor n s c) (Exposed n h p)))))))))

def EqualLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun p =>
  implies (ltN zero s) (implies (Report n h s c p)
    (iffP (eqN (Exposed n h p) (Floor n s c)) (Tight n h s p))))))))

def ConstructionLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (implies (LiveGroups n c) (implies (leN (Demand n s c) h)
    (both (Report n h s c (Packed s c)) (both (eqN (Heads n h (Packed s c)) (Demand n s c))
      (eqN (Exposed n h (Packed s c)) (Floor n s c))))))))))

def ExactLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (iffP (Possible n h s c)
    (both (LiveGroups n c) (leN (Demand n s c) h)))))))

def PrivateLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (iffP (Private n h s c)
    (both (LiveGroups n c) (both (leN n h) (Bounded n s c))))))))

def BinaryLaw : Prop :=
allN (fun n => allN (fun b => allN (fun k => allMap (fun c =>
  iffP (Binary n b k c)
    (both (leN k b) (both (LiveGroups n c) (leN (Demand n (power (minus b k)) c) (power k))))))))

def QuietLaw : Prop :=
allN (fun n => allN (fun b => allN (fun k => allMap (fun c =>
  iffP (Quiet n b k c) (both (leN k b)
    (both (LiveGroups n c) (both (leN n (power k)) (Bounded n (power (minus b k)) c))))))))

def ObservationLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun u => allMatrix (fun v =>
  implies (Letters n h s c u v) (Report n h s c (Loads c u))))))))

def DifferenceLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun u => allMatrix (fun v =>
  implies (Letters n h s c u v)
    (eqN (Seen n c u) (Exposed n h (Loads c u)))))))))

def UnavoidableLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c => allMatrix (fun u => allMatrix (fun v =>
  implies (ltN zero s) (implies (Letters n h s c u v)
    (both (leN (Floor n s c) (Seen n c u))
      (iffP (eqN (Seen n c u) (Floor n s c)) (Tight n h s (Loads c u)))))))))))

def WriteLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (implies (LiveGroups n c) (implies (leN (Demand n s c) h)
    (both (Letters n h s c (Give s c) (Keep s)) (eqN (Seen n c (Give s c)) (Floor n s c)))))))))

def WidthLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (iffP (Possible n h s c)
    (someMatrix (fun u => someMatrix (fun v => Letters n h s c u v))))))))

def NoSplitLaw : Prop :=
allN (fun n => allN (fun h => allN (fun s => allMap (fun c =>
  implies (ltN zero s) (iffP (Private n h s c)
    (someMatrix (fun u => someMatrix (fun v => both (Letters n h s c u v) (eqN (Seen n c u) zero)))))))))



private theorem sum_step (f : View) (n : Nat) : addUp f (n+1)=addUp f n+f n := rfl

private theorem pieces (s m : Nat) (hs : 0<s) :
    m = m/s*s + m%s ∧ m%s<s := by
  exact ⟨by rw [Nat.mul_comm,Nat.div_add_mod],Nat.mod_lt _ hs⟩

private theorem up_ok (x : Nat) : (x=0 ∧ Up x=0) ∨ (0<x ∧ Up x=1) := by
  by_cases e : x=0
  · subst x;exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨by omega,by simp [Up,choose,sameN,e,zero,one]⟩

theorem need_law : NeedLaw := by
  intro s m h hs
  unfold ltN zero at hs
  have t := pieces s m hs
  have v := up_ok (m%s)
  unfold iffP Need leN residue quotient addN times
  constructor
  · intro l
    by_cases z : m%s=0
    · have c := Nat.mul_le_mul_right s (show m/s≤h by omega);omega
    · have c := Nat.mul_le_mul_right s (show m/s+1≤h by omega)
      rw [Nat.add_mul,Nat.one_mul] at c
      omega
  · intro l
    have c : m/s≤h := by
      by_cases x : m/s≤h
      · exact x
      · have j := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_le x) hs;omega
    by_cases z : m%s=0
    · omega
    · by_cases w : m/s=h
      · rw [w] at t;omega
      · omega

theorem pair_law : PairLaw := by
  intro h r
  unfold eqN Square Squares addN times two
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [sum_step r,sum_step (fun j => Square (r j)),splitPairs]
    have k (x y : Nat) : (x+y)*(x+y)=x*x+y*y+2*(x*y) := by grind
    rw [k,ih,Nat.mul_add]
    unfold Square times
    omega

theorem head_law : HeadLaw := by
  intro h s r hs legal
  apply (need_law _ _ _ hs).mpr
  unfold Bounded allN implies leN ltN at legal
  unfold leN Used times
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    have p := ih (fun i hi => legal i (by omega))
    have l := legal h (by omega)
    rw [sum_step r,sum_step (fun j => Up (r j)),Nat.add_mul]
    rcases up_ok (r h) with ⟨e,y⟩|⟨e,y⟩
    · rw [y,Nat.zero_mul];omega
    · rw [y,Nat.one_mul];omega

private theorem part_cases (x s : Nat) (h : x≤s) :
    ((x=0 ∨ x=s) ∧ Partial s x=0) ∨ (0<x ∧ x<s ∧ Partial s x=1) := by
  unfold Partial choose under
  by_cases k : x<s
  · simp only [k,decide_true,ite_true,true_and]
    have t := up_ok x
    omega
  · simp [k,zero]
    omega

private theorem qr {m s q r : Nat} (l : r<s) (e : m=q*s+r) :
    m/s=q ∧ m%s=r := by
  have p : m/s=q := Nat.div_eq_of_lt_le (by omega)
    (by rw [Nat.add_mul,Nat.one_mul];omega)
  have z := (pieces s m (by omega)).1
  rw [p] at z
  exact ⟨p,by omega⟩

private theorem gain (m x s : Nat) (l : x≤s) (hs : 0<s) :
    Best s m+Square x ≤ Best s (m+x) ∧
      (Best s m+Square x=Best s (m+x) ↔ (m%s=0 ∨ x=0 ∨ x=s)) := by
  obtain ⟨e,t⟩ := pieces s m hs
  unfold Best addN times quotient residue Square
  unfold times
  by_cases k : m%s+x<s
  · obtain ⟨q,r⟩ := qr (m:=m+x) (q:=m/s) k (by omega)
    rw [q,r]
    have step (a b : Nat) : (a+b)*(a+b)=a*a+b*b+2*a*b := by grind
    rw [step]
    have z : 2*(m%s)*x=0 ↔ m%s=0 ∨ x=0 := by simp [Nat.mul_eq_zero]
    omega
  · let rem := m%s+x-s
    have lt : rem<s := by unfold rem;omega
    obtain ⟨q,r⟩ := qr (m:=m+x) (q:=m/s+1) lt
      (by rw [Nat.add_mul,Nat.one_mul];unfold rem;omega)
    rw [q,r,Nat.add_mul,Nat.one_mul]
    have identity (k u v : Nat) : (k+u+v)*(k+u+v)+k*k =
        (k+u)*(k+u)+(k+v)*(k+v)+2*v*u := by grind
    have y := identity rem (s-x) (s-m%s)
    have a : rem+(s-x)=m%s := by unfold rem;omega
    have b : rem+(s-m%s)=x := by unfold rem;omega
    have c : rem+(s-x)+(s-m%s)=s := by unfold rem;omega
    rw [c,a,b] at y
    have z : 2*(s-m%s)*(s-x)=0 ↔ s-m%s=0 ∨ s-x=0 := by simp [Nat.mul_eq_zero]
    omega

private theorem part_rem (h s : Nat) (r : View) (hs : 0<s)
    (p : Bounded h s r) (u : PartialCount h s r≤1) :
    (addUp r h)%s=0 ↔ PartialCount h s r=0 := by
  unfold Bounded allN implies leN ltN at p
  unfold PartialCount at u ⊢
  induction h with
  | zero => simp [addUp]
  | succ h ih =>
    rw [sum_step] at u
    have v := part_cases (r h) s (p h (by omega))
    have w := ih (fun i hi => p i (by omega)) (by omega)
    rw [sum_step r,sum_step (fun j => Partial s (r j))]
    obtain ⟨e,x⟩ := pieces s (addUp r h) hs
    rcases v with ⟨l,t⟩|⟨i,j,t⟩
    · rcases l with a|a
      · rw [t,Nat.add_zero,a,Nat.add_zero];exact w
      · rw [t,Nat.add_zero,a,Nat.add_mod_right];exact w
    · have z : addUp r h%s=0 := w.mpr (by omega)
      have eq := (qr (m:=addUp r h+r h) (q:=addUp r h/s) j (by omega)).2
      omega

theorem square_law : SquareLaw := by
  intro h s r hs p
  unfold ltN zero at hs
  unfold both iffP leN eqN one
  induction h with
  | zero =>
    simp [Squares,addUp,PartialCount,Square,Best,residue,quotient,times,addN]
  | succ h ih =>
    have old : Bounded h s r := fun i hi => p i (Nat.lt_succ_of_lt hi)
    have last : r h≤s := p h (Nat.lt_succ_self h)
    have t := gain (addUp r h) (r h) s last hs
    have step : Squares (h+1) r=Squares h r+Square (r h) := rfl
    have each : PartialCount (h+1) s r=PartialCount h s r+Partial s (r h) := rfl
    rw [step,sum_step r,each]
    obtain ⟨l,u⟩ := ih old
    have v := part_cases (r h) s last
    by_cases b : PartialCount h s r≤1
    · have w := part_rem h s r hs old b
      omega
    · omega

private theorem run_head {s m l j : Nat} (h : j<l) : Run s m l j=0 := by
  simp [Run,under,h,choose,zero]

private theorem run_mid {s m l j : Nat} (h : l≤j) (z : j<l+m/s) : Run s m l j=s := by
  simp [Run,under,Nat.not_lt_of_le h,choose,addN,quotient,z]

private theorem run_end (s m l : Nat) : Run s m l (l+m/s)=m%s := by
  have h : ¬ l+m/s<l := Nat.not_lt_of_le (Nat.le_add_right _ _)
  simp [Run,under,h,choose,addN,sameN,residue,quotient]

private theorem run_past {s m l j : Nat} (h : l+m/s<j) : Run s m l j=0 := by
  have u : ¬ j<l := Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right l (m/s)) (Nat.le_of_lt h))
  simp [Run,under,choose,addN,sameN,quotient,zero,u,Nat.not_lt_of_le (Nat.le_of_lt h),Nat.ne_of_gt h]

private theorem run_sum {s m l h : Nat} (f : View) (hf : f 0=0) (len : l+Need s m≤h) :
    addUp (fun j => f (Run s m l j)) h=m/s*f s+f (m%s) := by
  let g := fun j => f (Run s m l j)
  have blank (k : Nat) (a : k≤l) : addUp g k=0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have z : g k=0 := by unfold g;rw [run_head a,hf]
      rw [sum_step g k,z,ih (by omega)]
  have prefixSum (k : Nat) (a : k≤m/s) : addUp g (l+k)=k*f s := by
    induction k with
    | zero => rw [Nat.add_zero,blank _ (Nat.le_refl _),Nat.zero_mul]
    | succ k ih =>
      have z : g (l+k)=f s := by
        unfold g;rw [run_mid (by omega) (by omega)]
      rw [← Nat.add_assoc,sum_step g (l+k),z,ih (by omega),Nat.add_mul,Nat.one_mul]
  have tail (k : Nat) : addUp g (l+m/s+1+k)=m/s*f s+f (m%s) := by
    induction k with
    | zero =>
      have q : g (l+m/s)=f (m%s) := by unfold g;rw [run_end]
      rw [Nat.add_zero,sum_step g (l+m/s),q,prefixSum _ (Nat.le_refl _)]
    | succ k ih =>
      have z : g (l+m/s+1+k)=0 := by unfold g;rw [run_past (by omega),hf]
      rw [← Nat.add_assoc,sum_step g (l+m/s+1+k),z,ih,Nat.add_zero]
  change addUp g h=_
  unfold Need addN quotient residue at len
  have pos := up_ok (m%s)
  by_cases e : h=l+m/s
  · have zeroR : m%s=0 := by omega
    rw [e,prefixSum _ (Nat.le_refl _),zeroR,hf,Nat.add_zero]
  · rw [show h=l+m/s+1+(h-(l+m/s+1)) by omega]
    exact tail _

theorem run_law : RunLaw := by
  intro h s m l hs len
  change 0<s at hs
  change l+Need s m≤h at len
  have v := pieces s m hs
  refine ⟨?_,?_,?_,?_⟩
  · intro j _
    change Run s m l j≤s
    unfold Run choose under addN sameN quotient residue zero
    split <;> first | omega | skip
    split <;> first | omega | skip
    split <;> omega
  · exact Eq.trans (run_sum (fun x => x) rfl len) v.1.symm
  · have u : Up s=1 := by have p := up_ok s;omega
    unfold eqN Used Need quotient residue addN
    rw [run_sum Up rfl len,u,Nat.mul_one]
  · exact run_sum Square rfl len

theorem price_law : PriceLaw := by
  intro s m hs
  let h := Need s m
  let r := Run s m 0
  have f := run_law h s m 0 hs (show 0+h≤h from by omega)
  have a : addUp r h=m := f.2.1
  have b : Squares h r=Best s m := f.2.2.2
  have p := pair_law h r
  unfold eqN addN two times at p
  dsimp only at p
  rw [a,b] at p
  unfold eqN addN Loss two times quotient minus
  omega

private theorem at_most (s m : Nat) (hs : 0<s) : Best s m≤m*s := by
  have v := pieces s m hs
  have l : m*s=(m/s*s+m%s)*s := congrArg (fun z => z*s) v.1
  have r := Nat.mul_le_mul_left (m%s) (Nat.le_of_lt v.2)
  unfold Best Square addN residue quotient times
  rw [l,Nat.add_mul,Nat.mul_assoc]
  omega

theorem zero_law : ZeroLaw := by
  intro s m hs
  have p := price_law s m hs
  unfold iffP eqN leN zero
  unfold ltN zero at hs
  unfold eqN Square addN two times at p
  constructor
  · intro q
    by_cases u : m≤s
    · exact u
    · have z := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le u) (show 0<m by omega)
      have t := at_most s m hs
      omega
  · intro l
    by_cases e : m=s
    · subst m
      obtain ⟨q,r⟩ := qr (m:=s) (q:=1) hs (by omega)
      unfold Best addN times Square residue quotient at p
      unfold times at p
      rw [q,r,Nat.one_mul,Nat.zero_mul,Nat.add_zero] at p
      omega
    · have lt : m<s := by omega
      unfold Best addN times Square residue quotient at p
      unfold times at p
      rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.zero_mul,Nat.zero_add] at p
      omega

theorem row_law : RowLaw := by
  intro h s r hs leg
  have e := pair_law h r
  have p := price_law s (addUp r h) hs
  have z := square_law h s r hs leg
  unfold both leN eqN iffP at z ⊢
  unfold eqN addN times two at e p
  omega

private theorem sums {n : Nat} {r t : View} (p : ∀ i,i<n → r i≤t i) :
    addUp r n≤addUp t n ∧ (addUp r n=addUp t n ↔ ∀ i,i<n → r i=t i) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,⟨fun _ i h => by omega,fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (fun i hi => p i (by omega))
    have d := p n (Nat.lt_succ_self n)
    rw [sum_step r,sum_step t]
    refine ⟨by omega,?_,?_⟩
    · intro e i hi
      by_cases k : i=n
      · subst i;omega
      · exact v.mp (by omega) i (by omega)
    · intro h
      have l := v.mpr (fun i hi => h i (by omega))
      have w := h n (Nat.lt_succ_self n)
      omega

private theorem sum_eq {n : Nat} {r t : View} (p : ∀ i,i<n → r i=t i) :
    addUp r n=addUp t n := (sums (fun i h => Nat.le_of_eq (p i h))).2.mpr p

private theorem plus_sum (r t : View) (h : Nat) :
    addUp (fun i => r i+t i) h=addUp r h+addUp t h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [sum_step,sum_step r,sum_step t,ih];omega

private theorem sum_constant (n x : Nat) : addUp (fun _ => x) n=n*x := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    rw [sum_step,ih,Nat.add_mul,Nat.one_mul]

private theorem exchange (p : Matrix) (n h : Nat) :
    Heads n h p=addUp (fun j => addUp (fun i => Up (p i j)) n) h := by
  induction n with
  | zero =>
    change 0=addUp (fun _ => 0) h
    rw [sum_constant,Nat.mul_zero]
  | succ n ih =>
    change Heads n h p+Used h (p n)=
      addUp (fun j => addUp (fun i => Up (p i j)) n + Up (p n j)) h
    rw [plus_sum (fun j => addUp (fun i => Up (p i j)) n) (fun j => Up (p n j)),ih]
    rfl

theorem sharing_law : SharingLaw := by
  intro n h s c p r
  unfold leN
  rw [exchange]
  have w := (sums (n:=h) (r:=fun j => addUp (fun i => Up (p i j)) n) (t:=fun _ => 1)
    (fun j hj => r.2.2 j hj)).1
  rw [sum_constant,Nat.mul_one] at w
  exact w

private theorem price_each {n h s c p} (hs : 0<s) (r : Report n h s c p)
    (i : Nat) (hi : i<n) :
    Need s (c i)≤Used h (p i) ∧ Loss s (c i)≤splitPairs (p i) h ∧
    (splitPairs (p i) h=Loss s (c i) ↔ PartialCount h s (p i)≤1) := by
  obtain ⟨l,t⟩ := r.2.1 i hi
  unfold eqN at l
  rw [← l]
  exact ⟨head_law h s (p i) hs t,row_law h s (p i) hs t⟩

theorem necessary_law : NecessaryLaw := by
  intro n h s c p hs r
  exact ⟨(sums (n:=n) (r:=fun i => Need s (c i)) (t:=fun i=>Used h (p i))
    (fun i hi => (price_each hs r i hi).1)).1,
    (sums (n:=n) (r:=fun i => Loss s (c i)) (t:=fun i=>splitPairs (p i) h)
    (fun i hi => (price_each hs r i hi).2.1)).1⟩

theorem equal_law : EqualLaw := by
  intro n h s c p hs r
  have sum := (sums (n:=n) (r:=fun i => Loss s (c i)) (t:=fun i=>splitPairs (p i) h)
    (fun i hi => (price_each hs r i hi).2.1)).2
  constructor
  · intro e i hi
    exact (price_each hs r i hi).2.2.mp (sum.mp (Eq.symm e) i hi).symm
  · intro l
    exact (sum.mpr (fun i hi => ((price_each hs r i hi).2.2.mpr (l i hi)).symm)).symm

private theorem demand_step (n s : Nat) (c : View) :
    Demand (n+1) s c=Demand n s c+Need s (c n) := rfl

private theorem demand_mono {i n : Nat} (s : Nat) (c : View) (h : i≤n) :
    Demand i s c≤Demand n s c := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih => rw [demand_step];omega

private theorem packed_empty {s i j : Nat} {c : View}
    (l : Demand (i+1) s c≤j) : Packed s c i j=0 := by
  rw [demand_step] at l
  unfold Need addN quotient residue at l
  unfold Packed
  have t := up_ok (c i%s)
  by_cases e : j=Demand i s c+c i/s
  · rw [e,run_end];omega
  · exact run_past (by omega)

private theorem packed_unique (n s j : Nat) (c : View) :
    addUp (fun i => Up (Packed s c i j)) n≤1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [sum_step]
    by_cases h : j<Demand n s c
    · have z : Packed s c n j=0 := run_head h
      rw [z];exact ih
    · have z : addUp (fun i => Up (Packed s c i j)) n=addUp (fun _=>0) n := by
        apply sum_eq
        intro i l
        rw [packed_empty (Nat.le_trans (demand_mono s c (show i+1≤n from l)) (Nat.le_of_not_lt h))]
        rfl
      rw [z,sum_constant,Nat.mul_zero]
      have w := up_ok (Packed s c n j);omega

theorem construction_law : ConstructionLaw := by
  intro n h s c hs pos l
  have unit (i) (hi : i<n) :
      (Bounded h s (Packed s c i) ∧ addUp (Packed s c i) h=c i ∧
      Used h (Packed s c i)=Need s (c i) ∧ Squares h (Packed s c i)=Best s (c i)) :=
    run_law h s (c i) (Demand i s c) hs
      (Nat.le_trans (demand_mono s c (show i+1≤n from hi)) l)
  refine ⟨⟨pos,fun i hi => ⟨(unit i hi).2.1,(unit i hi).1⟩,fun j _ => packed_unique n s j c⟩,?_,?_⟩
  · unfold eqN Heads Demand
    exact sum_eq (fun i hi => (unit i hi).2.2.1)
  · unfold eqN Exposed Floor
    apply sum_eq
    intro i hi
    have e := pair_law h (Packed s c i)
    have p := price_law s (c i) hs
    change Square (addUp (Packed s c i) h) = Squares h (Packed s c i)+2*splitPairs (Packed s c i) h at e
    change Square (c i)=Best s (c i)+2*Loss s (c i) at p
    rw [(unit i hi).2.1,(unit i hi).2.2.2] at e
    omega

theorem exact_law : ExactLaw := by
  intro n h s c hs
  constructor
  · rintro ⟨p,r⟩
    exact ⟨r.1,Nat.le_trans (necessary_law n h s c p hs r).1 (sharing_law _ _ _ _ _ r)⟩
  · rintro ⟨l,b⟩
    exact ⟨_,(construction_law _ _ _ _ hs l b).1⟩

private theorem all_zero (n : Nat) (v : View) :
    addUp v n=0 ↔ ∀ i,i<n → v i=0 := by
  have h := (sums (n:=n) (r:=fun _ => 0) (t:=v) (fun _ _ => Nat.zero_le _)).2
  rw [sum_constant,Nat.mul_zero] at h
  exact ⟨fun e i hi => (h.mp e.symm i hi).symm,fun p => (h.mpr (fun i hi => (p i hi).symm)).symm⟩

private theorem positive_need {n c s} (p : LiveGroups n c) (hs : 0<s) :
    n≤Demand n s c := by
  have l : addUp (fun _ => 1) n≤Demand n s c := by
    apply (sums _).1
    intro i hi
    have v : 0<c i := p i hi
    by_cases w : 1≤Need s (c i)
    · exact w
    · have t : c i≤0*s := (need_law s (c i) 0 hs).mp (show Need s (c i)≤0 by omega)
      omega
  rw [sum_constant,Nat.mul_one] at l
  exact l

theorem private_law : PrivateLaw := by
  intro n h s c hs
  constructor
  · rintro ⟨p,r,z⟩
    have u : Demand n s c≤h := ((exact_law n h s c hs).mp ⟨p,r⟩).2
    have e : Floor n s c≤Exposed n h p := (necessary_law _ _ _ _ _ hs r).2
    have w : Floor n s c=0 := Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq z))
    refine ⟨r.1,Nat.le_trans (positive_need r.1 hs) u,?_⟩
    intro i hi
    exact (zero_law s (c i) hs).mp ((all_zero n (fun j => Loss s (c j))).mp w i hi)
  · rintro ⟨pos,count,fits⟩
    have d : Demand n s c≤addUp (fun _=>1) n := by
      apply (sums _).1
      intro i hi
      apply (need_law _ _ _ hs).mpr
      unfold leN times;rw [Nat.one_mul];exact fits i hi
    rw [sum_constant,Nat.mul_one] at d
    have z : Floor n s c=0 := (all_zero n (fun i => Loss s (c i))).mpr
      (fun i hi => (zero_law s (c i) hs).mpr (fits i hi))
    obtain ⟨p,_,e⟩ := construction_law n h s c hs pos (Nat.le_trans d count)
    exact ⟨_,p,Eq.trans e z⟩

theorem binary_law : BinaryLaw := by
  intro n b k c
  unfold iffP Binary both
  exact and_congr_right (fun _ => exact_law _ _ _ _ (Nat.pow_pos (by decide : 2>0)))

theorem quiet_law : QuietLaw := by
  intro n b k c
  unfold iffP Quiet both
  exact and_congr_right (fun _ => private_law _ _ _ _ (Nat.pow_pos (by decide : 2>0)))

private theorem mark_one (x y : Nat) : Mark x y=1 ↔ x=y := by
  simp [Mark,choose,sameN,one,zero]

private theorem mark_zero (x y : Nat) : Mark x y=0 ↔ x≠y := by
  simp [Mark,choose,sameN,one,zero]

private theorem mark_case (x y : Nat) : Mark x y=0 ∨ Mark x y=1 := by
  by_cases a : x=y
  · exact .inr ((mark_one x y).mpr a)
  · exact .inl ((mark_zero x y).mpr a)

private theorem single (n : Nat) (f : View) (j : Nat) (p : j<n) :
    addUp (fun i => Mark j i*f i) n=f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_step]
    by_cases e : j=n
    · subst j
      have z : addUp (fun i => Mark n i*f i) n=0 := by
        apply (all_zero _ _).mpr
        intro i l
        rw [(mark_zero n i).mpr (by omega),Nat.zero_mul]
      rw [z,(mark_one n n).mpr rfl,Nat.one_mul,Nat.zero_add]
    · rw [ih (by omega),(mark_zero j n).mpr e,Nat.zero_mul,Nat.add_zero]

private theorem mark_sum (n j : Nat) (p : j<n) : addUp (Mark j) n=1 := by
  simpa using single n (fun _ => 1) j p

private theorem sum_exchange (n m : Nat) (f : Matrix) :
    addUp (fun i => addUp (f i) m) n=addUp (fun j => addUp (fun i => f i j) n) m := by
  induction n with
  | zero =>
    change 0=addUp (fun _ => 0) m
    rw [sum_constant,Nat.mul_zero]
  | succ n ih =>
    rw [sum_step,ih]
    exact (plus_sum (fun j => addUp (fun i => f i j) n) (f n) m).symm

private theorem at_one {n : Nat} {f : View} (p : ∀ i,i<n → f i≤1)
    (u : ∀ i j,i<n → j<n → 0<f i → 0<f j → i=j) : addUp f n≤1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [sum_step]
    by_cases z : f n=0
    · rw [z,Nat.add_zero]
      exact ih (fun i l => p i (by omega)) (fun i j l k => u i j (by omega) (by omega))
    · have w : addUp f n=0 := by
        apply (all_zero _ _).mpr
        intro i hi
        by_cases e : f i=0
        · exact e
        · have a := u i n (by omega) (by omega) (by omega) (by omega)
          omega
      rw [w,Nat.zero_add];exact p _ (by omega)

private theorem hit_exists {f : View} {n j : Nat} (p : 0<Up (Hits n f j)) :
    ∃ i,i<n ∧ f i=j := by
  by_cases w : ∃ i,i<n ∧ f i=j
  · exact w
  · have z : Hits n f j=0 := by
      apply (all_zero _ _).mpr
      exact fun i l => (mark_zero _ _).mpr (fun e => w ⟨i,l,e⟩)
    rw [z] at p
    exact False.elim (Nat.lt_irrefl 0 p)

private theorem hits_sum {f : View} {m h : Nat} (p : ∀ i,i<m → f i<h) :
    addUp (Hits m f) h=m := by
  have w := sum_exchange m h (fun i => Mark (f i))
  have a : addUp (fun i => addUp (Mark (f i)) h) m=addUp (fun _=>1) m :=
    sum_eq (fun i hi => mark_sum _ _ (p i hi))
  rw [sum_constant,Nat.mul_one] at a
  exact w.symm.trans a

private theorem hit_cap {f g : View} {s m : Nat} (j : Nat) (p : ∀ i,i<m → g i<s)
    (u : ∀ x y,x<m → y<m → f x=f y → g x=g y → x=y) :
    Hits m f j≤s := by
  let a : Matrix := fun x k => Mark (g x) k*Mark (f x) j
  have row (x) (l : x<m) : addUp (a x) s=Mark (f x) j :=
    single s (fun _ => Mark (f x) j) (g x) (p x l)
  have col (k) : addUp (fun x => a x k) m≤1 := by
    apply at_one
    · intro i _
      unfold a
      rcases mark_case (g i) k with e|e <;> rw [e] <;>
        have t := mark_case (f i) j <;> simp <;> omega
    · intro x y l t e v
      unfold a at e v
      have mul (a b : Nat) (h : 0<a*b) : 0<a ∧ 0<b := by
        by_cases p : a=0
        · simp [p] at h
        by_cases q : b=0
        · simp [q] at h
        omega
      obtain ⟨g1,f1⟩ := mul _ _ e
      obtain ⟨g2,f2⟩ := mul _ _ v
      have yes (m n : Nat) (q : 0<Mark m n) : m=n :=
        (mark_one m n).mp (by have old := mark_case m n;omega)
      exact u x y l t ((yes _ _ f1).trans (yes _ _ f2).symm)
        ((yes _ _ g1).trans (yes _ _ g2).symm)
  have eq : addUp (fun x => addUp (a x) s) m=Hits m f j := sum_eq row
  have upper := (sums (n:=s) (r:=fun k => addUp (fun x => a x k) m) (t:=fun _=>1)
                  (fun k _ => col k)).1
  rw [← sum_exchange m s a,eq,sum_constant,Nat.mul_one] at upper
  exact upper

theorem observation_law : ObservationLaw := by
  intro n h s c u v p
  obtain ⟨pos,r,ok⟩ := p
  refine ⟨pos,?_,?_⟩
  · intro i hi
    refine ⟨hits_sum (f:=u i) (fun x hx => (r i hi x hx).1),?_⟩
    intro j _
    exact hit_cap (f:=u i) (g:=v i) j (fun x hx => (r i hi x hx).2)
      (fun x y l t e => (ok i i x y hi hi l t e).2)
  · intro j _
    apply at_one
    · intro i _
      have u := up_ok (Loads c u i j)
      omega
    · intro i k hi hk l t
      obtain ⟨x,hx,e⟩ := hit_exists (n:=c i) (f:=u i) (j:=j) l
      obtain ⟨y,hy,w⟩ := hit_exists (n:=c k) (f:=u k) (j:=j) t
      exact (ok i k x y hi hk hx hy (e.trans w.symm)).1

private theorem square_step {m h : Nat} {f : View} (l : f m<h) :
    Squares h (Hits (m+1) f)=Squares h (Hits m f)+(2*Hits m f (f m)+1) := by
  let g : View := fun i => 2*Hits m f i+1
  have u (i) (k : i<h) : Square (Hits (m+1) f i)=
      Square (Hits m f i)+Mark (f m) i*g i := by
    have t : Hits (m+1) f i=Hits m f i+Mark (f m) i := rfl
    rw [t]
    unfold g Square times
    rcases mark_case (f m) i with d|d <;> rw [d] <;> grind
  let a : View := fun i => Square (Hits m f i)
  let b : View := fun i => Mark (f m) i*g i
  have eq : Squares h (Hits (m+1) f)=addUp (fun i => a i+b i) h := sum_eq u
  have t : addUp b h=2*Hits m f (f m)+1 := single h g (f m) l
  rw [eq,plus_sum,t];rfl

private theorem count_before (m h : Nat) (f : View) (p : ∀ i,i<m → f i<h) :
    m*m = Squares h (Hits m f)+2*Differences m f := by
  induction m with
  | zero =>
    have t := pair_law h (Hits 0 f)
    change Square (addUp (Hits 0 f) h)=Squares h (Hits 0 f)+2*splitPairs (Hits 0 f) h at t
    rw [hits_sum p] at t
    change 0=Squares h (Hits 0 f)+2*splitPairs (Hits 0 f) h at t
    change 0=Squares h (Hits 0 f)+2*0
    omega
  | succ m ih =>
    have t := ih (fun i hi => p i (by omega))
    have u : Hits m f (f m) ≤ m := by
      have x := (sums (n:=m) (r:=fun i => Mark (f i) (f m)) (t:=fun _ => 1)
        (fun i _ => by have w := mark_case (f i) (f m);omega)).1
      rw [sum_constant,Nat.mul_one] at x
      exact x
    have y : Differences (m+1) f = Differences m f+(m-Hits m f (f m)) := rfl
    have v : (m+1)*(m+1)=m*m+2*m+1 := by grind
    rw [square_step (p m (by omega)),v,y]
    omega

theorem difference_law : DifferenceLaw := by
  intro n h s c u v p
  unfold eqN Seen Exposed Loads
  apply sum_eq
  intro i hi
  have l (x) (hx : x<c i) : u i x<h := (p.2.1 i hi x hx).1
  have x := count_before (c i) h (u i) l
  have t : Square (addUp (Hits (c i) (u i)) h)=Squares h (Hits (c i) (u i))+
      2*splitPairs (Hits (c i) (u i)) h := pair_law _ _
  rw [hits_sum l] at t
  unfold Square times at t
  omega

theorem unavoidable_law : UnavoidableLaw := by
  intro n h s c u v hs p
  have r := observation_law _ _ _ _ _ _ p
  have e : Seen n c u=Exposed n h (Loads c u) := difference_law _ _ _ _ _ _ p
  rw [e]
  exact ⟨(necessary_law _ _ _ _ _ hs r).2,equal_law _ _ _ _ _ hs r⟩

private theorem tally (s l m j : Nat) (hs : 0<s) :
    Hits m (fun x => l+x/s) j=Run s m l j := by
  induction m with
  | zero =>
    change 0=Run s 0 l j
    unfold Run choose quotient residue zero addN under
    simp;omega
  | succ m ih =>
    change Hits m (fun x => l+x/s) j+Mark (l+m/s) j=Run s (m+1) l j
    rw [ih]
    obtain ⟨e,k⟩ := pieces s m hs
    have lBound : l ≤ l+m/s := Nat.le_add_right _ _
    by_cases h : m%s+1<s
    · obtain ⟨u,v⟩ := qr (m:=m+1) (q:=m/s) h (by omega)
      unfold Mark Run quotient residue addN sameN choose under zero one
      rw [u,v]
      simp only [decide_eq_true_iff]
      repeat' first | split | omega
    · obtain ⟨u,v⟩ := qr (m:=m+1) (q:=m/s+1) hs
        (by rw [Nat.add_mul,Nat.one_mul];omega)
      unfold Mark Run quotient residue addN sameN choose under zero one
      rw [u,v]
      simp only [decide_eq_true_iff]
      repeat' first | split | omega

private theorem under_next {n s : Nat} {c : View} (hs : 0<s) (x : Nat) (hx : x<c n) :
    Give s c n x<Demand (n+1) s c := by
  have k : c n≤Need s (c n)*s := (need_law s (c n) _ hs).mp (Nat.le_refl _)
  have l := (Nat.div_lt_iff_lt_mul hs).mpr (Nat.lt_of_lt_of_le hx k)
  unfold Give addN quotient
  rw [demand_step]
  omega

private theorem route {n h s : Nat} {c : View} (hs : 0<s) (p : LiveGroups n c)
    (d : Demand n s c≤h) : Letters n h s c (Give s c) (Keep s) := by
  refine ⟨p,?_,?_⟩
  · intro i l x hx
    exact ⟨Nat.lt_of_lt_of_le (under_next (c:=c) (n:=i) hs x hx)
      (Nat.le_trans (demand_mono s c (show i+1≤n from l)) d),Nat.mod_lt _ hs⟩
  · intro i j x y _ _ hx hy e
    unfold eqN at e
    have a := under_next (c:=c) (n:=i) hs x hx
    have b := under_next (c:=c) (n:=j) hs y hy
    have c1 : Demand i s c≤Give s c i x := Nat.le_add_right _ _
    have c2 : Demand j s c≤Give s c j y := Nat.le_add_right _ _
    have ij : i=j := by
      by_cases q : i<j
      · have lt := demand_mono s c (show i+1≤j from q);omega
      by_cases t : j<i
      · have lt := demand_mono s c (show j+1≤i from t);omega
      omega
    refine ⟨ij,?_⟩
    subst j
    intro u
    have eq := Nat.add_left_cancel (show Demand i s c + x/s=Demand i s c + y/s from e)
    have m : x%s=y%s := u
    unfold eqN
    exact (Nat.div_add_mod x s).symm.trans (by rw [eq,m,Nat.div_add_mod])

private theorem loaded {n s h : Nat} {c : View} (hs : 0<s) :
    Exposed n h (Loads c (Give s c))=Exposed n h (Packed s c) := by
  have w (i) : Loads c (Give s c) i=Packed s c i := by
    funext j
    exact tally s (Demand i s c) (c i) j hs
  unfold Exposed
  apply sum_eq
  intro i _
  rw [w]

theorem write_law : WriteLaw := by
  intro n h s c hs l u
  have p := route (n:=n) (s:=s) (c:=c) (h:=h) hs l u
  have v := difference_law _ _ _ _ _ _ p
  have w := (construction_law _ _ _ _ hs l u).2.2
  exact ⟨p,Eq.trans v (Eq.trans (loaded hs) w)⟩

theorem width_law : WidthLaw := by
  intro n h s c hs
  constructor
  · intro p
    obtain ⟨l,u⟩ := (exact_law _ _ _ _ hs).mp p
    exact ⟨_,_,(write_law _ _ _ _ hs l u).1⟩
  · rintro ⟨u,v,p⟩
    exact ⟨_,observation_law _ _ _ _ _ _ p⟩

theorem no_split_law : NoSplitLaw := by
  intro n h s c hs
  constructor
  · rintro ⟨p,r,z⟩
    have d : Demand n s c≤h := ((exact_law _ _ _ _ hs).mp ⟨p,r⟩).2
    have low := (necessary_law _ _ _ _ _ hs r).2
    have t : Floor n s c=0 := Nat.eq_zero_of_le_zero (Nat.le_trans low (Nat.le_of_eq z))
    obtain ⟨u,w⟩ := write_law n h s c hs r.1 d
    exact ⟨_,_,u,Eq.trans w t⟩
  · rintro ⟨u,v,p,w⟩
    exact ⟨_,observation_law _ _ _ _ _ _ p,Eq.trans (Eq.symm (difference_law _ _ _ _ _ _ p)) w⟩

end OnePast
