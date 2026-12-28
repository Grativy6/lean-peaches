import BeforeGroups
import OmissionClock

/-! Compare the same review orders across two sheets.
    Use the complete set of rivals already examined, then restore the weight of each set. -/
namespace SameScore
open RunNames LineItems EveryQuote DecisionTime AllPairs OmissionClock

abbrev Pay := Mark → Nat
def eachPay (p : Pay → Prop) := ∀f,p f
def sumN : Nat → View → Nat
  | 0, _ => 0
  | n+1, f => sumN n f + f n
def splitPay : Nat → Pay → Nat
  | 0, f => f (fun _ => false)
  | n+1, f => splitPay n (fun s =>
      f (fun i => if i=n then false else s i) + f (fun i => if i=n then true else s i))

def Bill : Menu → Menu :=
fun d i x => andB (notB (sameN i zero)) (notB (d x (minus i one)))

def Rivals : Nat → Nat → Menu → Menu :=
fun t k d b j => Reads t (Bill d) (successor j) (Trim t k (Bill d) zero b)

def Early : View → Mark :=
fun r j => lower (r (successor j)) (r zero)

def TryFirst : Nat → Mark → View :=
fun m s => Probe (successor m) FirstOnly zero (fun j => s (minus j one))

def FitsInside : Nat → Mark → Mark → Bool :=
fun m a s => notB (anyIndex m (fun j => andB (a j) (notB (s j))))

def Accepts : Nat → Nat → Menu → Mark → Bool :=
fun n m g s => anyIndex n (fun b => FitsInside m (g b) s)

def Survives : Nat → Nat → Nat → Menu → View → Prop :=
fun t k m d r => Ends t k (successor m) (Bill d) r FirstOnly

def Keeps : Nat → Nat → Nat → Menu → Nat → Nat → Menu → Prop :=
fun m t k d h l e => allMap (fun r => implies (Order (successor m) r)
  (implies (Survives t k m d r) (Survives h l m e r)))

def Tests : Nat → Nat → Menu → Nat → Menu → Prop :=
fun m n g q c => allN (fun b => implies (ltN b n)
  (eqB (Accepts q m c (g b)) lit))

def Certificate : Nat → Nat → Menu → Nat → Menu → View → Prop :=
fun m n g q c w => allN (fun b => implies (ltN b n)
   (both (ltN (w b) q) (EveryQuote.Sub m (c (w b)) (g b))))

def Scope : Nat → Pay → Prop :=
fun m f => eachMark (fun s => eachMark (fun u =>
   implies (allN (fun j => implies (ltN j m) (eqB (s j) (u j)))) (eqN (f s) (f u))))

def Blank : View :=
fun _ => zero

def Fact : Nat → Nat :=
fun m => Count zero m Blank

def Schedule : Nat → Nat → View :=
fun m z => Unrank zero (successor m) Blank z

def Tally : Nat → Pay → Nat :=
fun m f => sumN (Fact (successor m)) (fun z => f (Early (Schedule m z)))

def Weight : Nat → Mark → Nat :=
fun m s => times (Fact (size m s)) (Fact (minus m (size m s)))

def Weighted : Nat → Pay → Nat :=
fun m f => splitPay m (fun s => times (Weight m s) (f s))

def PayIf : Bool → Nat :=
fun b => choose b one zero

def InBoth : Nat → Mark → Mark → Nat :=
fun m s u => size m (fun j => andB (s j) (u j))

def SameStats : Nat → Nat → Menu → Menu → Prop :=
fun n m g c =>
   both (allN (fun j => implies (ltN j m)
     (eqN (size n (fun b => g b j)) (size n (fun b => c b j)))))
   (allN (fun a => allN (fun b => implies (ltN a n) (implies (ltN b n)
     (eqN (InBoth m (g a) (g b)) (InBoth m (c a) (c b)))))))

def Blue : Menu :=
fun x j => bitIf (sameN x zero)
    (orB (sameN j zero) (orB (sameN j one) (sameN j four)))
    (bitIf (sameN x one) (orB (sameN j two) (sameN j three))
      (bitIf (sameN x two) (orB (sameN j one) (orB (sameN j two) (sameN j four)))
        (orB (sameN j three) (sameN j four))))

def Gold : Menu :=
fun x j => bitIf (sameN x zero)
    (orB (sameN j one) (orB (sameN j two) (sameN j three)))
    (bitIf (sameN x one) (orB (sameN j zero) (sameN j four)) (Blue x j))

def BlueOnly : Mark → Bool :=
fun s => andB (notB (s one)) (andB (s two) (andB (s three) (notB (s four))))

def GoldOnly : Mark → Bool :=
fun s => andB (s zero) (andB (notB (s one)) (andB (notB (s three)) (s four)))

def ApartBit : Bool → Bool → Bool :=
fun a b => andB a (notB b)

def Wins : Menu → Pay :=
fun d s => PayIf (Accepts four five d s)

def Joint : Bool → Bool → Pay :=
fun x y s => PayIf (andB (bitIf x (Accepts four five Blue s) (notB (Accepts four five Blue s)))
   (bitIf y (Accepts four five Gold s) (notB (Accepts four five Gold s))))

def At : Nat → Pay → Pay :=
fun b f s => times (PayIf (sameN (size five s) b)) (f s)

def Net : Nat :=
times two (times two six)

def Gross : Nat :=
addN Net (addN (times (successor six) (times two six)) (times two (Fact five)))

def InsideLaw : Prop :=
allN (fun m => eachMark (fun s => eachMark (fun u =>
  iffP (eqB (FitsInside m s u) lit) (EveryQuote.Sub m s u))))

def WitnessLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun g => eachMark (fun s =>
  iffP (eqB (Accepts n m g s) lit)
    (someN (fun b => both (ltN b n) (EveryQuote.Sub m (g b) s)))))))

def DecisionLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  implies (Order (successor m) r)
    (iffP (Survives t k m d r) (eqB (Accepts (Ways t k) m (Rivals t k d) (Early r)) lit)))))))

def ProbeLaw : Prop :=
allN (fun m => eachMark (fun s =>
  both (Order (successor m) (TryFirst m s))
    (allN (fun j => implies (ltN j m) (eqB (Early (TryFirst m s) j) (s j))))))

def SampleLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (Survives t k m d (TryFirst m s))
    (eqB (Accepts (Ways t k) m (Rivals t k d) s) lit))))))

def BreakLaw : Prop :=
allN (fun m => allN (fun t => allN (fun k => allMenu (fun d => allN (fun h => allN (fun l => allMenu (fun e => allN (fun b =>
  implies (ltN b (Ways t k))
   (both (Survives t k m d (TryFirst m (Rivals t k d b)))
    (iffP (deny (Survives h l m e (TryFirst m (Rivals t k d b))))
      (eqB (Accepts (Ways h l) m (Rivals h l e) (Rivals t k d b)) off)))))))))))

def BridgeLaw : Prop :=
allN (fun m => allN (fun t => allN (fun k => allMenu (fun d => allN (fun h => allN (fun l => allMenu (fun e =>
  iffP (Keeps m t k d h l e)
    (Tests m (Ways t k) (Rivals t k d) (Ways h l) (Rivals h l e)))))))))

def MapLaw : Prop :=
allN (fun m => allN (fun n => allMenu (fun g => allN (fun q => allMenu (fun c =>
  iffP (Tests m n g q c) (someMap (fun w => Certificate m n g q c w)))))))

def OrdersLaw : Prop :=
allN (fun m =>
  Enumerates zero (successor m) Blank)

def ScheduleLaw : Prop :=
allN (fun m =>
  both (allN (fun z => implies (ltN z (Fact (successor m)))
     (Order (successor m) (Schedule m z))))
   (allMap (fun r => implies (Order (successor m) r)
     (someN (fun z => both (ltN z (Fact (successor m)))
       (both (Agree (successor m) (Schedule m z) r)
         (allN (fun k => implies (ltN k (Fact (successor m)))
           (implies (Agree (successor m) (Schedule m k) r) (eqN z k))))))))))

def FactorLaw : Prop :=
allN (fun n =>
  eqN (Fact (successor n)) (times (Fact n) (successor n)))

def TimeLaw : Prop :=
allN (fun m => allN (fun z =>
  implies (ltN z (Fact (successor m)))
   (eqN (size m (Early (Schedule m z))) (Schedule m z zero))))

def WeightLaw : Prop :=
allN (fun m => eachPay (fun f =>
  implies (Scope m f) (eqN (Tally m f) (Weighted m f))))

def StatsLaw : Prop :=
SameStats four five Blue Gold

def TableLaw : Prop :=
eachMark (fun s =>
  both (eqB (Accepts (Ways four one) five (Rivals four one Blue) s) (Accepts four five Blue s))
        (eqB (Accepts (Ways four one) five (Rivals four one Gold) s) (Accepts four five Gold s)))

def DifferenceLaw : Prop :=
eachMark (fun s =>
  both (eqB (ApartBit (Accepts four five Blue s) (Accepts four five Gold s)) (BlueOnly s))
        (eqB (ApartBit (Accepts four five Gold s) (Accepts four five Blue s)) (GoldOnly s)))

def ChangeLaw : Prop :=
allMap (fun r =>
  implies (Order six r)
    (both (iffP (both (Survives four one five Blue r) (deny (Survives four one five Gold r)))
             (eqB (BlueOnly (Early r)) lit))
          (iffP (both (Survives four one five Gold r) (deny (Survives four one five Blue r)))
             (eqB (GoldOnly (Early r)) lit))))

def TotalsLaw : Prop :=
both (eqN (Fact six) (times six (Fact five)))
    (both (eqN (Tally five (Wins Blue)) Gross) (eqN (Tally five (Wins Gold)) Gross))

def JointLaw : Prop :=
both (eqN (Tally five (Joint lit lit)) (minus Gross Net))
    (both (eqN (Tally five (Joint lit off)) Net)
      (both (eqN (Tally five (Joint off lit)) Net)
        (eqN (Tally five (Joint off off)) Gross)))

def StrataLaw : Prop :=
allN (fun b =>
  implies (ltN b six)
    (eqN (Tally five (At b (Wins Blue))) (Tally five (At b (Wins Gold)))))

private theorem any_iff (n : Nat) (p : Mark) :
    anyIndex n p=true ↔ ∃j,j<n ∧ p j=true := by
  induction n with
  | zero => simp [anyIndex]
  | succ n ih =>
    rw [anyIndex,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,h,on⟩|on)
      · exact ⟨j,by omega,on⟩
      · exact ⟨n,by omega,on⟩
    · rintro ⟨j,h,on⟩
      by_cases e : j=n
      · subst j;exact Or.inr on
      · exact Or.inl ⟨j,by omega,on⟩

theorem inside_law : InsideLaw := by
  intro m s u
  change (!anyIndex m (fun j => s j && !u j))=true ↔ ∀j,j<m → s j=true → u j=true
  rw [Bool.not_eq_true']
  have neg (b : Bool) : b=false ↔ ¬ b=true := by cases b <;> decide
  rw [neg,any_iff]
  simp only [Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · intro no j l y
    cases e : u j with
    | true => rfl
    | false => exact False.elim (no ⟨j,l,y,e⟩)
  · rintro a ⟨j,l,y,e⟩
    exact Bool.noConfusion ((a j l y).symm.trans e)

theorem witness_law : WitnessLaw := by
  intro n m g s
  exact Iff.trans (any_iff _ _) (exists_congr (fun _ => and_congr_right (fun _ => inside_law _ _ _)))

private theorem solo (t k m : Nat) (d : Menu) {b : Nat} (l : b<Ways t k) :
    Alone t k (m+1) (Bill d) FirstOnly 0 (Trim t k (Bill d) 0 b) := by
  have eq : Trim t k (Bill d) 0 b=card t k b := by
    funext j
    simp [Trim,Support,Bill,notB,andB,sameN,zero]
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · change size t (card t k b)≤k
    exact Nat.le_trans (Nat.le_of_eq (size_law t k b l)) (Nat.min_le_right _ _)
  · intro _ _ _;rfl
  · intro j _ ne _
    have x : j≠0 := Ne.symm ne
    simp [FirstOnly,sameN,eqB,off,zero,x]

theorem decision_law : DecisionLaw := by
  intro t k m d r ord
  have go := Iff.trans (DecisionTime.receipt_law t k (m+1) (Bill d) r FirstOnly ord)
    (compact_law _ _ _ _ _ _)
  have test := witness_law (Ways t k) m (Rivals t k d) (Early r)
  constructor
  · intro ok
    obtain ⟨b,l,_,early⟩ := (go.mp ok).2 0 (Nat.zero_lt_succ _) rfl
    apply test.mpr
    refine ⟨b,l,?_⟩
    intro j hj on
    have a := early (j+1) (Nat.succ_lt_succ hj) (show 0≠j+1 by omega)
      ((read_law _ _ _ _).mp on)
    change decide (r (j+1)<r 0)=true
    exact decide_eq_true a
  · intro ok
    obtain ⟨b,l,all⟩ := test.mp ok
    apply go.mpr
    constructor
    · intro a _ _
      exact ⟨0,Nat.zero_lt_succ _,rfl,fun _ _ _ => rfl⟩
    · intro i _ on
      have eq : i=0 := of_decide_eq_true on
      subst i
      refine ⟨b,l,solo t k m d l,?_⟩
      intro j lj ne yes
      cases j with
      | zero => exact False.elim (ne rfl)
      | succ j =>
        change r (j+1)<r 0
        exact of_decide_eq_true (all j (Nat.lt_of_succ_lt_succ lj) ((read_law _ _ _ _).mpr yes))

theorem probe_law : ProbeLaw := by
  intro m s
  refine ⟨AllPairs.order_law _ _,?_⟩
  intro j lj
  have test := AllPairs.probe_law (m+1) FirstOnly 0 (fun x => s (minus x one)) (j+1)
    (Nat.zero_lt_succ _) (Nat.succ_lt_succ lj) (show 0≠j+1 by omega)
  change decide (TryFirst m s (j+1)<TryFirst m s 0)=s j
  have e : TryFirst m s (j+1)<TryFirst m s 0 ↔ s j=true := by
    simpa [iffP,ltN,FirstOnly,TryFirst,sameN,both,eqB,off,lit,zero,minus,one,successor] using test
  simp only [e]
  cases s j <;> rfl

private theorem stable {n m : Nat} {s u : Mark} {g : Menu} (eq : ∀j,j<m → s j=u j)
    (yes : Accepts n m g s=true) : Accepts n m g u=true := by
  obtain ⟨b,l,h⟩ := (witness_law _ _ _ _).mp yes
  exact (witness_law _ _ _ _).mpr ⟨b,l,fun j hj on => Eq.trans (Eq.symm (eq j hj)) (h _ hj on)⟩

theorem sample_law : SampleLaw := by
  intro t k m d s
  obtain ⟨ord,agree⟩ := probe_law m s
  exact Iff.trans (decision_law _ _ _ _ _ ord)
    ⟨stable agree,stable (fun j hj => Eq.symm (agree j hj))⟩

theorem break_law : BreakLaw := by
  intro m t k d h l e b hb
  refine ⟨(sample_law _ _ _ _ _).mpr
    ((witness_law _ _ _ _).mpr ⟨b,hb,fun _ _ y => y⟩),?_⟩
  have eq := sample_law h l m e (Rivals t k d b)
  constructor
  · intro no
    change Accepts _ _ _ _=false
    cases z : Accepts (Ways h l) m (Rivals h l e) (Rivals t k d b) with
    | true => exact False.elim (no (eq.mpr z))
    | false => rfl
  · intro q yes
    exact Bool.noConfusion (Eq.trans (Eq.symm q) (eq.mp yes))

theorem bridge_law : BridgeLaw := by
  intro m t k d h l e
  constructor
  · intro keeps b hb
    exact (sample_law _ _ _ _ _).mp (keeps _ (probe_law m _).1 (break_law m t k d h l e b hb).1)
  · intro tests r ord old
    obtain ⟨b,hb,sub⟩ := (witness_law _ _ _ _).mp ((decision_law _ _ _ _ _ ord).mp old)
    obtain ⟨j,hj,inside⟩ := (witness_law _ _ _ _).mp (tests b hb)
    exact (decision_law _ _ _ _ _ ord).mpr ((witness_law _ _ _ _).mpr
      ⟨j,hj,fun i hi y => sub _ hi (inside _ hi y)⟩)

theorem map_law : MapLaw := by
  intro m n g q c
  constructor
  · intro tests
    have h : ∀b,∃j,b<n → j<q ∧ EveryQuote.Sub m (c j) (g b) := by
      intro b
      by_cases hb : b<n
      · obtain ⟨j,y⟩ := (witness_law _ _ _ _).mp (tests b hb)
        exact ⟨j,fun _ => y⟩
      · exact ⟨0,fun v => False.elim (hb v)⟩
    exact ⟨fun b => Classical.choose (h b),fun b => Classical.choose_spec (h b)⟩
  · rintro ⟨w,h⟩ b hb
    exact (witness_law _ _ _ _).mpr ⟨w b,h b hb⟩

theorem orders_law : OrdersLaw := by
  intro m
  exact OmissionClock.count_law _ _ _ ⟨fun _ _ => Nat.le_refl 0,fun _ _ _ _ => Nat.le_refl 0⟩

theorem schedule_law : ScheduleLaw := by
  intro m
  have all := orders_law m
  have e : addN zero (successor m)=successor m := Nat.zero_add _
  refine ⟨?_,?_⟩
  · intro z l
    have r := (all.1 z l).1
    rw [e] at r
    exact r
  · intro r ord
    have a : Allowed zero (successor m) Blank r := by
      refine ⟨?_,fun _ _ _ u => False.elim (Nat.not_lt_zero _ u),
        fun _ _ _ u => False.elim (Nat.not_lt_zero _ u)⟩
      rw [e];exact ord
    obtain ⟨i,l,yes,only⟩ := all.2 r a
    rw [e] at yes
    refine ⟨i,l,yes,?_⟩
    intro k hk agree
    exact only k hk (by rw [e];exact agree)

private theorem width (n : Nat) : Width zero Blank n=n+1 := by
  simp [Width,Blank,zero,successor,minus,addN]

theorem factor_law : FactorLaw := by
  intro n
  exact Eq.trans (OmissionClock.factor_law zero n Blank)
    (congrArg (times (Fact n)) (width n))

private theorem fact_succ (n : Nat) : Fact (n+1)=Fact n*(n+1) := factor_law n

private theorem sched (m z : Nat) :
    Schedule (m+1) z=Insert (m+1) (z%(m+2)) (Schedule m (z/(m+2))) := by
  change Insert (zero+(m+1)) (Blank (m+1)+z%(Width zero Blank (m+1)))
      (Schedule m (z/(Width zero Blank (m+1))))=_
  rw [width]
  simp only [Blank,zero,Nat.zero_add]

private theorem position (m p : Nat) (r : View) :
    Insert (m+1) p r 0=if r 0<p then r 0 else r 0+1 := by
  simp [OmissionClock.Insert,sameN,choose,Raise,ltBit,successor]

private theorem placed (m p : Nat) (r : View) :
    Early (Insert (m+1) p r) m=decide (p≤r 0) := by
  unfold Early lower successor zero
  rw [position]
  have atP : Insert (m+1) p r (m+1)=p := by simp [OmissionClock.Insert,sameN,choose]
  rw [atP]
  by_cases h : r 0<p
  · simp [h,show ¬p<r 0 by omega,show ¬p≤r 0 by omega]
  · simp [h,show p≤r 0 by omega,show p<r 0+1 by omega]

private theorem past (m p : Nat) (r : View) {j : Nat} (hj : j<m) :
    Early (Insert (m+1) p r) j=Early r j := by
  have shift : Insert (m+1) p r (j+1)=if r (j+1)<p then r (j+1) else r (j+1)+1 := by
    simp [OmissionClock.Insert,sameN,choose,Raise,ltBit,successor,Nat.ne_of_lt hj]
  unfold Early lower successor zero
  rw [position,shift]
  split <;> split <;> simp_all <;> omega

private theorem size_ext {s u : Mark} {m : Nat} (e : ∀i,i<m → s i=u i) :
    size m s=size m u := by
  induction m with
  | zero => rfl
  | succ m ih => rw [size,size,e m (Nat.lt_succ_self _),ih (fun i l => e i (Nat.lt_succ_of_lt l))]

theorem time_law : TimeLaw := by
  intro m z
  change z<Fact (m+1) → size m (Early (Schedule m z))=Schedule m z 0
  induction m generalizing z with
  | zero =>
    intro l;change z<1 at l
    have e : z=0 := by omega
    subst z;rfl
  | succ m ih =>
    intro l
    rw [fact_succ] at l
    have bind := ih (z/(m+2)) ((Nat.div_lt_iff_lt_mul (by omega)).mpr l)
    rw [sched,position,size,placed,size_ext (m:=m) (fun i l => past m (z%(m+2)) (Schedule m (z/(m+2))) l),bind]
    by_cases h : Schedule m (z/(m+2)) 0<z%(m+2)
    · simp [h,show ¬z%(m+2)≤Schedule m (z/(m+2)) 0 by omega]
    · simp [h,Nat.le_of_not_lt h]

private theorem sum_same (n : Nat) {a b : View} (e : ∀i,i<n → a i=b i) :
    sumN n a=sumN n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,sumN,ih (fun i l => e i (Nat.lt_succ_of_lt l)),e n (Nat.lt_succ_self _)]

private theorem joined (n k : Nat) (a : View) :
    sumN (n+k) a=sumN n a+sumN k (fun j => a (n+j)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,sumN,ih,sumN,Nat.add_assoc]

private theorem grouped (n k : Nat) (a : View) :
    sumN (n*k) a=sumN n (fun i => sumN k (fun j => a (i*k+j))) := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih => rw [Nat.succ_mul,joined,ih,sumN]

private theorem fixed_sum (n a : Nat) : sumN n (fun _ => a)=n*a := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,Nat.succ_mul]

private theorem two_costs {m q a b : Nat} {g : View} (l : q≤m)
    (prior : ∀i,i<q → g i=a) (after : ∀i,q≤i → i<m → g i=b) :
    sumN m g=q*a+(m-q)*b := by
  have first := sum_same q (b:=fun _ => a) prior
  have last := sum_same (m-q) (a:=fun i => g (q+i)) (b:=fun _ => b)
    (fun i hi => after _ (by omega) (by omega))
  have e := joined q (m-q) g
  rw [Nat.add_sub_of_le l,first,last,fixed_sum,fixed_sum] at e
  exact e

private def setOne (s : Mark) (m : Nat) (b : Bool) : Mark :=
  fun j => if j=m then b else s j

private def liftPay (m : Nat) (f : Pay) : Pay :=
  fun s => (size m s+1)*f (setOne s m true)+(m-size m s+1)*f (setOne s m false)

private theorem insert_pay {m p : Nat} {r : View} {f : Pay} (depends : Scope (m+1) f) :
    f (Early (Insert (m+1) p r))=f (setOne (Early r) m (decide (p≤r 0))) := by
  apply depends
  intro j l
  change j<m+1 at l
  by_cases e : j=m
  · subst j
    simpa [setOne,eqB] using placed m p r
  · simpa [setOne,eqB,e] using past m p r (j:=j) (by omega)

private theorem sum_lift (m : Nat) (f : Pay) (depends : Scope (m+1) f) :
    Tally (m+1) f=Tally m (liftPay m f) := by
  change sumN (Fact (m+2)) (fun z => f (Early (Schedule (m+1) z)))=_
  rw [fact_succ,grouped]
  apply sum_same
  intro z hz
  have time : size m (Early (Schedule m z))=Schedule m z 0 := time_law m z hz
  have bound : Schedule m z 0<m+1 := by
    have r := ((orders_law m).1 z hz).1.1
    have b : 0<addN zero (successor m) := by simp [addN,zero,successor]
    simpa [ltN,addN,zero,successor,Schedule] using r 0 b
  have key : ∀j,j<m+2 → f (Early (Schedule (m+1) (z*(m+2)+j)))=
      f (setOne (Early (Schedule m z)) m (decide (j≤Schedule m z 0))) := by
    intro j hj
    rw [sched,Nat.mul_comm z,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.mod_eq_of_lt hj,
        Nat.div_eq_of_lt hj,Nat.add_zero z,insert_pay depends]
  unfold liftPay
  rw [time,show m-Schedule m z 0+1=m+2-(Schedule m z 0+1) by omega]
  apply two_costs (by omega)
  · intro i hi
    rw [key i (by omega),decide_eq_true (show i≤Schedule m z 0 by omega)]
  · intro i hi u
    rw [key i u,decide_eq_false (show ¬i≤Schedule m z 0 by omega)]

private theorem lifted {m : Nat} {f : Pay} (scope : Scope (m+1) f) :
    Scope m (liftPay m f) := by
  intro s u e
  have both_values : ∀b,f (setOne s m b)=f (setOne u m b) := by
    intro b;apply scope
    intro j hj
    change j<m+1 at hj
    by_cases v : j=m
    · subst j;simp [setOne,eqB]
    · have eq : s j=u j := e j (by change j<m;omega)
      simp [eqB,setOne,v,eq]
  unfold liftPay eqN
  rw [show size m s=size m u from size_ext e,both_values true,both_values false]

private theorem split_same (m : Nat) (f g : Pay) (eq : ∀s,f s=g s) :
    splitPay m f=splitPay m g := by rw [funext eq]

private theorem weight_step (m : Nat) (f : Pay) :
    Weighted m (liftPay m f)=Weighted (m+1) f := by
  unfold Weighted times
  rw [splitPay]
  apply split_same
  intro s
  have e : ∀b,size m (setOne s m b)=size m s := by
    intro b;apply size_ext
    intro i hi;exact ite_eq_right (Nat.ne_of_lt hi)
  have t : size (m+1) (setOne s m true)=size m s+1 := by
    rw [size,e];simp [setOne]
  have u : size (m+1) (setOne s m false)=size m s := by
    rw [size,e];simp [setOne]
  have le : ∀n,size n s≤n := by
    intro n;induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [size];split <;> omega
  change Weight m s * liftPay m f s=
    Weight (m+1) (setOne s m false)*f (setOne s m false)+
    Weight (m+1) (setOne s m true)*f (setOne s m true)
  unfold Weight liftPay minus times
  rw [t,u,Nat.succ_sub_succ,show m+1-size m s=m-size m s+1 by have := le m;omega,
    fact_succ,fact_succ,Nat.mul_add,Nat.add_comm]
  ac_rfl

theorem weight_law : WeightLaw := by
  intro m
  induction m with
  | zero =>
    intro f scope
    change 0+f (Early (Schedule 0 0))=1*f (fun _ => false)
    rw [Nat.zero_add,Nat.one_mul]
    exact scope _ _ (fun _ l => False.elim (Nat.not_lt_zero _ l))
  | succ m ih =>
    intro f scope
    exact Eq.trans (sum_lift m f scope) (Eq.trans (ih _ (lifted scope)) (weight_step m f))

private theorem small_four (p : Nat → Prop) (a : p 0) (b : p 1) (c : p 2) (d : p 3) :
    ∀j,j<4 → p j := by
  intro j h
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases this with e|e|e|e <;> subst j <;> assumption

private theorem small_five (p : Nat → Prop) (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4) :
    ∀j,j<5 → p j := by
  intro j h
  by_cases x : j=4
  · subst j;assumption
  · exact small_four p a b c d j (by omega)

theorem stats_law : StatsLaw := by
  constructor
  · apply small_five <;> rfl
  · intro a b l u
    change a<4 at l;change b<4 at u
    revert b
    apply small_four (fun i => ∀b,b<4 → InBoth 5 (Blue i) (Blue b)=InBoth 5 (Gold i) (Gold b)) _ _ _ _ a l
    all_goals apply small_four <;> rfl

private theorem change_grid {n m : Nat} {g c : Menu} (s : Mark)
    (e : ∀i,i<n → ∀j,j<m → g i j=c i j) :
    Accepts n m g s=Accepts n m c s := by
  have a : Accepts n m g s=true ↔ Accepts n m c s=true := by
    refine Iff.trans (witness_law _ _ _ _) (Iff.trans ?_ (Iff.symm (witness_law _ _ _ _)))
    constructor <;> rintro ⟨b,hb,p⟩ <;> refine ⟨b,hb,?_⟩ <;> intro j hj y
    · exact p j hj (Eq.trans (e _ hb _ hj) y)
    · exact p j hj (Eq.trans (Eq.symm (e _ hb _ hj)) y)
  cases u : Accepts n m g s <;> cases v : Accepts n m c s <;> simp_all

theorem table_law : TableLaw := by
  intro s
  constructor
  · change Accepts 4 5 (Rivals four one Blue) s=Accepts 4 5 Blue s
    apply change_grid
    apply small_four <;> apply small_five <;> rfl
  · change Accepts 4 5 (Rivals four one Gold) s=Accepts 4 5 Gold s
    apply change_grid
    apply small_four <;> apply small_five <;> rfl

private theorem local_read {n m : Nat} {s u : Mark} (g : Menu) (e : ∀j,j<m → s j=u j) :
    Accepts n m g s=Accepts n m g u := by
  have eq : Accepts n m g s=true ↔ Accepts n m g u=true :=
    ⟨stable e,stable (fun j l => (e j l).symm)⟩
  cases a : Accepts n m g s <;> cases b : Accepts n m g u <;> simp_all

private def five_bits (a b c d e : Bool) : Mark :=
  fun i => if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e

private theorem gap (a b c d e : Bool) :
    let s := five_bits a b c d e
    ApartBit (Accepts 4 5 Blue s) (Accepts 4 5 Gold s)=BlueOnly s ∧
    ApartBit (Accepts 4 5 Gold s) (Accepts 4 5 Blue s)=GoldOnly s := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> exact ⟨rfl,rfl⟩

theorem difference_law : DifferenceLaw := by
  intro s
  let v := five_bits (s 0) (s 1) (s 2) (s 3) (s 4)
  have eq : ∀j,j<5 → s j=v j := by apply small_five <;> rfl
  unfold eqB both four five
  rw [local_read (n:=4) Blue eq,local_read (n:=4) Gold eq]
  exact gap (s 0) (s 1) (s 2) (s 3) (s 4)

private theorem gap_bit {p q : Prop} {a b : Bool}
    (x : p ↔ a=true) (y : q ↔ b=true) : p ∧ ¬q ↔ ApartBit a b=true := by
  rw [x,y]
  cases a <;> cases b <;> decide

theorem change_law : ChangeLaw := by
  intro r ord
  have a := decision_law four one five Blue r ord
  have b := decision_law four one five Gold r ord
  obtain ⟨x,y⟩ := table_law (Early r)
  obtain ⟨p,q⟩ := difference_law (Early r)
  unfold eqB at x y a b p q
  rw [x] at a;rw [y] at b
  unfold both iffP deny eqB lit
  rw [← p,← q]
  exact ⟨gap_bit a b,gap_bit b a⟩

private theorem wins_local (d : Menu) : Scope five (Wins d) := by
  intro s u eq
  unfold Wins eqN
  rw [local_read (n:=four) (m:=five) d (s:=s) (u:=u) eq]

private theorem joint_local (x y : Bool) : Scope five (Joint x y) := by
  intro s u eq
  unfold Joint eqN
  rw [local_read (n:=four) (m:=five) Blue (s:=s) (u:=u) eq,
      local_read (n:=four) (m:=five) Gold (s:=s) (u:=u) eq]

private theorem at_local (b : Nat) (d : Menu) : Scope five (At b (Wins d)) := by
  intro s u eq
  unfold At eqN
  rw [show size five s=size five u from size_ext eq,show Wins d s=Wins d u from wins_local d s u eq]

theorem totals_law : TotalsLaw := by
  exact ⟨rfl,Eq.trans (weight_law _ _ (wins_local Blue)) rfl,
    Eq.trans (weight_law _ _ (wins_local Gold)) rfl⟩

theorem joint_law : JointLaw := by
  exact ⟨Eq.trans (weight_law _ _ (joint_local lit lit)) rfl,
    Eq.trans (weight_law _ _ (joint_local lit off)) rfl,
    Eq.trans (weight_law _ _ (joint_local off lit)) rfl,
    Eq.trans (weight_law _ _ (joint_local off off)) rfl⟩

theorem strata_law : StrataLaw := by
  intro b l
  have eq : Weighted five (At b (Wins Blue))=Weighted five (At b (Wins Gold)) := by
    change b<6 at l
    have : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
    rcases this with e|e|e|e|e|e <;> subst b <;> decide +kernel
  exact Eq.trans (weight_law _ _ (at_local b Blue))
    (eq.trans (Eq.symm (weight_law _ _ (at_local b Gold))))

end SameScore
