import TwoAtTheTill

/-! Three-question audits of eight records in opposite pairs. -/
namespace FiveFaces
open RunNames LineItems BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill

def fifteen : Nat := 15
def label (r : Row) (i : Nat) := r[i]?.getD 0
def heads : History := [[0,0,0,0],[0,0,0,1],[0,0,1,0],[0,0,1,1],[0,1,0,0],[0,1,0,1],[0,1,1,0],[0,1,1,1]]
def early (x i : Nat) := decide (label (heads[x]?.getD []) i=1)
def lessB (x y : Nat) := decide (x<y)
def applyB (p : Bool) (x y : Bool) := if p then x else y
def selectN (r : Row) (f : Nat → Bool) := r.filter f
def each (r : Row) (f : Nat → Bool) := r.all f
def belowAll (n : Nat) (p : Nat → Bool) := (List.range n).all p
def anyBelow (n : Nat) (p : Nat → Bool) := (List.range n).any p
def indices (n : Nat) := List.range n
def differentKeys (r : Row) := r.Nodup
def countIf (r : Row) (p : Nat → Bool) := (r.filter p).length
def sameBool (p q : Bool) := decide (p=q)
def together (p : Nat → Nat → Bool) : Row → Bool
  | [] => true
  | a::s => s.all (p a) && together p s
def mapHist (f : Nat → Row) (r : Row) := r.map f
def parityN (x : Nat) := x%2
def noColumn (r : Row) (x : Nat) := x∉r
def sample : Row := [0,7,11,12,13,10,6]

def Key : Nat → Nat :=
fun a => choose (lessB a eight) a (minus fifteen a)

def Recode : Nat → Bool → Bool :=
fun a q => applyB (lessB a eight) q (notB q)

def Opp : Nat → Nat :=
fun i => minus seven i

def MarkAt : Nat → Nat → Bool :=
fun a i => applyB (lessB i four) (early a i) (notB (early a (Opp i)))

def Answer : Nat → Nat → Bool :=
fun a i => Recode a (MarkAt (Key a) i)

def Digit : Bool → Nat :=
fun q => choose q one zero

def Letters : Row → Nat → Row :=
fun r i => mapN (fun a => Digit (Answer a i)) r

def Render : Row → History :=
fun r => mapHist (Letters r) (indices eight)

def Basis : Row → Row :=
fun r => mapN Key r

def Tint : Nat → Nat :=
fun a => parityN (countIf (indices four) (MarkAt a))

def Match : Nat → Nat → Bool :=
fun a b => sameN (Tint a) (Tint b)

def Bucket : Nat → Nat → Bool → Bool → Nat :=
fun a b p q => countIf (indices eight)
  (fun i => andB (sameBool (Answer a i) p) (sameBool (Answer b i) q))

def Open : Nat → Nat → Bool :=
fun a b => andB (lessB zero (Bucket a b off off)) (andB (lessB zero (Bucket a b off lit))
  (andB (lessB zero (Bucket a b lit off)) (lessB zero (Bucket a b lit lit))))

def Fair : Nat → Nat → Bool :=
fun a b => andB (sameN two (Bucket a b off off)) (andB (sameN two (Bucket a b off lit))
   (andB (sameN two (Bucket a b lit off)) (sameN two (Bucket a b lit lit))))

def Chain : Nat → Nat → Nat → Bool :=
fun a b c => andB (Fair a b) (andB (Fair a c) (Fair b c))

def EqualView : Nat → Nat → Nat → Nat → Nat → Bool :=
fun a b c i j => andB (sameBool (Answer a i) (Answer a j))
  (andB (sameBool (Answer b i) (Answer b j)) (sameBool (Answer c i) (Answer c j)))

def EqualKey : Nat → Nat → Nat → Nat → Nat → Bool :=
fun a b c i j => andB (sameBool (MarkAt a i) (MarkAt a j))
  (andB (sameBool (MarkAt b i) (MarkAt b j)) (sameBool (MarkAt c i) (MarkAt c j)))

def First : Nat → Nat → Nat → Nat → Bool :=
fun a b c i => notB (anyBelow i (EqualKey a b c i))

def Outcomes : Nat → Nat → Nat → Nat :=
fun a b c => countIf (indices eight) (First (Key a) (Key b) (Key c))

def Distinguish : Nat → Nat → Nat → Prop :=
fun a b c => allN (fun i => allN (fun j =>
   implies (ltN i eight) (implies (ltN j i) (eqB (EqualView a b c i j) off))))

def ByKey : Nat → Nat → Nat → Bool :=
fun a b c => andB (notB (sameN a b))
  (andB (notB (sameN a c)) (notB (sameN b c)))

def SheetOK : Row → Prop :=
fun r => both (eqN (total r) seven)
  (both (allN (fun x => implies (has x r) (ltN x sixteen))) (differentKeys (Basis r)))

def Universe : Row :=
indices eight

def OtherKeys : Nat → Row :=
fun h => selectN Universe (fun i => notB (sameN h i))

def Missing : Row → Nat → Prop :=
fun r h => both (ltN h eight) (sameBag (Basis r) (OtherKeys h))

def Family : Row → Nat → Row :=
fun s h => selectN s (Match h)

def Clan : Nat → Row :=
fun h => Family (OtherKeys h) h

def Mix : Row → Nat → Nat :=
fun s i => parityN (countIf s (fun a => MarkAt a i))

def ApartAt : Nat → Nat → Nat → Bool :=
fun i j a => notB (sameBool (MarkAt a i) (MarkAt a j))

def Distance : Row → Nat → Nat → Nat :=
fun r i j => countIf r (fun a => notB (sameBool (Answer a i) (Answer a j)))

def Ordinary : Nat → Nat → Prop :=
fun i j => both (ltN i eight) (both (ltN j eight) (both (neN i j) (neN i (Opp j))))

def Perfect : Row → Prop :=
fun r => allN (fun i => allN (fun j => implies (Ordinary i j)
  (eqN (Distance r i j) four)))

def AllPairs : Row → Bool :=
fun r => together Open r

def byTwo : Row → Nat :=
fun s => mass (mapN (fun a => countIf s (fun b => andB (lessB a b) (Fair a b))) s)

def byThree : Row → Nat :=
fun s => mass (mapN (fun a => mass (mapN (fun b =>
    choose (lessB a b) (countIf s (fun c => andB (lessB b c) (Chain a b c))) zero) s)) s)

def MatchKeys : Nat → Nat → Nat → Bool :=
fun a b c => andB (Match a b) (Match b c)

def Tally : Nat → Nat → Nat → Nat :=
fun a b c => countIf Universe (First a b c)

def ToFrame : Nat → Bool :=
fun h => andB (sameN (total (Clan h)) three)
  (andB (sameN (byTwo (OtherKeys h)) nine) (sameN (byThree (OtherKeys h)) five))

def Encoded : Nat → Nat :=
fun a => addN (times eight (Digit (Answer a zero)))
   (addN (times four (Digit (Answer a one)))
      (addN (times two (Digit (Answer a two))) (Digit (Answer a three))))

def Crossed : Nat → Nat → Bool :=
fun a b => orB
  (andB (sameN (Bucket a b off off) one) (andB (sameN (Bucket a b lit lit) one)
    (andB (sameN (Bucket a b lit off) three) (sameN (Bucket a b off lit) three))))
  (andB (sameN (Bucket a b off off) three) (andB (sameN (Bucket a b lit lit) three)
    (andB (sameN (Bucket a b lit off) one) (sameN (Bucket a b off lit) one))))

def PairAudit : Nat → Nat → Bool :=
fun a b => andB (sameBool (Open a b) (notB (sameN (Key a) (Key b))))
 (andB (sameBool (Fair a b) (andB (Open a b) (Match (Key a) (Key b))))
    (sameBool (Crossed a b) (andB (Open a b) (notB (Match (Key a) (Key b))))))

def NumViews : Nat → Nat → Nat → Nat :=
fun a b c => choose (ByKey a b c)
  (choose (MatchKeys a b c) eight six)
  (choose (andB (sameN a b) (sameN b c)) two four)

def TripleAudit : Nat → Nat → Nat → Bool :=
fun a b c => sameN (Tally a b c) (NumViews a b c)

def PairSweepAll : Bool :=
belowAll sixteen (fun a => belowAll sixteen (PairAudit a))

def TripleSweepAll : Bool :=
belowAll eight (fun a => belowAll eight (fun b => belowAll eight (TripleAudit a b)))

def ExtendTest : Nat → Bool :=
fun h => belowAll eight (fun i => sameN (Mix (Clan h) i) (Digit (MarkAt h i)))

def FilledTest : Bool :=
belowAll eight (fun i => belowAll eight (fun j =>
    sameN (countIf Universe (ApartAt i j))
       (choose (sameN i j) zero (choose (sameN i (Opp j)) eight four))))

def FullKeyTest : Bool :=
belowAll sixteen (fun a => andB (sameN (Encoded a) a)
  (belowAll eight (fun i => sameBool (Answer a (Opp i)) (notB (Answer a i)))))

def CanPick : Row → Nat → Nat → Nat → Prop :=
fun r x y z => someN (fun a => someN (fun b => someN (fun c =>
   both (has a r) (both (has b r) (both (has c r)
     (both (eqN (Key a) x) (both (eqN (Key b) y)
       (both (eqN (Key c) z) (Distinguish a b c)))))))))

def FaceKey : Nat → Nat → Nat → Nat → Prop :=
fun h x y z => both (has x (OtherKeys h)) (both (has y (OtherKeys h))
   (both (has z (OtherKeys h)) (eqB (Chain x y z) lit)))

def EncodingLaw : Prop :=
eqB FullKeyTest lit

def PairDataLaw : Prop :=
eqB PairSweepAll lit

def ThreeDataLaw : Prop :=
eqB TripleSweepAll lit

def FrameDataLaw : Prop :=
both (eqB (belowAll eight ToFrame) lit) (eqB (belowAll eight ExtendTest) lit)

def FilledLaw : Prop :=
eqB FilledTest lit

def KeyLaw : Prop :=
allN (fun a =>
  implies (ltN a sixteen) (both (ltN (Key a) eight) (eqN (Encoded a) a)))

def OppositeLaw : Prop :=
allN (fun a => allN (fun i =>
  implies (ltN a sixteen) (implies (ltN i eight) (eqB (Answer a (Opp i)) (notB (Answer a i))))))

def SupportLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (ltN a sixteen) (implies (ltN b sixteen)
    (iffP (eqB (Open a b) lit) (neN (Key a) (Key b))))))

def BalanceLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (ltN a sixteen) (implies (ltN b sixteen)
  (both (iffP (eqB (Fair a b) lit)
     (both (neN (Key a) (Key b)) (eqN (Tint (Key a)) (Tint (Key b)))))
    (iffP (eqB (Crossed a b) lit)
     (both (neN (Key a) (Key b)) (neN (Tint (Key a)) (Tint (Key b)))))))))

def OrientLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c => allN (fun i => allN (fun j =>
  eqB (EqualView a b c i j) (EqualKey (Key a) (Key b) (Key c) i j))))))

def TallyLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c =>
  implies (ltN a sixteen) (implies (ltN b sixteen) (implies (ltN c sixteen)
    (eqN (Outcomes a b c) (NumViews (Key a) (Key b) (Key c))))))))

def DetectLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c =>
  iffP (Distinguish a b c) (eqN (Outcomes a b c) eight))))

def FacesLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c =>
  implies (ltN a sixteen) (implies (ltN b sixteen) (implies (ltN c sixteen)
    (iffP (Distinguish a b c) (eqB (Chain a b c) lit)))))))

def TwoShortLaw : Prop :=
allN (fun a => allN (fun b =>
  implies (ltN a sixteen) (implies (ltN b sixteen) (deny (Distinguish a b b)))))

def KeysLaw : Prop :=
allRows (fun r =>
  implies (allN (fun x => implies (has x r) (ltN x sixteen)))
  (iffP (eqB (AllPairs r) lit) (differentKeys (Basis r))))

def HoleLaw : Prop :=
allRows (fun r =>
  implies (SheetOK r) (someN (fun h => Missing r h)))

def OmittedLaw : Prop :=
allRows (fun r => allN (fun h =>
  implies (Missing r h) (noColumn (Basis r) h)))

def UniqueLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun j =>
  implies (Missing r h) (implies (Missing r j) (eqN h j)))))

def StructureLaw : Prop :=
allRows (fun r => allN (fun h =>
  implies (Missing r h)
  (both (eqN (total (Family (Basis r) h)) three)
    (both (eqN (byTwo (OtherKeys h)) nine) (eqN (byThree (OtherKeys h)) five)))))

def ParityLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i =>
  implies (Missing r h) (implies (ltN i eight)
  (eqN (Mix (Family (Basis r) h) i) (Digit (Answer h i)))))))

def RoundLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun i => allN (fun j =>
  implies (Missing r h) (implies (ltN i eight) (implies (ltN j eight)
  (eqN (Distance (push h r) i j)
    (choose (sameN i j) zero (choose (sameN i (Opp j)) eight four)))))))))

def BeforeLaw : Prop :=
allRows (fun r => allN (fun i => allN (fun j =>
  implies (SheetOK r) (implies (Ordinary i j)
  (either (eqN (Distance r i j) three) (eqN (Distance r i j) four))))))

def RepairLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun a =>
  implies (Missing r h) (implies (ltN a sixteen)
  (iffP (Perfect (push a r)) (eqN (Key a) h))))))

def TwoChoicesLaw : Prop :=
allN (fun a => allN (fun h =>
  implies (ltN a sixteen) (implies (ltN h eight)
  (iffP (eqN (Key a) h) (either (eqN a h) (eqN a (minus fifteen h)))))))

def InvoiceLaw : Prop :=
listEq (Render sample) (Ways capExample one midBill)

def ConcreteLaw : Prop :=
both (SheetOK sample) (both (Missing sample one) (both (eqN (byTwo sample) nine) (eqN (byThree sample) five)))

def TransferLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun x => allN (fun y => allN (fun z =>
  implies (SheetOK r) (implies (Missing r h) (iffP (CanPick r x y z) (FaceKey h x y z))))))))

def WitnessLaw : Prop :=
allRows (fun r =>
  implies (SheetOK r) (someN (fun a => someN (fun b => someN (fun c =>
   both (has a r) (both (has b r) (both (has c r) (Distinguish a b c))))))))

def EndLaw : Prop :=
allRows (fun r => allN (fun i =>
  implies (SheetOK r) (implies (ltN i eight) (eqN (Distance r i (Opp i)) seven))))

def GapLaw : Prop :=
allRows (fun r => allN (fun h => allN (fun x =>
  implies (Missing r h) (implies (ltN x eight)
   (iffP (noColumn (Basis r) x) (eqN h x))))))



private theorem first_aux {n : Nat} {p : Nat → Bool} (h : belowAll n p=true)
    (i : Nat) (u : i<n) : p i=true :=
  List.all_eq_true.mp h i (List.mem_range.mpr u)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem encoding_law : EncodingLaw := by
  rfl

theorem pair_data_law : PairDataLaw := by
  rfl

theorem three_data_law : ThreeDataLaw := by
  rfl

theorem frame_data_law : FrameDataLaw := by
  exact ⟨rfl,rfl⟩

theorem filled_law : FilledLaw := by
  rfl

private theorem bool_true (p q : Bool) : sameBool p q=true ↔ p=q := by
  unfold sameBool;exact decide_eq_true_iff

private theorem both_true (p q : Bool) : andB p q=true ↔ p=true ∧ q=true :=
  Iff.of_eq (Bool.and_eq_true p q)

private theorem natural_true (a b : Nat) : sameN a b=true ↔ a=b :=
  decide_eq_true_iff

theorem key_law : KeyLaw := by
  intro a h
  have u := first_aux (n:=16) (p:=fun x => andB (sameN (Encoded x) x)
    (belowAll eight (fun i => sameBool (Answer x (Opp i)) (notB (Answer x i))))) encoding_law a h
  refine ⟨?_,(natural_true _ _).mp ((both_true _ _).mp u).1⟩
  change Key a<8
  change a<16 at h
  unfold Key choose lessB eight minus fifteen
  by_cases z : a<8 <;> simp [z] <;> omega

theorem opposite_law : OppositeLaw := by
  intro a i h g
  have u := first_aux (n:=16) (p:=fun x => andB (sameN (Encoded x) x)
    (belowAll eight (fun j => sameBool (Answer x (Opp j)) (notB (Answer x j))))) encoding_law a h
  exact (bool_true _ _).mp (first_aux ((both_true _ _).mp u).2 i g)

private theorem pair_checked {a b : Nat} (p : a<16) (q : b<16) :
    PairAudit a b=true :=
  first_aux (first_aux (p:=fun x => belowAll sixteen (PairAudit x)) (n:=16)
    pair_data_law a p) b q

theorem support_law : SupportLaw := by
  intro a b h u
  have p := (bool_true _ _).mp ((both_true _ _).mp (pair_checked h u)).1
  unfold iffP eqB lit neN
  rw [p];by_cases z : Key a=Key b <;> simp [notB,sameN,z]

theorem balance_law : BalanceLaw := by
  intro a b h u
  obtain ⟨p,q⟩ := (both_true _ _).mp ((both_true _ _).mp (pair_checked h u)).2
  have s : Open a b=true ↔ Key a≠Key b := support_law a b h u
  have t : Match (Key a) (Key b)=true ↔ Tint (Key a)=Tint (Key b) := natural_true _ _
  unfold iffP both eqB lit neN eqN
  rw [(bool_true _ _).mp p,(bool_true _ _).mp q,both_true,both_true,s,t]
  simp [notB,←t]

private theorem stable (x : Nat) (p q : Bool) :
    sameBool (Recode x p) (Recode x q)=sameBool p q := by
  unfold Recode applyB
  split
  · rfl
  · cases p <;> cases q <;> rfl

theorem orient_law : OrientLaw := by
  intro a b c i j
  unfold eqB EqualView EqualKey Answer
  rw [stable,stable,stable]

theorem tally_law : TallyLaw := by
  intro a b c p q g
  have x := first_aux (p:=fun t => belowAll eight (fun v => belowAll eight (TripleAudit t v)))
    (n:=8) three_data_law (Key a) (key_law a p).1
  have y := first_aux x (Key b) (key_law b q).1
  exact (natural_true _ _).mp (first_aux y (Key c) (key_law c g).1)

private theorem fresh (a b c i : Nat) : First (Key a) (Key b) (Key c) i=true ↔
    ∀ j, j<i → EqualView a b c i j=false := by
  unfold First notB anyBelow
  rw [Bool.not_eq_true', List.any_eq_false]
  simp only [List.mem_range]
  constructor
  · intro h j t
    rw [show EqualView a b c i j=EqualKey (Key a) (Key b) (Key c) i j from orient_law _ _ _ _ _]
    exact Bool.eq_false_iff.mpr (h j t)
  · intro h j t
    rw [←show EqualView a b c i j=EqualKey (Key a) (Key b) (Key c) i j from orient_law _ _ _ _ _]
    simp [h j t]

theorem detect_law : DetectLaw := by
  intro a b c
  change (∀ i j,i<8 → j<i → EqualView a b c i j=false) ↔
    ((List.range 8).filter (First (Key a) (Key b) (Key c))).length=8
  have e : (List.range 8).length=8 := List.length_range
  constructor
  · intro h
    refine Eq.trans (List.length_filter_eq_length_iff.mpr ?_) e
    exact fun i hi => (fresh a b c i).mpr (fun j hj => h i j (List.mem_range.mp hi) hj)
  · intro h i j hi hj
    have p := List.length_filter_eq_length_iff.mp (h.trans e.symm)
    exact (fresh a b c i).mp (p i (List.mem_range.mpr hi)) j hj

private theorem eight_views (a b c : Nat) :
    NumViews a b c=8 ↔ a≠b ∧ a≠c ∧ b≠c ∧ Tint a=Tint b ∧ Tint b=Tint c := by
  unfold NumViews ByKey MatchKeys Match choose
  by_cases ab : a=b <;> by_cases ac : a=c <;> by_cases bc : b=c
  all_goals first | contradiction | skip
  all_goals simp [sameN,andB,notB,two,four,eight,six,ab,ac,bc] <;>
    split <;> simp_all

theorem faces_law : FacesLaw := by
  intro a b c ha hb hc
  have x := tally_law a b c ha hb hc
  have xy := (balance_law a b ha hb).1
  have xz := (balance_law a c ha hc).1
  have yz := (balance_law b c hb hc).1
  unfold eqN at x
  unfold iffP eqB lit both neN eqN at xy xz yz
  change Distinguish a b c ↔ Chain a b c=true
  rw [show Distinguish a b c ↔ Outcomes a b c=8 from detect_law _ _ _,x,eight_views]
  unfold Chain
  rw [both_true,both_true,xy,xz,yz]
  exact ⟨fun ⟨i,j,k,p,q⟩ => ⟨⟨i,p⟩,⟨j,p.trans q⟩,k,q⟩,
         fun ⟨⟨i,p⟩,⟨j,_⟩,k,q⟩ => ⟨i,j,k,p,q⟩⟩

theorem two_short_law : TwoShortLaw := by
  intro a b ha hb h
  have q := (faces_law a b b ha hb hb).mp h
  unfold Chain at q
  have z := ((both_true _ _).mp ((both_true _ _).mp q).2).2
  exact ((balance_law b b hb hb).1.mp z).1 rfl

theorem keys_law : KeysLaw := by
  intro r valid
  change ∀ x∈r, x<16 at valid
  change together Open r=true ↔ (r.map Key).Nodup
  induction r with
  | nil => simp [together]
  | cons a r ih =>
    have h := valid a List.mem_cons_self
    have t : ∀ x∈r, x<16 := fun x f => valid _ (List.mem_cons_of_mem _ f)
    rw [together,Bool.and_eq_true,List.map_cons,List.nodup_cons,List.all_eq_true,ih t]
    apply and_congr_left
    intro _
    constructor
    · intro p e
      obtain ⟨b,k,z⟩ := List.mem_map.mp e
      exact (support_law a b h (t _ k)).mp (p b k) z.symm
    · intro p b k
      exact (support_law a b h (t _ k)).mpr
        (fun e => p (List.mem_map.mpr ⟨b,k,Eq.symm e⟩))

private theorem permutation {r s : Row} (nr : r.Nodup) (ns : s.Nodup)
    (size : r.length=s.length) (inc : r ⊆ s) : r.Perm s := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => exact List.Perm.refl _
    | cons => simp at size
  | cons a t ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nr
    have hit : a∈s := inc List.mem_cons_self
    have e := List.perm_cons_erase hit
    apply List.Perm.trans _ e.symm
    apply List.Perm.cons
    apply ih rest (ns.erase _)
    · rw [List.length_erase_of_mem hit]
      rw [List.length_cons] at size
      omega
    · intro x p
      apply ns.mem_erase_iff.mpr
      exact ⟨fun f => absent (f ▸ p),inc (List.mem_cons_of_mem _ p)⟩

private theorem fill_gap (h : Nat) (b : h<8) : (h::OtherKeys h).Perm Universe := by
  have e : belowAll 8 (fun j => bagTest (j::OtherKeys j) Universe)=true := rfl
  exact (equality_law _ _).mp (first_aux e h b)

private theorem domain (x : Nat) : x∈Universe ↔ x<8 := List.mem_range

private theorem out_in (x h : Nat) : x∈OtherKeys h ↔ x<8 ∧ h≠x := by
  unfold OtherKeys selectN
  rw [List.mem_filter,domain]
  by_cases p : h=x <;> simp [notB,sameN,p]

theorem hole_law : HoleLaw := by
  intro r g
  have n : (Basis r).length=7 := by unfold Basis mapN;rw [List.length_map];exact g.1
  have all : Basis r ⊆ Universe := by
    intro x p
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp p
    exact (domain _).mpr (key_law a (g.2.1 a h)).1
  have empty : ∃ h, h∈Universe ∧ h∉Basis r := by
    apply Classical.byContradiction
    intro z
    have inc : Universe ⊆ Basis r := by
      intro x hx
      exact Classical.byContradiction (fun missing => z ⟨x,hx,missing⟩)
    have a : 8≤(Basis r).length := List.Nodup.length_le_of_subset List.nodup_range inc
    omega
  obtain ⟨h,hh,miss⟩ := empty
  have b := (domain _).mp hh
  have c := fill_gap h b
  refine ⟨h,b,List.Perm.cons_inv (a:=h) ?_⟩
  apply List.Perm.trans _ c.symm
  have nd : Universe.Nodup := List.nodup_range
  apply permutation (List.nodup_cons.mpr ⟨miss,g.2.2⟩) nd
  · rw [List.length_cons,n];rfl
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact hh
    · exact all q

theorem omitted_law : OmittedLaw := by
  intro r h g p
  have t : (Basis r).Perm (OtherKeys h) := g.2
  exact ((out_in h h).mp (t.mem_iff.mp p)).2 rfl

theorem unique_law : UniqueLaw := by
  intro r h j p q
  by_cases e : h=j
  · exact e
  have t : (Basis r).Perm (OtherKeys h) := p.2
  exact False.elim ((omitted_law r j q) (t.mem_iff.mpr ((out_in j h).mpr ⟨q.1,e⟩)))

theorem structure_law : StructureLaw := by
  intro r h p
  have e := first_aux (n:=8) (p:=ToFrame) frame_data_law.1 h p.1
  unfold ToFrame at e
  obtain ⟨a,b⟩ := (both_true _ _).mp e
  obtain ⟨x,y⟩ := (both_true _ _).mp b
  have t : (Basis r).Perm (OtherKeys h) := p.2
  exact ⟨(t.filter (Match h)).length_eq.trans ((natural_true _ _).mp a),
    (natural_true _ _).mp x,(natural_true _ _).mp y⟩

theorem parity_law : ParityLaw := by
  intro r h i p f
  have e := first_aux (n:=8) (p:=ExtendTest) frame_data_law.2 h p.1
  unfold ExtendTest at e
  have t : (Basis r).Perm (OtherKeys h) := p.2
  have k : Mix (Family (Basis r) h) i=Mix (Clan h) i :=
    congrArg parityN (((t.filter (Match h)).filter (fun a => MarkAt a i)).length_eq)
  have g : Key h=h := by
    have h0 : h<8 := p.1
    simp [Key,choose,lessB,eight,h0]
  unfold eqN Answer Recode applyB
  rw [k,g,ite_eq_left (show lessB h eight=true from decide_eq_true p.1)]
  exact (natural_true _ _).mp (first_aux e i f)

private theorem canonical {h : Nat} (p : h<8) : Key h=h := by
  simp [Key,choose,lessB,eight,p]

private theorem row_distance (r : Row) (i j : Nat) :
    Distance r i j = countIf (Basis r) (ApartAt i j) := by
  unfold Distance countIf Basis mapN
  induction r with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons,List.filter_cons]
    have e : sameBool (Answer a i) (Answer a j) =
        sameBool (MarkAt (Key a) i) (MarkAt (Key a) j) := stable _ _ _
    rw [e]
    unfold ApartAt at *
    split <;> simp [ih]

private theorem repaired {r : Row} {h : Nat} (p : Missing r h) :
    (Basis (h::r)).Perm Universe := by
  change (Key h::Basis r).Perm Universe
  rw [canonical p.1]
  exact (List.Perm.cons h p.2).trans (fill_gap h p.1)

theorem round_law : RoundLaw := by
  intro r h i j p x y
  have e := first_aux (n:=8) (p:=fun u => belowAll eight (fun t =>
    sameN (countIf Universe (ApartAt u t))
       (choose (sameN u t) zero (choose (sameN u (Opp t)) eight four)))) filled_law i x
  unfold eqN
  rw [row_distance]
  exact ((repaired p).filter (ApartAt i j)).length_eq.trans
    ((natural_true _ _).mp (first_aux e _ y))

private theorem round_ordinary {r : Row} {h i j : Nat} (p : Missing r h) (t : Ordinary i j) :
    Distance (h::r) i j=4 := by
  obtain ⟨x,y,z,v⟩ := t
  have g := round_law r h i j p x y
  unfold eqN push at g
  rw [g]
  unfold neN at z v
  simp [choose,sameN,z,v,four]

private theorem grows (r : Row) (a i j : Nat) :
    Distance (a::r) i j = Distance r i j + Digit (ApartAt i j (Key a)) := by
  rw [row_distance,row_distance]
  change ((Key a::Basis r).filter (ApartAt i j)).length =
    ((Basis r).filter (ApartAt i j)).length + Digit (ApartAt i j (Key a))
  rw [List.filter_cons]
  cases ApartAt i j (Key a) <;> simp [Digit,choose,one,zero]

theorem before_law : BeforeLaw := by
  intro r i j h f
  obtain ⟨k,p⟩ := hole_law r h
  have t := round_ordinary p f
  rw [grows] at t
  change Distance r i j=3 ∨ Distance r i j=4
  cases e : ApartAt i j (Key k) <;> rw [e] at t
  · exact Or.inr t
  · left; change Distance r i j+1=4 at t;omega

private theorem identify (x : Nat) (t : x<8) :
    x=4*Digit (ApartAt 0 1 x)+2*Digit (ApartAt 0 2 x)+Digit (ApartAt 0 3 x) := by
  have e : belowAll 8 (fun a => sameN a
    (4*Digit (ApartAt 0 1 a)+2*Digit (ApartAt 0 2 a)+Digit (ApartAt 0 3 a)))=true := rfl
  exact (natural_true _ _).mp (first_aux e x t)

theorem repair_law : RepairLaw := by
  intro r h a p valid
  constructor
  · intro t
    have same : ∀ j,0<j → j<4 → Digit (ApartAt 0 j (Key a))=Digit (ApartAt 0 j h) := by
      intro j x y
      have e : Ordinary 0 j := ⟨(by decide : 0<8),(show j<8 by omega),
        Nat.ne_of_lt x,(show 0≠7-j by omega)⟩
      have g := round_ordinary p e
      have b : Distance (a::r) 0 j=4 := t _ _ e
      rw [grows,canonical p.1] at g
      rw [grows] at b
      omega
    have v := identify (Key a) (key_law a valid).1
    rw [same 1 (by decide) (by decide),same 2 (by decide) (by decide),
        same 3 (by decide) (by decide)] at v
    exact v.trans (identify h p.1).symm
  · intro u i j e
    have g := round_ordinary p e
    change Distance (a::r) i j=4
    change Key a=h at u
    rw [grows,canonical p.1] at g
    rw [grows,u]
    exact g

theorem two_choices_law : TwoChoicesLaw := by
  intro a h p g
  change a<16 at p
  change h<8 at g
  change Key a=h ↔ a=h ∨ a=15-h
  by_cases e : a<8 <;> simp [Key,choose,lessB,eight,minus,fifteen,e] <;> omega

theorem invoice_law : InvoiceLaw := by
  rfl

theorem concrete_law : ConcreteLaw := by
  have b : ∀ x∈sample,x<16 := by simp [sample]
  have a : AllPairs sample=true := rfl
  have p : bagTest (Basis sample) (OtherKeys one)=true := rfl
  exact ⟨⟨rfl,b,(keys_law sample b).mp a⟩,⟨(by decide : 1<8),(equality_law _ _).mp p⟩,rfl,rfl⟩

private theorem project {a b c : Nat} (ha : a<16) (hb : b<16) (hc : c<16) :
    Distinguish a b c ↔ Chain (Key a) (Key b) (Key c)=true := by
  have x : Key a<8 := (key_law _ ha).1
  have y : Key b<8 := (key_law _ hb).1
  have z : Key c<8 := (key_law _ hc).1
  have d := faces_law (Key a) (Key b) (Key c) (show Key a<16 by omega)
    (show Key b<16 by omega) (show Key c<16 by omega)
  have p : Outcomes a b c=Outcomes (Key a) (Key b) (Key c) := by
    unfold Outcomes
    rw [canonical (h:=Key a) x,canonical (h:=Key b) y,canonical (h:=Key c) z]
  exact Iff.trans (detect_law _ _ _) (Iff.trans (by rw [p]) (Iff.trans
      (Iff.symm (detect_law (Key a) (Key b) (Key c))) d))

private theorem mapped {r : Row} {h : Nat} (p : Missing r h) (x : Nat) :
    x∈OtherKeys h ↔ ∃ a, a∈r ∧ Key a=x := by
  have t : (Basis r).Perm (OtherKeys h) := p.2
  exact t.mem_iff.symm.trans List.mem_map

theorem transfer_law : TransferLaw := by
  intro r h x y z s g
  have t : ∀ x∈r,x<16 := s.2.1
  constructor
  · rintro ⟨a,b,c,u,v,w,p,q,d,f⟩
    unfold eqN at p q d
    subst x;subst y;subst z
    exact ⟨(mapped g _).mpr ⟨a,u,rfl⟩,(mapped g _).mpr ⟨b,v,rfl⟩,
      (mapped g _).mpr ⟨c,w,rfl⟩,(project (t _ u) (t _ v) (t _ w)).mp f⟩
  · rintro ⟨u,v,w,f⟩
    obtain ⟨a,x1,rfl⟩ := (mapped g _).mp u
    obtain ⟨b,y1,rfl⟩ := (mapped g _).mp v
    obtain ⟨c,z1,rfl⟩ := (mapped g _).mp w
    exact ⟨a,b,c,x1,y1,z1,rfl,rfl,rfl,(project (t _ x1) (t _ y1) (t _ z1)).mpr f⟩

theorem witness_law : WitnessLaw := by
  intro r s
  obtain ⟨h,p⟩ := hole_law r s
  have e : ∃ x y z, FaceKey h x y z := by
    by_cases t : h=0 ∨ h=3 ∨ h=5
    · refine ⟨1,2,4,?_,?_,?_,rfl⟩
      all_goals exact (out_in _ _).mpr (by omega)
    · refine ⟨0,3,5,?_,?_,?_,rfl⟩
      all_goals exact (out_in _ _).mpr (by omega)
  obtain ⟨x,y,z,d⟩ := e
  obtain ⟨a,b,c,u,v,w,_,_,_,f⟩ := (transfer_law _ _ _ _ _ s p).mpr d
  exact ⟨a,b,c,u,v,w,f⟩

theorem end_law : EndLaw := by
  intro r i s k
  obtain ⟨h,p⟩ := hole_law _ s
  have n : i<8 := k
  have t : Opp i<8 := by change 7-i<8;omega
  have a : Opp (Opp i)=i := by change 7-(7-i)=i;omega
  have b : i≠Opp i := by change i≠7-i;omega
  have q := round_law _ _ _ _ p k t
  unfold eqN push at q
  have f : Distance (h::r) i (Opp i)=8 := by
    rw [q,a];simp [choose,sameN,b,eight]
  have l : Distance r i (Opp i)≤7 := by
    have y : r.length=7 := s.1
    rw [← y]
    exact List.length_filter_le _ _
  rw [grows] at f
  change Distance r i (Opp i)=7
  unfold Digit choose one zero at f
  split at f <;> omega

theorem gap_law : GapLaw := by
  intro r h x p u
  have t : (Basis r).Perm (OtherKeys h) := p.2
  change x∉Basis r ↔ h=x
  rw [t.mem_iff,out_in]
  have k : x<8 := u
  omega

end FiveFaces
