import Covers

namespace TwoCovers


abbrev Mask := Nat → Bool
def zero := 0
def one := 1
def two := 2
def four := 4
def plus (x y : Nat) := x + y
def nextN (x : Nat) := x + 1
def parity (x : Nat) := x % 2
def flipN (x : Nat) := 1 - x
def passed (i j : Nat) := if i ≤ j then 0 else 1
def pickN (i j a b : Nat) := if i = j then a else b
def below (x y : Nat) := x < y
def atMost (x y : Nat) := x ≤ y
def equalN (x y : Nat) := x = y
def different (x y : Nat) := x ≠ y
def leBit (x y : Nat) := decide (x ≤ y)
def andBit (x y : Bool) := x && y
def onBit (x : Bool) := x = true
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def iffP (p q : Prop) := p ↔ q
def implies (p q : Prop) := p → q
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def allMask (f : Mask → Prop) := ∀ p, f p
def someMask (f : Mask → Prop) := ∃ p, f p
def times (x y : Nat) := x*y
def allWeight (f : (Nat → Nat) → Prop) := ∀ w, f w
def allWorld (f : (Nat → Mask) → Prop) := ∀ w, f w

def accumulate (m : Nat) (w : Nat → Nat) := Covers.tickets w m

def Sale : Nat → Nat → Nat → Nat :=
fun s j i => parity (plus (plus (plus s j) i) (passed i j))

def Accept : Nat → Mask → Nat → Prop :=
fun m p j => both (below j m) (onBit (p j))

def Join : Mask → Mask → Mask :=
fun p q j => andBit (p j) (q j)

def One : Nat → Mask → Prop :=
fun m p =>
  someN (fun j => both (Accept m p j)
    (allN (fun k => implies (Accept m p k) (equalN k j))))

def Known : Nat → Nat → Mask → Prop :=
fun m s p =>
  someN (fun j => both (Accept m p j)
    (allN (fun k => implies (Accept m p k)
      (allN (fun i => implies (atMost i m) (equalN (Sale s j i) (Sale s k i)))))))

def Unseen : Nat → Nat → Mask → Prop :=
fun m s p =>
  allN (fun i => implies (atMost i m)
    (someN (fun j => someN (fun k =>
      both (Accept m p j) (both (Accept m p k)
        (different (Sale s j i) (Sale s k i)))))))

def Zigzag : Nat → Mask → Prop :=
fun m p =>
  someN (fun a => someN (fun b => someN (fun c =>
    both (Accept m p a) (both (Accept m p b) (both (Accept m p c)
      (both (below a b) (both (below b c)
        (both (different (parity a) (parity b))
          (different (parity b) (parity c))))))))))

def Window : Nat → Mask :=
fun a j => andBit (leBit a j) (leBit j (plus a two))

def EdgeLaw : Prop :=
allN (fun s => implies (below s two)
  (allN (fun j => allN (fun i =>
    equalN (plus (Sale s j i) (Sale s j (nextN i)))
      (pickN i j (plus s s) one)))))

def KnownLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allMask (fun p => iffP (Known m s p) (One m p)))))

def UnseenLaw : Prop :=
allN (fun m => allN (fun s =>
  allMask (fun p => iffP (Unseen m s p) (Zigzag m p))))

def PairLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allMask (fun p => allMask (fun q =>
    both (iffP (Known m s (Join p q)) (One m (Join p q)))
      (iffP (Unseen m s (Join p q)) (Zigzag m (Join p q))))))))

def DistanceLaw : Prop :=
allN (fun s => allN (fun a => allN (fun b => implies (below a b)
  (allN (fun i => iffP (equalN (Sale s a i) (Sale s b i))
    (iffP (both (below a i) (atMost i b))
      (different (parity a) (parity b))))))))

def WitnessLaw : Prop :=
allN (fun m => implies (below four m)
  (allN (fun s => implies (below s two)
    (both (Unseen m s (Window zero))
      (both (Unseen m s (Window two))
        (Known m s (Join (Window zero) (Window two))))))))

def After : Nat → Nat → Nat :=
fun m j => pickN (nextN j) m zero (nextN j)

def Shows : Nat → Nat → Nat → Nat → Prop :=
fun m j t i =>
  either (equalN i j) (both (equalN t one) (equalN i (After m j)))

def Same : Nat → Nat → Nat → Nat → Nat → Prop :=
fun m j t k u =>
  allN (fun i => iffP (Shows m j t i) (Shows m k u i))

def First : Nat → Nat → Nat :=
fun _s r => r

def Second : Nat → Nat → Nat :=
fun s r => parity (plus s r)

def ComplementLaw : Prop :=
allN (fun s => implies (below s two)
  (allN (fun j => allN (fun i =>
    equalN (plus (Sale s j i) (Sale (flipN s) j i)) one))))

def AloneLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allN (fun j => allN (fun r => implies (below r two)
    (both (Same m j (First s r) j (First (flipN s) r))
      (Same m j (Second s r) j (Second (flipN s) (flipN r)))))))))

def ReadMaskLaw : Prop :=
allN (fun m => implies (below two m)
  (allN (fun j => implies (below j m)
    (allN (fun k => implies (below k m)
      (allN (fun r => implies (below r two)
        (allN (fun t => implies (below t two)
          (iffP (Same m j r k t)
            (both (equalN j k) (equalN r t))))))))))))

def TogetherLaw : Prop :=
allN (fun m => implies (below two m)
  (allN (fun j => implies (below j m)
    (allN (fun k => implies (below k m)
      (allN (fun s => implies (below s two)
        (allN (fun t => implies (below t two)
          (allN (fun r => implies (below r two)
            (allN (fun u => implies (below u two)
              (implies (Same m j (First s r) k (First t u))
                (implies (Same m j (Second s r) k (Second t u))
                  (both (equalN j k) (equalN s t)))))))))))))))))

def FairLaw : Prop :=
allN (fun s => implies (below s two)
  (both (equalN (plus (First s zero) (First s one)) one)
        (equalN (plus (Second s zero) (Second s one)) one)))

def LimitLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (iffP (someMask (fun p => someMask (fun q =>
    both (Unseen m s p) (both (Unseen m s q) (Known m s (Join p q))))))
    (below four m))))

def Total : Nat → (Nat → Nat) → Nat :=
fun m w => accumulate m w

def Count : Nat → Nat → (Nat → Nat) → Nat → Nat :=
fun m s w i => accumulate m (fun j => times (w j) (Sale s j i))

def Prior : Nat → (Nat → Nat) → Prop :=
fun m w => allN (fun j => implies (below j m) (below zero (w j)))

def Covered : Nat → (Nat → Nat) → Mask → Prop :=
fun m v p => allN (fun j => implies (below j m)
  (implies (below zero (v j)) (onBit (p j))))

def EqualOdds : Nat → Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun m s w v => both (equalN (Total m w) (Total m v))
  (allN (fun i => implies (atMost i m)
    (equalN (Count m s w i) (Count m s v i))))

def OddsLaw : Prop :=
allN (fun m => allN (fun s => implies (below s two)
  (allWeight (fun w => allWeight (fun v => allMask (fun p =>
    implies (Prior m w) (implies (Covered m v p)
      (implies (EqualOdds m s w v)
        (allN (fun j => implies (below j m) (onBit (p j))))))))))))

def Eligible : Nat → (Nat → Mask) → Nat → Nat → Prop :=
fun m w j s => both (below s two) (Accept m (w s) j)

def SomeCard : Nat → (Nat → Mask) → Prop :=
fun m w => someN (fun j => someN (fun s => Eligible m w j s))

def UniqueCard : Nat → (Nat → Mask) → Prop :=
fun m w => both (SomeCard m w)
  (allN (fun j => allN (fun s => allN (fun k => allN (fun t =>
    implies (Eligible m w j s) (implies (Eligible m w k t)
      (both (equalN j k) (equalN s t))))))))

def WholeLedger : Nat → (Nat → Mask) → Prop :=
fun m w => both (SomeCard m w)
  (allN (fun j => allN (fun s => allN (fun k => allN (fun t =>
    implies (Eligible m w j s) (implies (Eligible m w k t)
      (allN (fun i => implies (atMost i m)
        (equalN (Sale s j i) (Sale t k i))))))))))

def JointLaw : Prop :=
allN (fun m => allWorld (fun w =>
  iffP (WholeLedger m w) (UniqueCard m w)))

def NoBellLaw : Prop :=
allN (fun m => allMask (fun p =>
  implies (someN (fun j => Accept m p j))
    (allN (fun i => someN (fun j =>
      both (Accept m p j) (different (Sale zero j i) (Sale one j i)))))))

/-- Connect the shared arithmetic to #167's actual ledger. -/
theorem sale_bridge (s j i : Nat) : Sale s j i = Covers.sale s j i := by
  rw [Covers.formula]
  unfold Sale parity plus passed
  split <;> omega

theorem edge_law : EdgeLaw := by
  intro s hs j i
  change s < 2 at hs
  unfold equalN plus nextN pickN one
  rw [sale_bridge,sale_bridge]
  unfold Covers.sale
  rw [Bell.edge,(Covers.valid (m:=j+1) hs j).2]
  simp only [Covers.card, Nat.add_right_cancel_iff]
  (repeat' split) <;> omega

theorem known_law : KnownLaw := by
  intro m s hs p
  change s < 2 at hs
  constructor
  · rintro ⟨j,hj,h⟩
    refine ⟨j,hj,?_⟩
    intro k hk
    have lt : j < m := hj.1
    have a := h k hk j (show j ≤ m by omega)
    have b := h k hk (j+1) (show j+1 ≤ m by omega)
    have f := edge_law s hs j j
    have g := edge_law s hs k j
    simp only [equalN,nextN,plus,pickN,one,↓reduceIte] at a b f g
    unfold equalN
    split at g <;> omega
  · rintro ⟨j,hj,h⟩
    refine ⟨j,hj,?_⟩
    intro k hk i _
    have e : k = j := h k hk
    exact congrArg (fun x => Sale s x i) e.symm

/-- Index m repeats the first stall on the odd ring. On the line it is a real end. -/
theorem unseen_bridge (m s : Nat) (p : Mask) :
    Unseen m s p ↔ Covers.Private (m+1) s (Accept m p) := by
  simp only [Unseen, Covers.Private, allN, atMost, implies, someN, both, different,
    sale_bridge, Nat.lt_succ_iff]

theorem unseen_law : UnseenLaw := by
  intro m s p
  have bounded : ∀ j, Accept m p j → j < m+1 :=
    fun _ h => Nat.lt_succ_of_lt h.1
  exact (unseen_bridge m s p).trans (Covers.private_iff (Nat.zero_lt_succ m) bounded)

theorem pair_law : PairLaw := by
  intro m s hs p q
  exact ⟨known_law m s hs (Join p q),unseen_law m s (Join p q)⟩

theorem distance_law : DistanceLaw := by
  intro s a b lt i
  unfold below at lt
  unfold iffP equalN Sale parity plus passed both below atMost different
  split <;> split <;> omega

theorem witness_law : WitnessLaw := by
  intro m big s hs
  change 4 < m at big
  refine ⟨(unseen_law m s _).mpr ?_, (unseen_law m s _).mpr ?_,
    (known_law m s hs _).mpr ?_⟩
  · refine ⟨0,1,2,?_⟩
    simp [both,Accept,Window,below,onBit,andBit,leBit,plus,zero,two,different,parity]
    omega
  · refine ⟨2,3,4,?_⟩
    simp [both,Accept,Window,below,onBit,andBit,leBit,plus,two,different,parity]
    omega
  · refine ⟨2,?_,?_⟩
    · simp [both,Accept,Window,Join,below,onBit,andBit,leBit,plus,zero,two]
      omega
    · intro j hj
      simp [both,Accept,Window,Join,below,onBit,andBit,leBit,plus,zero,two,decide_eq_true_eq] at hj
      unfold equalN
      have lo : 2 ≤ j := of_decide_eq_true hj.2.2.1
      omega

theorem complement_law : ComplementLaw := by
  intro s hs j i
  change s < 2 at hs
  unfold equalN Sale plus parity passed flipN one
  split <;> omega

theorem alone_law : AloneLaw := by
  intro m s hs j r hr
  change s < 2 at hs
  change r < 2 at hr
  have swap : Second (flipN s) (flipN r) = Second s r := by
    unfold Second flipN parity plus
    omega
  constructor
  · intro i
    exact Iff.rfl
  · rw [swap]
    intro i
    exact Iff.rfl

theorem read_mask_law : ReadMaskLaw := by
  intro m hm j hj k hk r hr t ht
  change 2 < m at hm
  change j < m at hj
  change k < m at hk
  change r < 2 at hr
  change t < 2 at ht
  constructor
  · intro e
    have a := (e j).mp (Or.inl rfl)
    have b := (e k).mpr (Or.inl rfl)
    have h : j = k := by
      simp only [Shows,either,equalN,both,After,pickN,nextN,one,zero] at a b
      grind only
    subst k
    have c := e (After m j)
    simp only [iffP,Shows,either,equalN,both,After,pickN,nextN,one,zero] at c
    exact ⟨rfl,by unfold equalN; grind only⟩
  · rintro ⟨h,t'⟩
    unfold equalN at h t'
    subst k
    subst t
    intro i
    exact Iff.rfl

theorem together_law : TogetherLaw := by
  intro m hm j hj k hk s hs t ht r hr u hu x y
  have a := (read_mask_law m hm j hj k hk _ hr _ hu).mp x
  have bit : ∀ a b, below (Second a b) two := by
    intro a b
    unfold below Second parity two
    omega
  have b := (read_mask_law m hm j hj k hk _ (bit s r) _ (bit t u)).mp y
  change s < 2 at hs
  change t < 2 at ht
  simp only [both,equalN,Second,plus,parity] at a b ⊢
  omega

theorem fair_law : FairLaw := by
  intro s hs
  change s < 2 at hs
  have h : s = 0 ∨ s = 1 := by omega
  rcases h with rfl|rfl <;> exact ⟨rfl,rfl⟩

private theorem small {m s : Nat} {p : Mask} (short : m ≤ 4)
    (h : Unseen m s p) : Accept m p 1 ∧ Accept m p 2 := by
  obtain ⟨a,b,c,ha,hb,hc,ab,bc,x,y⟩ := (unseen_law m s p).mp h
  have upper : c < m := hc.1
  unfold below at ab bc
  unfold different parity at x y
  have e : (a = 1 ∨ b = 1) ∧ (b = 2 ∨ c = 2) := by omega
  constructor
  · rcases e.1 with rfl|rfl <;> assumption
  · rcases e.2 with rfl|rfl <;> assumption

theorem limit_law : LimitLaw := by
  intro m s hs
  change (∃ p q, Unseen m s p ∧ Unseen m s q ∧ Known m s (Join p q)) ↔ 4 < m
  constructor
  · rintro ⟨p,q,hp,hq,leak⟩
    apply Nat.lt_of_not_le
    intro short
    obtain ⟨p1,p2⟩ := small short hp
    obtain ⟨q1,q2⟩ := small short hq
    obtain ⟨x,_,only⟩ := (known_law m s hs _).mp leak
    have inside : ∀ i, Accept m p i → Accept m q i → Accept m (Join p q) i :=
      fun _ h g => ⟨h.1,Bool.and_eq_true_iff.mpr ⟨h.2,g.2⟩⟩
    have a : 1 = x := only 1 (inside 1 p1 q1)
    have b : 2 = x := only 2 (inside 2 p2 q2)
    omega
  · intro big
    exact ⟨Window zero,Window two,witness_law m big s hs⟩

theorem count_bridge (m s : Nat) (w : Nat → Nat) (i : Nat) :
    Count m s w i = Covers.soldOn s w i m := by
  unfold Count accumulate times
  induction m with
  | zero => rfl
  | succ m ih => rw [Covers.tickets, Covers.soldOn, ih, sale_bridge]

theorem odds_law : OddsLaw := by
  intro m s hs w v p prior mask odds j hj
  have same : ∀ i ≤ m, Covers.soldOn s w i m = Covers.soldOn s v i m := by
    intro i hi
    rw [← count_bridge,← count_bridge]
    exact odds.2 i hi
  have eq := (Covers.same_odds_iff (m:=m) (s:=s) hs w v odds.1).mp same j hj
  apply mask j hj
  rw [← eq]
  exact prior j hj

theorem joint_law : JointLaw := by
  intro m w
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    intro j s k t x y
    have bound : j < m := x.2.1
    have a := h j s k t x y j (show j ≤ m by omega)
    have b := h j s k t x y (j+1) (show j+1 ≤ m by omega)
    have p := edge_law s x.1 j j
    have q := edge_law t y.1 k j
    simp only [equalN,nextN,plus,pickN,one,↓reduceIte] at a b p q
    unfold both equalN
    split at q <;> omega
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    intro j s k t x y i _
    obtain ⟨a,b⟩ := h j s k t x y
    unfold equalN at a b
    subst k
    subst t
    rfl

theorem no_bell_law : NoBellLaw := by
  rintro m p ⟨j,h⟩ i
  refine ⟨j,h,?_⟩
  have a := complement_law 0 (show 0 < 2 by decide) j i
  change Sale 0 j i + Sale 1 j i = 1 at a
  change Sale 0 j i ≠ Sale 1 j i
  omega

theorem ring_seam {m j s : Nat} (odd : m%2 = 1) (jfit : j < m) (hs : s < 2) :
    Sale s j m = Sale s j 0 := by
  rw [sale_bridge,sale_bridge]
  exact (Bell.encoded odd ((Covers.valid hs j).1.mpr jfit)).2.2.1

end TwoCovers
