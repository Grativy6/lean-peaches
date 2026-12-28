import Interval
namespace Parcel
open RunNames

def minusC (i j : Nat) := i-j
def ifBoth (a i j m yes no : Nat) := if a ≤ i ∧ j ≤ m then yes else no
-- The tag can inspect only k. The reader also sees the complete ordered list.
def knows {T : Type} (P Q : List T → Prop) (m : Nat) (tag : Nat → Nat) :=
  ∃ read : List T → Nat → Prop, ∀ xs : List T, xs.length=m → ∀ i, i ≤ m →
    (read xs (tag i) ↔ success P Q xs i)
def possible {T : Type} (P Q : List T → Prop) (m slots : Nat) :=
  ∃ tag, Fits (m+1) slots tag ∧ knows P Q m tag

def Spaces : Nat → Nat → Nat → Nat :=
fun m a b => plusC one (minusC (plusC m one) (plusC a b))

def MustSplit : Nat → Nat → Nat → (Nat → Nat) → Prop :=
fun m a b tag => allN (fun i => allN (fun j =>
  implies (Band m a b i) (implies (leN j m)
    (implies (eqN (tag i) (tag j)) (eqN i j)))))

def Cell : Nat → Nat → Nat → Nat → Nat :=
fun m a b i => ifBoth a i (plusC i b) m (plusC one (minusC i a)) zero

def IndexAt : Nat → Nat → Nat :=
fun a i => choose (sameN i zero) zero (minusC (plusC a i) one)

def TagLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allMap (fun tag =>
  iffP (knows P Q m tag) (MustSplit m a b tag))))

def RankLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => both
  (Fits (plusC m one) (Spaces m a b) (Cell m a b))
  (knows P Q m (Cell m a b))))

def StampLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun slots =>
  iffP (possible P Q m slots) (leN (Spaces m a b) slots))))

def WidthLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun bits =>
  iffP (possible P Q m (power bits)) (leN (Spaces m a b) (power bits)))))

def UniversalLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allMap (fun tag =>
  iffP (knows P Q m tag) (allProblems (fun _ R S c d =>
    implies (both (eqN a c) (eqN b d)) (knows R S m tag))))))

theorem tag_law : TagLaw := by
  intro T P Q a b p q m tag
  constructor
  · rintro ⟨fn,read⟩ i j ⟨u,v⟩ top e
    change i+b ≤ m at v
    obtain ⟨xs,len,right⟩ := window p q m i i u (Nat.le_refl _) v
    have yes := (read xs len i (by omega)).mpr ((right i).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩)
    change tag i = tag j at e
    rw [e] at yes
    have h := (right j).mp ((read xs len j top).mp yes)
    exact Nat.le_antisymm h.1 h.2
  · intro split
    refine ⟨fun xs stamp => ∃ k, tag k=stamp ∧ success P Q xs k,?_⟩
    intro xs len i le
    constructor
    · rintro ⟨k,eq,good⟩
      have h := space_law _ _ _ _ _ p q xs k good
      unfold width at h
      rw [len] at h
      have e : k=i := split k i h le eq
      exact e ▸ good
    · intro good
      exact ⟨i,rfl,good⟩

theorem rank_law : RankLaw := by
  intro T P Q a b p q m
  constructor
  · intro i _
    unfold ltN Spaces Cell plusC minusC ifBoth one zero
    split <;> omega
  · apply (tag_law _ _ _ _ _ p q m _).mpr
    rintro i j ⟨x,y⟩ _ e
    change a ≤ i at x
    change i+b ≤ m at y
    unfold eqN Cell ifBoth plusC minusC one zero at e
    rw [ite_eq_left (show a ≤ i ∧ i+b ≤ m from ⟨x,y⟩)] at e
    unfold eqN;split at e <;> omega

theorem seat {m a b i : Nat} (h : i < Spaces m a b) :
    IndexAt a i ≤ m ∧
      ((i=0 ∧ IndexAt a i=0) ∨ (Band m a b (IndexAt a i) ∧ IndexAt a i+1=a+i)) := by
  unfold Spaces plusC minusC one at h
  cases i with
  | zero => exact ⟨Nat.zero_le _,Or.inl ⟨rfl,rfl⟩⟩
  | succ i =>
    have e : IndexAt a (i+1)=a+i := by
      simp [IndexAt,sameN,zero,one,plusC,minusC,choose]
    rw [e]
    exact ⟨by omega,Or.inr ⟨⟨show a ≤ a+i by omega,show a+i+b ≤ m by omega⟩,by omega⟩⟩

theorem stamp_law : StampLaw := by
  intro T P Q a b p q m slots
  constructor
  · rintro ⟨tag,fit,reads⟩
    have split := (tag_law _ _ _ _ _ p q _ _).mp reads
    apply (capacity_law _ _).mp
    refine ⟨fun i => tag (IndexAt a i),fun i h => fit _ (Nat.lt_succ_of_le (seat h).1),
      (label_law _ _).mpr ?_⟩
    intro i j hi hj eq
    obtain ⟨low,x⟩ := seat hi
    obtain ⟨high,y⟩ := seat hj
    change tag (IndexAt a i) = tag (IndexAt a j) at eq
    have pos := p.1
    unfold eqN
    rcases x with ⟨x1,x2⟩|⟨x1,x2⟩ <;> rcases y with ⟨y1,y2⟩|⟨y1,y2⟩
    · omega
    · have e : IndexAt a j = IndexAt a i := split _ _ y1 low eq.symm
      have z : a ≤ IndexAt a j := y1.1
      omega
    · have e : IndexAt a i = IndexAt a j := split _ _ x1 high eq
      have z : a ≤ IndexAt a i := x1.1
      omega
    · have e : IndexAt a i = IndexAt a j := split _ _ x1 high eq
      omega
  · intro le
    have ok := rank_law _ _ _ _ _ p q m
    exact ⟨Cell m a b,fun _ h => Nat.lt_of_lt_of_le (ok.1 _ h) le,ok.2⟩

theorem width_law : WidthLaw := fun _ _ _ _ _ p q m n => stamp_law _ _ _ _ _ p q m (power n)

theorem universal_law : UniversalLaw := by
  intro T P Q a b p q m tag
  constructor
  · rintro h V R S c d u v ⟨e,f⟩
    change a=c at e
    change b=d at f
    subst c;subst d
    exact (tag_law _ _ _ _ _ u v m tag).mpr ((tag_law _ _ _ _ _ p q m tag).mp h)
  · exact fun all => all T P Q a b p q ⟨rfl,rfl⟩
end Parcel
