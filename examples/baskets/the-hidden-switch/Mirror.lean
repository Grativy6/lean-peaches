import Sight
namespace Switch
open RunNames Retired Parcel OneStep

def agreesBit (x y : Bool) := x == y
def eitherBits (p q : Prop) := p ∨ q
def Spin : Seen → Table :=
fun v i b => choose (agreesBit b (v i)) (classes i) (minusC thirteen (classes i))

def Aligned : Seen → Prop :=
fun v => allN (fun i => allN (fun j =>
   implies (ltN i high) (implies (ltN j high)
     (implies (eqN (plusC (classes i) (classes j)) thirteen) (eqB (v i) (v j))))))

def TwoValues : Table → Table → Prop :=
fun f g => allN (fun i => implies (ltN i high)
   (eitherBits (both (eqN (f i off) (g i off)) (eqN (f i lit) (g i lit)))
      (both (eqN (f i off) (g i lit)) (eqN (f i lit) (g i off)))))

def OrientationLaw : Prop :=
allSeen (fun v => iffP (aware reserve reserve fortyTwo (Spin v)) (Aligned v))

def RangeLaw : Prop :=
allSeen (fun v => both (Within high fourteen (Spin v))
  (both (Changes high onEvery (Spin v)) (deny (common reserve reserve fortyTwo (Spin v)))))

def PairLaw : Prop :=
allSeen (fun v => allSeen (fun w => TwoValues (Spin v) (Spin w)))

def WrongLaw : Prop :=
both (aware reserve reserve fortyTwo (Spin empty))
  (both (deny (aware reserve reserve fortyTwo (Spin (singleton fifteen))))
    (TwoValues (Spin empty) (Spin (singleton fifteen))))

def InvarianceLaw : Prop :=
allTable (fun f => allTable (fun g =>
  implies (TwoValues f g) (iffP (common reserve reserve fortyTwo f)
    (common reserve reserve fortyTwo g))))

theorem cls (i : Nat) (h : i<43) : classes i<14 := (band_law 42 15 15 (show 1≤15 by decide)).1 i h

theorem in_range (i : Nat) :
    classes i=(if 15≤i ∧ i≤27 then i-14 else 0) := by
  change (if 15≤i ∧ i+15≤42 then 1+(i-15) else 0)=_
  split <;> split <;> omega

theorem sections (f : Table) : aware reserve reserve 42 f ↔
    ∀ i j, i<43 → j<43 → ∀ b, f i b=f j b → classes i=classes j := by
  constructor
  · intro ok i j l t b e
    have h := (tag_law _ _ _ _ _ fixed_law fixed_law 42 _).mp (ok b)
    by_cases d : i=j
    · exact congrArg _ d
    have a : ¬ (15≤i ∧ i≤27) :=
      fun x => d (h i j (show 15≤i ∧ i+15≤42 by omega) (show j≤42 by omega) e)
    have c : ¬ (15≤j ∧ j≤27) :=
      fun x => (Ne.symm d) (h j i (show 15≤j ∧ j+15≤42 by omega) (show i≤42 by omega) e.symm)
    rw [in_range i,in_range j,ite_eq_right a,ite_eq_right c]
  · intro ok b
    apply (tag_law _ _ _ _ _ fixed_law fixed_law 42 _).mpr
    intro i j l t eq
    have split := (tag_law _ _ _ _ _ fixed_law fixed_law 42 _).mp
      (rank_law _ _ _ _ _ fixed_law fixed_law 42).2
    change 15≤i ∧ i+15≤42 at l
    exact split i j l t (ok i j (by omega) (Nat.lt_succ_of_le t) b eq)

theorem orientation_law : OrientationLaw := by
  intro v
  constructor
  · intro ok i j xi yj h
    change classes i + classes j=13 at h
    change v i=v j
    have impossible := (sections _).mp ok i j xi yj false
    unfold Spin agreesBit choose minusC thirteen at impossible
    cases a : v i <;> cases b : v j <;> simp [a,b] at impossible ⊢ <;> omega
  · intro together
    apply (sections _).mpr
    intro i j l t b e
    have x := cls i l
    have y := cls j t
    have eq : classes i+classes j=13 → v i=v j := fun s => together i j l t s
    unfold Spin agreesBit choose minusC thirteen at e
    cases a : v i <;> cases c : v j <;> cases b <;> simp [a,c] at e eq <;> omega

theorem range_law : RangeLaw := by
  intro v
  refine ⟨?_,?_,?_⟩
  · intro i l b
    have u := cls i l
    change Spin v i b<14
    unfold Spin choose minusC thirteen;split <;> omega
  · intro i l
    have u := cls i l
    change (true=true) ↔ Spin v i false≠Spin v i true
    unfold Spin choose agreesBit minusC thirteen
    cases v i <;> simp <;> omega
  · intro yes
    have b := (common_law _ _ _ _ _ fixed_law fixed_law 42 _).mp yes
    have e : Spin v 0 (v 0)=Spin v 27 (!(v 27)) := by
      unfold Spin choose agreesBit
      cases v 0 <;> cases v 27 <;> rfl
    have bad : 0=13 := b 0 27 _ _ (show 0<43 by decide) (show 27<43 by decide) e
    contradiction

theorem pair_law : PairLaw := by
  intro v w i _
  unfold eitherBits both eqN Spin choose agreesBit off lit
  cases v i <;> cases w i <;> simp

theorem wrong_law : WrongLaw := by
  refine ⟨(orientation_law empty).mpr (fun _ _ _ _ _ => rfl),?_,pair_law _ _⟩
  intro good
  have bad : true=false := (orientation_law _).mp good 15 26 (show 15<43 by decide)
    (show 26<43 by decide) rfl
  contradiction

theorem carries (f g : Table) (same : TwoValues f g) (i : Nat) (l : i<43) (b : Bool) :
    ∃ d,g i b = f i d := by
  rcases same i l with ⟨a,c⟩|⟨a,c⟩
  · cases b
    · exact ⟨false,Eq.symm a⟩
    · exact ⟨true,Eq.symm c⟩
  · cases b
    · exact ⟨true,Eq.symm c⟩
    · exact ⟨false,Eq.symm a⟩

theorem transport (f g : Table) (same : TwoValues f g) (good : common reserve reserve 42 f) :
    common reserve reserve 42 g := by
  obtain ⟨read,valid⟩ := good
  refine ⟨read,?_⟩
  intro xs len i top b
  obtain ⟨d,eq⟩ := carries f g same i (Nat.lt_succ_of_le top) b
  rw [eq];exact valid xs len i top d

theorem invariance_law : InvarianceLaw := by
  intro f g same
  refine ⟨transport f g same,transport g f ?_⟩
  intro i l
  rcases same i l with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨Eq.symm a,Eq.symm b⟩
  · exact Or.inr ⟨Eq.symm b,Eq.symm a⟩
end Switch
