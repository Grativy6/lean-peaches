import Mirror
import Calendar
namespace Switch
open RunNames Retired Parcel
open Calendar (Quiet FitsDates)

def thirtySix := 36
def fromCut (k : Nat) := if k<21 then k else k+7
def toCut (k : Nat) := if 15≤k ∧ k<21 then 41-k else 27
def bridgeX (x : Label) (i : Nat) := if i<6 then 15+i else x (i-6)
def bridgeY (y : Label) (i : Nat) := if i<6 then 27 else y (i-6)

def Agreed : Nat → Label → Label → Seen → Seen → Prop :=
fun n x y v w => allN (fun k => implies (ltN k n)
  (eqB (agreesBit (v (x k)) (v (y k))) (agreesBit (w (x k)) (w (y k)))))

def Decisive : Nat → Label → Label → Prop :=
fun n x y => allSeen (fun v => allSeen (fun w =>
  implies (Agreed n x y v w)
    (iffP (aware reserve reserve fortyTwo (Spin v))
          (aware reserve reserve fortyTwo (Spin w)))))

def Settles : Nat → Label → Label → Prop :=
fun n x y => allSeen (fun v => implies (Quiet n x y v) (Aligned v))

def Spares : Nat → Prop :=
fun limit => anyPos (fun n => someMap (fun x => someMap (fun y =>
  both (leN n limit) (both (FitsDates high n x y) (Decisive n x y)))))

def SameLaw : Prop :=
allN (fun n => allMap (fun x => allMap (fun y =>
  iffP (Decisive n x y) (Settles n x y))))

def LinksLaw : Prop :=
both (FitsDates high thirtySix fromCut toCut)
  (allSeen (fun v => iffP (Quiet thirtySix fromCut toCut v)
                          (aware reserve reserve fortyTwo (Spin v))))

def ShortLaw : Prop :=
allN (fun n => allMap (fun x => allMap (fun y =>
  implies (ltN n thirtySix) (implies (FitsDates high n x y)
    (someSeen (fun v => both (Agreed n x y empty v)
      (deny (aware reserve reserve fortyTwo (Spin v)))))))))

def ThirtySixLaw : Prop :=
allN (fun limit => iffP (Spares limit) (leN thirtySix limit))

theorem all_yes (n : Nat) (x y : Label) (v : Seen) (h : Quiet n x y v) :
    Agreed n x y empty v := by
  intro i l
  unfold eqB agreesBit empty
  rw [show v (x i) = v (y i) from h i l]
  cases v (y i) <;> rfl

theorem square (a b c d : Bool) :
    agreesBit a b=agreesBit c d ↔ agreesBit a c=agreesBit b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem same_law : SameLaw := by
  intro n x y
  constructor
  · intro cert v h
    exact (orientation_law v).mp ((cert empty v (all_yes _ _ _ _ h)).mp wrong_law.1)
  · intro sufficient v w agree
    let difference : Seen := fun i => agreesBit (v i) (w i)
    have good : Quiet n x y difference :=
      fun i h => (square _ _ _ _).mp (agree i h)
    have answers (i j : Nat) (l : i<43) (r : j<43) (sum : classes i+classes j=13) :
        v i=v j ↔ w i=w j := by
      have e := (square (v i) (v j) (w i) (w j)).mpr (sufficient difference good i j l r sum)
      unfold agreesBit at e
      have sameBits (a b c d : Bool) (h : (a == b)=(c == d)) : a=b ↔ c=d := by
        cases a <;> cases b <;> cases c <;> cases d <;> first | decide | contradiction
      exact sameBits _ _ _ _ e
    exact Iff.trans (orientation_law v)
      (Iff.trans (show Aligned v ↔ Aligned w from
        ⟨fun a i j l r e => (answers i j l r e).mp (a i j l r e),
         fun a i j l r e => (answers i j l r e).mpr (a i j l r e)⟩) (orientation_law w).symm)

theorem endpoints (k : Nat) (h : k<36) :
    fromCut k<43 ∧ toCut k<43 ∧ classes (fromCut k)+classes (toCut k)=13 := by
  rw [in_range,in_range]
  unfold fromCut toCut
  split <;> split <;> grind

theorem listed (i j : Nat) (l : i<43) (r : j<43) (sum : classes i+classes j=13) :
    ∃ k,k<36 ∧ ((fromCut k=i ∧ toCut k=j) ∨ (fromCut k=j ∧ toCut k=i)) := by
  rw [in_range,in_range] at sum
  by_cases early : i<21
  · exact ⟨i,by omega,Or.inl (by unfold fromCut toCut;grind)⟩
  · by_cases other : j<21
    · exact ⟨j,by omega,Or.inr (by unfold fromCut toCut;grind)⟩
    · by_cases high : i=27
      · exact ⟨j-7,by omega,Or.inr (by unfold fromCut toCut;grind)⟩
      · exact ⟨i-7,by omega,Or.inl (by unfold fromCut toCut;grind)⟩

theorem links_law : LinksLaw := by
  constructor
  · exact fun k l => ⟨(endpoints k l).1,(endpoints k l).2.1⟩
  · intro v
    refine Iff.trans ?_ (orientation_law v).symm
    constructor
    · intro h i j l r sum
      obtain ⟨k,hk,e⟩ := listed i j l r sum
      have good : v (fromCut k)=v (toCut k) := h k hk
      unfold eqB
      rcases e with ⟨a,b⟩|⟨a,b⟩
      · rwa [a,b] at good
      · rw [a,b] at good; exact good.symm
    · intro h k l
      obtain ⟨a,b,c⟩ := endpoints k l
      exact h _ _ a b c

theorem joined (v : Seen) (yes : Aligned v) (more : ∀ i,15≤i → i≤20 → v i=v 27)
    (i : Nat) (l : i<43) : v i=v 27 := by
  by_cases inside : 15≤i ∧ i≤27
  · by_cases first : i≤20
    · exact more i inside.1 first
    · by_cases endpt : i=27
      · rw [endpt]
      · have e : classes i+classes (41-i)=13 := by rw [in_range,in_range];grind
        exact Eq.trans (yes i (41-i) l (show 41-i<43 by omega) e) (more _ (by omega) (by omega))
  · apply yes i 27 l (show 27<43 by decide)
    change classes i+13=13
    rw [in_range,ite_eq_right inside]

theorem short_law : ShortLaw := by
  intro n x y small fit
  change n<36 at small
  have permitted : FitsDates 43 (6+n) (bridgeX x) (bridgeY y) := by
    intro i l
    change i<6+n at l
    unfold bridgeX bridgeY both ltN
    by_cases h : i<6
    · rw [ite_eq_left h,ite_eq_left h]; omega
    · rw [ite_eq_right h,ite_eq_right h]; exact fit _ (show i-6<n by omega)
  obtain ⟨v,h,first,second,l,r,diff⟩ := Calendar.short_law 43 (6+n) _ _
    (show 6+n+1<43 by omega) permitted
  have prior : Quiet n x y v := by
    intro k l
    change k<n at l
    have e : v (bridgeX x (6+k))=v (bridgeY y (6+k)) := h _ (show 6+k<6+n by omega)
    unfold bridgeX bridgeY at e
    rw [ite_eq_right (show ¬6+k<6 by omega),ite_eq_right (show ¬6+k<6 by omega),
      show 6+k-6=k by omega] at e
    exact e
  refine ⟨v,all_yes _ _ _ _ prior,?_⟩
  intro good
  have more (i : Nat) (lo : 15≤i) (up : i≤20) : v i=v 27 := by
    have e : v (bridgeX x (i-15))=v (bridgeY y (i-15)) := h _ (show i-15<6+n by omega)
    unfold bridgeX bridgeY at e
    rw [ite_eq_left (show i-15<6 by omega),ite_eq_left (show i-15<6 by omega),
        show 15+(i-15)=i by omega] at e
    exact e
  have level := joined v ((orientation_law v).mp good) more
  exact diff ((level first l).trans (level second r).symm)

theorem thirty_six_law : ThirtySixLaw := by
  intro limit
  constructor
  · rintro ⟨n,x,y,budget,fit,works⟩
    change n≤limit at budget
    change 36≤limit
    by_cases e : n<36
    · obtain ⟨v,h,bad⟩ := short_law n x y e fit
      exact (bad ((works empty v h).mp wrong_law.1)).elim
    · omega
  · intro h
    exact ⟨36,fromCut,toCut,h,links_law.1,(same_law 36 _ _).mpr fun v yes =>
      (orientation_law v).mp ((links_law.2 v).mp yes)⟩
end Switch
