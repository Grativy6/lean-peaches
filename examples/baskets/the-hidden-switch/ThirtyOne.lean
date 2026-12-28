import TwoStates
namespace Switch
open RunNames Retired Parcel OneStep

def high := 43
def thirteen := 13
def thirty := 30
def thirtyOne := 31
def twentyEight := 28
def classes := Cell 42 15 15
def spread (e : Nat) : Seen := fun i => decide (i<15 ∨ 27<i ∨ i<15+e)

def Changed : Seen → Seen :=
fun w => Split high classes w

def Live : Seen → Seen :=
fun w i => w (plusC fifteen i)

def Fee : Seen → Nat :=
fun w => choose (Changed w zero) one zero

def Need : Seen → Nat :=
fun w => plusC fourteen (plusC (count thirteen (Live w)) (Fee w))

def Possible : Nat → Nat → Prop :=
fun slots wanted => someSeen (fun w => both (supply reserve reserve fortyTwo w slots)
   (leN wanted (count high w)))

def PatternLaw : Prop :=
allSeen (fun w => allN (fun slots => iffP (supply reserve reserve fortyTwo w slots)
    (leN (Need w) slots)))

def InitialLaw : Prop :=
allN (fun slots => allN (fun wanted => implies (leN slots fourteen)
   (iffP (Possible slots wanted) (both (eqN slots fourteen) (eqN wanted zero)))))

def EnvelopeLaw : Prop :=
allN (fun extra => allN (fun wanted => iffP (Possible (plusC fifteen extra) wanted)
   (both (leN wanted high) (leN wanted (plusC thirty extra)))))

def CeilingLaw : Prop :=
allN (fun wanted => iffP (Possible (power four) wanted) (leN wanted thirtyOne))

def EveryLaw : Prop :=
allN (fun slots => iffP (Possible slots high) (leN twentyEight slots))

theorem live_class (w : Seen) (k : Nat) (l : k<13) : Changed w (k+1) = Live w k := by
  have member : classes (15+k)=k+1 := by
    change (if 15≤15+k ∧ 15+k+15≤42 then 1+(15+k-15) else 0)=k+1
    split <;> omega
  have same : Changed w (k+1)=true ↔ w (15+k)=true := by
    constructor
    · intro h
      obtain ⟨i,_,a,t⟩ := (split_law 43 classes w (k+1)).mp h
      change (if 15≤i ∧ i+15≤42 then 1+(i-15) else 0)=k+1 at a
      have e : i=15+k := by split at a <;> omega
      subst i;exact t
    · intro h
      exact (split_law 43 classes w (k+1)).mpr ⟨15+k,show 15+k<43 by omega,member,h⟩
  change Changed w (k+1)=w (15+k)
  cases x : Changed w (k+1) <;> cases y : w (15+k) <;> simp_all only [Bool.false_eq_true,iff_false,not_true_eq_false]

theorem extra_count (w : Seen) (k : Nat) (l : k≤13) :
    count (k+1) (Changed w)= count k (Live w)+Fee w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [count,ih (by omega),live_class w k l,count]
    omega

theorem pattern_law : PatternLaw := by
  intro w slots
  have t := cost_law _ _ _ _ _ fixed_law fixed_law 42 w slots
  have h : 14 + count 14 (Changed w)=14+(count 13 (Live w)+Fee w) := by
    rw [extra_count w 13 (Nat.le_refl _)]
  exact Iff.trans t (show (14 + count 14 (Changed w) ≤ slots) ↔ (14+(count 13 (Live w)+Fee w)≤slots)
    by rw [h])

theorem concat_count (w : Seen) (a b : Nat) :
    count (a+b) w=count a w+count b (fun i => w (a+i)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ,count,ih,count,Nat.add_assoc]

theorem bounded_count (n : Nat) (w : Seen) : count n w ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count];split <;> omega

theorem absent (n : Nat) (w : Seen) (h : ∀ i,i<n → w i=false) : count n w=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,h n (by omega),ih (fun i l => h i (by omega))];rfl

theorem bound (w : Seen) :
    count 43 w ≤ count 13 (Live w)+30*Fee w ∧ Fee w≤1 := by
  have e : count 43 w=count 15 w+count 13 (Live w)+count 15 (fun i => w (28+i)) :=
    (concat_count w 28 15).trans (congrArg (· + count 15 (fun i => w (28+i))) (concat_count w 15 13))
  unfold Fee choose zero one
  cases h : Changed w 0
  · have no (i : Nat) (lim : i<43) (out : i<15 ∨ 27<i) : w i=false := by
      have c : classes i=0 := by
        change (if 15≤i ∧ i+15≤42 then 1+(i-15) else 0)=0
        split <;> omega
      cases x : w i
      · rfl
      · have z : Changed w 0=true := (split_law 43 classes w 0).mpr ⟨i,lim,c,x⟩
        rw [h] at z;contradiction
    have a := absent 15 w (fun i l => no i (by omega) (by omega))
    have b := absent 15 (fun i => w (28+i)) (fun i l => no _ (by omega) (by omega))
    simp only [Bool.false_eq_true,ite_false]
    omega
  · have a := bounded_count 15 w
    have b := bounded_count 15 (fun i => w (28+i))
    simp only [ite_true];omega

theorem initial_law : InitialLaw := by
  intro slots wanted cap
  change slots≤14 at cap
  constructor
  · rintro ⟨w,s,e⟩
    have low : 14+(count 13 (Live w)+Fee w)≤slots := (pattern_law _ _).mp s
    have lim := bound w
    change wanted≤count 43 w at e
    change slots=14 ∧ wanted=0;omega
  · rintro ⟨hs,hw⟩
    change slots=14 at hs
    change wanted=0 at hw
    subst slots;subst wanted
    exact ⟨empty,(pattern_law _ _).mpr (show Need empty≤14 by decide +kernel),Nat.zero_le _⟩

theorem spread_limit (e n : Nat) : count n (Live (spread e)) ≤ e ∨ 13<n := by
  induction n with
  | zero => exact .inl (Nat.zero_le _)
  | succ n ih =>
    by_cases l : n<13
    · by_cases small : n<e
      · exact Or.inl (Nat.le_trans (bounded_count _ _) small)
      · have z : Live (spread e) n=false := decide_eq_false (show ¬(15+n<15 ∨ 27<15+n ∨ 15+n<15+e) by omega)
        rw [count,z];simp only [Bool.false_eq_true,ite_false];omega
    · exact .inr (by omega)

theorem spread_price (e : Nat) (l : e≤13) :
    Need (spread e) ≤ 15+e ∧ count 43 (spread e)=30+e := by
  constructor
  · have h := spread_limit e 13
    have t := (bound (spread e)).2
    change 14 + (count 13 (Live (spread e))+Fee (spread e)) ≤ 15+e;omega
  · have table : ∀ i : Fin 14, count 43 (spread i.val)=30+i.val := by decide +kernel
    exact table ⟨e,by omega⟩

theorem envelope_law : EnvelopeLaw := by
  intro extra wanted
  change Possible (15+extra) wanted ↔ wanted≤43 ∧ wanted≤30+extra
  constructor
  · rintro ⟨w,h,n⟩
    have low : 14+(count 13 (Live w)+Fee w) ≤ 15+extra := (pattern_law _ _).mp h
    change wanted≤count 43 w at n
    have cap := bounded_count 43 w
    have lim := bound w
    omega
  · rintro ⟨x,y⟩
    obtain ⟨low,num⟩ := spread_price (min extra 13) (Nat.min_le_right _ _)
    refine ⟨_,(pattern_law _ _).mpr (Nat.le_trans low (by omega)),?_⟩
    change wanted ≤ count 43 (spread (min extra 13));omega

theorem ceiling_law : CeilingLaw := by
  intro wanted
  exact Iff.trans (envelope_law 1 wanted) (show (wanted≤43 ∧ wanted≤31) ↔ wanted≤31 by omega)

theorem every_law : EveryLaw := by
  intro slots
  by_cases low : slots≤14
  · exact Iff.trans (initial_law slots 43 low) (show (slots=14 ∧ 43=0) ↔ 28≤slots by omega)
  · obtain ⟨k,e⟩ : ∃ k,slots=15+k := ⟨slots-15,by omega⟩
    rw [e]
    exact Iff.trans (envelope_law k 43) (show (43≤43 ∧ 43≤30+k) ↔ 28≤15+k by omega)
end Switch
