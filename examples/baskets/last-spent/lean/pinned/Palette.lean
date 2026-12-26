import Lamp

/-! Keep the old one-bit flags. Pack the new record into a single
    independently written field with m possible values. -/
namespace Palette
open Lamp Lamp.Stage RunNames

abbrev Tag := Tape → Nat
def allTag (p : Tag → Prop) := ∀ c, p c
def someTag (p : Tag → Prop) := ∃ c, p c
def eqT (x y : Tape) := x = y
def sameOld (x y : Tape) := x.map oldBit = y.map oldBit
def field : Tag
  | [] => 0
  | once::xs => field xs
  | fresh::xs => 2 * field xs
  | spent::xs => 2 * field xs + 1
def quiet : Nat → Nat → Tape
  | 0, _ => []
  | k+1, i => (if i % 2 = 0 then fresh else spent) :: quiet k (i / 2)
def leading (s : Tape) : Tape := once::s
def rankRow (k i : Nat) :=
  if i < power (k+1) then quiet (k+1) i else leading (quiet k (i - power (k+1)))
def extra : Nat → Nat
  | 0 => 0
  | n+1 => power n

def Amount : Nat → Nat :=
fun n => addN (power n) (extra n)

def Space : Nat → Nat → Tag → Prop :=
fun n slots code => allTape (fun xs => implies (eqN (size xs) n) (ltN (code xs) slots))

def Faithful : Nat → Tag → Prop :=
fun n code => allTape (fun x => allTape (fun y => implies (eqN (size x) n)
  (implies (eqN (size y) n) (implies (sameOld x y)
    (implies (eqN (code x) (code y)) (eqT x y))))))

def LooksLike : Tag → Tape → Tape → Tape → Prop :=
fun code a b z => both (either (sameOld z a) (sameOld z b))
  (either (eqN (code z) (code a)) (eqN (code z) (code b)))

def Clean : Nat → Tag → Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (allStage (fun x => allTape (fun z => implies (eqN (size z) n)
    (implies (LooksLike code (atCell p once s) (atCell p x s) z)
      (either (eqT z (atCell p once s)) (eqT z (atCell p x s)))))))))

def Disjoint : Nat → Tag → Prop :=
fun n code => allTape (fun p => allTape (fun s => implies (InDesk n p s)
  (allTape (fun z => implies (eqN (size z) n)
    (implies (sameOld z (atCell p fresh s)) (neN (code z) (code (atCell p once s))))))))

def Good : Nat → Tag → Prop :=
fun n code => both (Faithful n code) (Clean n code)

def Possible : Nat → Nat → Prop :=
fun n slots => someTag (fun code => both (Space n slots code) (Good n code))

def Assign : Nat → Tag :=
fun n xs => addN (choose (Visits xs) (power n) zero) (field xs)

def SplitLaw : Prop :=
allN (fun n => allTag (fun code => iffP (Good n code)
  (both (Faithful n code) (Disjoint n code))))

def PayloadLaw : Prop :=
allN (fun n => both (Faithful n field) (Space n (power n) field))

def QuietLaw : Prop :=
allN (fun n => allN (fun i => implies (ltN i (power n))
  (both (eqN (size (quiet n i)) n)
    (both (sameOld (quiet n i) (zeros n)) (eqN (field (quiet n i)) i)))))

def LowerLaw : Prop :=
allN (fun n => allN (fun slots => allTag (fun code =>
  implies (Space n slots code) (implies (Good n code) (leN (Amount n) slots)))))

def UpperLaw : Prop :=
allN (fun n => both (Space n (Amount n) (Assign n)) (Good n (Assign n)))

def RangeLaw : Prop :=
allN (fun n => allN (fun slots => iffP (Possible n slots) (leN (Amount n) slots)))

def WidthLaw : Prop :=
allN (fun k => allN (fun b =>
  iffP (Possible (successor k) (power b)) (ltN (successor k) b)))

def EmptyLaw : Prop :=
allN (fun b => Possible zero (power b))

def DeskLaw : Prop :=
both (Possible seventeen (power (successor seventeen)))
     (deny (Possible seventeen (power seventeen)))

private theorem width (n : Nat) (p s : Tape) (x : Stage) (len : InDesk n p s) :
    size (atCell p x s) = n := by
  simpa [size,atCell,InDesk,eqN] using len

private theorem different (p s : Tape) :
    ¬sameOld (atCell p once s) (atCell p fresh s) := by
  simp [sameOld,atCell,oldBit]

private theorem liftOld (p s z : Tape) (h : sameOld z (atCell p once s)) :
    ∃ u v, z = atCell u once v ∧ sameOld u p ∧ sameOld v s := by
  unfold sameOld at *
  induction p generalizing z with
  | nil =>
    cases z with
    | nil => cases h
    | cons y ys =>
      simp only [atCell,List.nil_append, List.map_cons,List.cons.injEq] at h
      have k : y = once := by cases y <;> first | rfl | exact (by cases h.1)
      subst y
      exact ⟨[],ys,rfl,rfl,h.2⟩
  | cons x xs ih =>
    cases z with
    | nil => cases h
    | cons y ys =>
      simp only [atCell,List.cons_append,List.map_cons,List.cons.injEq] at h
      obtain ⟨u,v,e,f,g⟩ := ih ys h.2
      exact ⟨y::u,v,by rw [e]; rfl,by simp only [List.map_cons,h.1,f],g⟩

private theorem split_aux {n : Nat} {c : Tag} (h : Clean n c) : Disjoint n c := by
  intro p s len z hz old eq
  have ne : z ≠ atCell p once s := by
    intro e
    exact different p s (e ▸ old)
  have hit (x : Stage) (hx : oldBit x = false) : z = atCell p x s := by
    have e : sameOld z (atCell p x s) := by
      apply Eq.trans old
      change (atCell p fresh s).map oldBit = _
      simp only [atCell,List.map_append,List.map_cons,hx]
      rfl
    exact (h p s len x z hz ⟨.inr e,.inl eq⟩).resolve_left ne
  have bad := (hit fresh rfl).symm.trans (hit spent rfl)
  simp [atCell] at bad

private theorem split_back {n : Nat} {c : Tag} (h : Faithful n c) (sep : Disjoint n c) :
    Clean n c := by
  intro p s len x z hz pair
  have a := width n p s once len
  have b := width n p s x len
  rcases pair with ⟨old|old,tag|tag⟩
  · exact .inl (h z _ hz a old tag)
  · left
    by_cases k : x = once
    · subst x
      exact h z _ hz a old tag
    obtain ⟨u,v,e,f,g⟩ := liftOld p s z old
    subst z
    have w : InDesk n u v := by simpa [InDesk,eqN,size,atCell] using hz
    have m : oldBit x = false := by cases x <;> first | rfl | contradiction
    have link : sameOld (atCell p x s) (atCell u fresh v) := by
      unfold sameOld at *
      simp only [atCell,List.map_append,List.map_cons,m,f,g]
      rfl
    exact (sep u v w _ b link (Eq.symm tag)).elim
  · right
    by_cases k : x = once
    · subst x
      exact h z _ hz a old tag
    have m : oldBit x = false := by cases x <;> first | rfl | contradiction
    have link : sameOld z (atCell p fresh s) := by
      apply Eq.trans old
      change (atCell p x s).map oldBit = _
      simp only [atCell,List.map_append,List.map_cons,m]
      rfl
    exact (sep p s len z hz link tag).elim
  · exact .inr (h z _ hz b old tag)

theorem split_law : SplitLaw := by
  intro n c
  exact ⟨fun h => ⟨h.1,split_aux h.2⟩, fun h => ⟨h.1,split_back h.1 h.2⟩⟩

private theorem payload_inj (x y : Tape) (h : sameOld x y) (e : field x = field y) :
    x = y := by
  unfold sameOld at *
  induction x generalizing y with
  | nil => simpa using h.symm
  | cons a x ih =>
    cases y with
    | nil => cases h
    | cons b y =>
      simp only [List.map_cons,List.cons.injEq] at h
      cases a <;> cases b <;> try cases h.1
      all_goals
        simp only [field] at e
        first | omega | rw [ih y h.2 (by omega)]

private theorem bound (xs : Tape) :
    field xs < power xs.length ∧ (Visits xs = true → 2 * (field xs + 1) ≤ power xs.length) := by
  unfold power
  induction xs with
  | nil => exact ⟨by decide,by intro e; cases e⟩
  | cons a xs ih =>
    rw [List.length_cons,Nat.pow_succ]
    cases a <;> simp only [field]
    · have step : Visits (fresh::xs) = Visits xs := by
        change flipB false (Visits xs) = _
        cases Visits xs <;> rfl
      rw [step]
      exact ⟨by omega,fun h => by have := ih.2 h; omega⟩
    · constructor <;> intros <;> omega
    · have step : Visits (spent::xs) = Visits xs := by
        change flipB false (Visits xs) = _
        cases Visits xs <;> rfl
      rw [step]
      exact ⟨by omega,fun h => by have := ih.2 h; omega⟩

theorem payload_law : PayloadLaw := by
  intro n
  refine ⟨fun x y _ _ h e => payload_inj x y h e,?_⟩
  intro x hx
  exact (show x.length = n from hx) ▸ (bound x).1

private theorem quiet_dec (n i : Nat) (h : i < power n) :
    size (quiet n i) = n ∧ sameOld (quiet n i) (zeros n) ∧ field (quiet n i) = i := by
  unfold power at *
  induction n generalizing i with
  | zero =>
    simp only [Nat.pow_zero] at h
    exact ⟨rfl,rfl,show 0 = i by omega⟩
  | succ k ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨a,b,c⟩ := ih (i/2) (by omega)
    unfold sameOld zeros at b
    unfold size at a
    simp only [quiet,size,sameOld,zeros,List.replicate_succ,List.length_cons,a,
      List.map_cons,b]
    split <;> simp only [oldBit,field,c] <;> exact ⟨trivial,trivial,by omega⟩

theorem quiet_law : QuietLaw := by
  exact quiet_dec

private theorem rank_len (k i : Nat) (h : i < Amount (k+1)) : size (rankRow k i) = k+1 := by
  change i < power (k+1) + power k at h
  unfold rankRow
  split
  · exact (quiet_dec _ _ (by assumption)).1
  · exact congrArg Nat.succ (quiet_dec k (i-power (k+1)) (by omega)).1

private theorem cross_rank {c : Tag} {k i j : Nat} (sep : Disjoint (k+1) c)
    (hi : i < power (k+1)) (hj : j < power k) :
    c (quiet (k+1) i) ≠ c (leading (quiet k j)) := by
  obtain ⟨len,old,_⟩ := quiet_dec _ _ hi
  obtain ⟨l,w,_⟩ := quiet_dec _ _ hj
  apply sep [] (quiet k j) (congrArg Nat.succ l) _ len
  refine Eq.trans old ?_
  unfold sameOld zeros at w
  simp [zeros,List.replicate_succ,atCell,w]

private theorem rank_inj {c : Tag} {k : Nat} (g : Good (k+1) c) :
    Separate (Amount (k+1)) (fun i => c (rankRow k i)) := by
  have sep := ((split_law _ _).mp g).2
  intro i j hi hj eq
  change i < power (k+1) + power k at hi
  change j < power (k+1) + power k at hj
  change c (rankRow k i) = c (rankRow k j) at eq
  unfold rankRow at eq
  split at eq <;> split at eq
  · obtain ⟨a,b,c₁⟩ := quiet_dec (k+1) i (by assumption)
    obtain ⟨d,e,c₂⟩ := quiet_dec (k+1) j (by assumption)
    have he := g.1 _ _ a d (Eq.trans b (Eq.symm e)) eq
    exact c₁.symm.trans ((congrArg field he).trans c₂)
  · exact (cross_rank sep (by assumption) (by omega) eq).elim
  · exact (cross_rank sep (by assumption) (by omega) eq.symm).elim
  · obtain ⟨a,b,c₁⟩ := quiet_dec k (i-power (k+1)) (by omega)
    obtain ⟨d,e,c₂⟩ := quiet_dec k (j-power (k+1)) (by omega)
    have he := g.1 (leading (quiet k (i-power (k+1)))) (leading (quiet k (j-power (k+1)))) (congrArg Nat.succ a) (congrArg Nat.succ d)
      (show sameOld (leading _) (leading _) from congrArg (List.cons true) (Eq.trans b (Eq.symm e))) eq
    have eij : i-power (k+1) = j-power (k+1) :=
      c₁.symm.trans ((congrArg field he).trans c₂)
    unfold eqN
    omega

theorem lower_law : LowerLaw := by
  intro n slots c fits g
  cases n with
  | zero => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (c []))) (fits [] rfl)
  | succ k =>
    exact (capacity_law _ _).mp
      ⟨fun i => c (rankRow k i), fun i h => fits _ (rank_len k i h),
        (label_law _ _).mpr (rank_inj g)⟩

private theorem visits_eq {x y : Tape} (h : sameOld x y) : Visits x = Visits y := by
  unfold sameOld at h
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons b y => cases h
  | cons a x ih =>
    cases y with
    | nil => cases h
    | cons b y =>
      simp only [List.map_cons,List.cons.injEq] at h
      change flipB (oldBit a) (Visits x) = flipB (oldBit b) (Visits y)
      rw [h.1,ih h.2]

private theorem switch (p s : Tape) :
    Visits (atCell p once s) = !Visits (atCell p fresh s) := by
  induction p with
  | nil =>
    change flipB true (Visits s) = !(flipB false (Visits s))
    cases Visits s <;> rfl
  | cons y p ih =>
    change flipB (oldBit y) (Visits (atCell p once s)) =
      !(flipB (oldBit y) (Visits (atCell p fresh s)))
    rw [ih]
    cases oldBit y <;> cases Visits (atCell p fresh s) <;> rfl

private theorem fits_assign (n : Nat) : Space n (Amount n) (Assign n) := by
  intro x hx
  unfold ltN Assign Amount addN choose zero
  change x.length = n at hx
  have lo := (bound x).1
  have hi := (bound x).2
  rw [hx] at lo hi
  cases eq : Visits x
  · simp only [Bool.false_eq_true,ite_false]
    omega
  · specialize hi eq
    cases n with
    | zero =>
      have emp := List.eq_nil_of_length_eq_zero hx
      subst x
      cases eq
    | succ n =>
      rw [show power (n+1) = 2 * power n by unfold power; rw [Nat.pow_succ,Nat.mul_comm]] at hi
      simp only [extra,ite_true]
      omega

theorem upper_law : UpperLaw := by
  intro n
  refine ⟨fits_assign n,(split_law _ _).mpr ⟨?_,?_⟩⟩
  · intro a b _ _ eq tag
    unfold eqN Assign addN at tag
    rw [visits_eq eq] at tag
    exact payload_inj a b eq (Nat.add_left_cancel tag)
  · intro p s len z hz eq tag
    have a : field z < power n := (payload_law n).2 z hz
    have b : field (atCell p once s) < power n := (payload_law n).2 _ (width _ _ _ _ len)
    unfold Assign addN choose zero at tag
    rw [visits_eq eq,switch] at tag
    cases e : Visits (atCell p fresh s) <;> rw [e] at tag <;> simp at tag <;> omega

theorem range_law : RangeLaw := by
  intro n m
  constructor
  · rintro ⟨c,s,g⟩
    exact lower_law n m c s g
  · intro h
    exact ⟨Assign n,fun x e => Nat.lt_of_lt_of_le ((upper_law n).1 x e) h,(upper_law n).2⟩

theorem width_law : WidthLaw := by
  intro k b
  refine Iff.trans (range_law _ _) ?_
  change 2^(k+1)+2^k ≤ 2^b ↔ k+1 < b
  have step (i j : Nat) (h : i ≤ j) : 2^i ≤ (2:Nat)^j :=
    Nat.pow_le_pow_right (by decide) h
  constructor
  · intro h
    by_cases h' : b ≤ k+1
    · have := step _ _ h'
      have pos : 0 < 2^k := Nat.pow_pos (by decide)
      omega
    · omega
  · intro h
    refine Nat.le_trans ?_ (step (k+1+1) b h)
    have := step k (k+1) (Nat.le_succ k)
    rw [Nat.pow_succ 2 (k+1)]
    omega

theorem empty_law : EmptyLaw := by
  intro b
  exact (range_law _ _).mpr (show 1 ≤ 2^b from Nat.pow_pos (by decide))

theorem desk_law : DeskLaw := by
  exact ⟨(width_law 16 _).mpr (show 17 < 18 by decide),
    fun h => Nat.lt_irrefl 17 ((width_law 16 _).mp h)⟩

end Palette
