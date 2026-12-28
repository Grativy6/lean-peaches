import TotalFirst
open RunNames LineItems TotalFirst
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def allTests : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | x+1, p => allTests x p && p x
theorem allTests_iff (n : Nat) (p : Nat → Bool) :
    allTests n p = true ↔ ∀ i,i<n → p i=true := by
  induction n with
  | zero => simp [allTests]
  | succ n ih =>
    rw [allTests,Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,l⟩ i hi => by
      by_cases e : i=n
      · exact e.symm ▸ l
      · exact h i (by omega),
      fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩

theorem positiveCheck (c : View) (n : Nat)
    (q : allTests n (fun i => decide (0<c i))=true) :
    Positive n c := by
  intro i hi
  exact show 0<c i from of_decide_eq_true ((allTests_iff _ _).mp q i hi)

theorem billCheck (n b : Nat) (c t : View) (v z : Nat)
    (bill : Bill n b c t=v) (cut : Cutoff n c t=z) :
    Bill n b c t=v ∧ Cutoff n c t=z := ⟨bill,cut⟩

theorem liveCheck (n b : Nat) (c t : View) (pos : Positive n c)
    (p : decide (Bill n b c t≤power b)=true) :
    Possible n b c t := (exact_law _ _ _ _).mpr ⟨pos,of_decide_eq_true (p:=Bill n b c t≤power b) p⟩

theorem zeroCheck (n : Nat) (c t : View) (pos : Positive n c)
    (p : decide (Bill n 0 c t≤power 0)=true) :
    Pay n 0 c t := by
  refine ⟨liveCheck n 0 c t pos p,?_⟩
  intro i hi
  exact False.elim (Nat.not_lt_zero _ hi)

theorem minCheck (n j : Nat) (c t : View) (pos : Positive n c)
    (p : decide (Bill n (j+1) c t≤power (j+1))=true)
    (q : decide (power j < Bill n j c t)=true) :
    Pay n (j+1) c t := by
  exact (minimum_law n j c t).mpr ⟨liveCheck _ _ _ _ pos p,
      show power j<Bill n j c t from of_decide_eq_true q⟩

theorem neverCheck (n : Nat) (c t : View) (pos : Positive n c)
    (q : decide (power (Cutoff n c t)<Bill n (Cutoff n c t) c t)=true) :
    ¬Ever n c t := by
  apply (never_law _ _ _ pos).mpr
  unfold ltN;exact of_decide_eq_true q

theorem overCheck (n b : Nat) (c t : View) (bad : decide (power b < Bill n b c t)=true) :
    ¬ Possible n b c t := by
  intro h
  exact Nat.not_le_of_lt (of_decide_eq_true bad) ((exact_law _ _ _ _).mp h).2

theorem codeCheck (n b : Nat) (c t w p : View) (fit : Possible n b c t)
    (widths : allTests n (fun i => sameN (w i) (Least b c t i))=true)
    (values : allTests n (fun i => sameN (p i) (Place n (Least b c t) i))=true) :
    Code n b c t w p := by
  have h := (construction_law _ _ _ _).mpr ((exact_law _ _ _ _).mp fit)
  have x (i : Nat) (hi : i<n) : w i=Least b c t i :=
    of_decide_eq_true ((allTests_iff _ _).mp widths i hi)
  have y (i : Nat) (hi : i<n) : p i=Place n (Least b c t) i :=
    of_decide_eq_true ((allTests_iff _ _).mp values i hi)
  refine ⟨h.1,?_,?_⟩
  · intro i hi
    rw [x i hi,y i hi]
    exact h.2.1 i hi
  · intro u i j hu hi hj a d
    unfold Head at a d
    rw [x i hi,y i hi] at a
    rw [x j hj,y j hj] at d
    exact h.2.2 u i j hu hi hj a d

theorem packetCheck (n b : Nat) (c t w p : View) (i x v d : Nat)
    (ok : Code n b c t w p)
    (hi : decide (i<n)=true) (hx : decide (x<c i)=true)
    (payload : Word w p i x=v) (stop : b-w i=d) :
    v<power b ∧ d≤t i ∧ Head w i v=p i ∧ Tail w i v=x ∧
       (∀ j,j<n → (Head w j v=p j ↔ i=j)) ∧
       (∀ y,y<c i → Head w i (Word w p i y)=p i) := by
  have u := of_decide_eq_true hi
  have a := of_decide_eq_true hx
  subst d v
  obtain ⟨lim,r,s⟩ := word_law _ _ _ _ _ _ i x ok u a
  exact ⟨lim,(ok.2.1 i u).2.1,r,s,fun j hj => stop_law _ _ _ _ _ _ i j x ok u hj a,
    fun y hy => (word_law _ _ _ _ _ _ i y ok u hy).2.1⟩

theorem decodeCheck (n b : Nat) (c t w p : View) (v : Nat)
    (ok : Code n b c t w p) :
    (∃ i x,i<n ∧ x<c i ∧ Word w p i x=v) ↔
    (∃ i,i<n ∧ Head w i v=p i ∧ Tail w i v<c i) := by
  constructor
  · rintro ⟨i,x,hi,hx,rfl⟩
    obtain ⟨_,q,a⟩ := word_law _ _ _ _ _ _ i x ok hi hx
    refine ⟨i,hi,q,?_⟩
    unfold eqN at a;rw [a];exact hx
  · rintro ⟨i,hi,x,y⟩
    refine ⟨i,Tail w i v,hi,y,?_⟩
    have r := Nat.div_add_mod v (power (w i))
    unfold Head quotient at x
    rw [x,Nat.mul_comm] at r
    exact r
def counts0 (i : Nat) : Nat := [1, 4, 10, 12, 8][i]?.getD 0
def limits0 (i : Nat) : Nat := [3, 3, 3, 3, 3][i]?.getD 0
theorem positive_0 : Positive 5 counts0 := by
  exact positiveCheck counts0 5 rfl
theorem bill_0 : Bill 5 6 counts0 limits0=56 ∧ Cutoff 5 counts0 limits0=7 := by
  exact billCheck 5 6 counts0 limits0 56 7 rfl rfl
theorem lower_0 : Pay 5 6 counts0 limits0 := by
  exact minCheck 5 5 counts0 limits0 positive_0 rfl rfl
def widths0 (i : Nat) : Nat := [3, 3, 4, 4, 3][i]?.getD 0
def codes0 (i : Nat) : Nat := [4, 5, 0, 1, 6][i]?.getD 0
theorem fits_0 : Possible 5 6 counts0 limits0 := by
  exact liveCheck 5 6 counts0 limits0 positive_0 rfl
theorem code_0 : Code 5 6 counts0 limits0 widths0 codes0 := by
  exact codeCheck 5 6 counts0 limits0 widths0 codes0 fits_0 rfl rfl
theorem word_0 : 9<power 6 ∧ 2≤limits0 2 ∧ Head widths0 2 9=codes0 2 ∧ Tail widths0 2 9=9 ∧ (∀ j,j<5 → (Head widths0 j 9=codes0 j ↔ 2=j)) ∧ (∀ y,y<counts0 2 → Head widths0 2 (Word widths0 codes0 2 y)=codes0 2) := by
  exact packetCheck 5 6 counts0 limits0 widths0 codes0 2 9 9 2 code_0 rfl rfl rfl rfl
