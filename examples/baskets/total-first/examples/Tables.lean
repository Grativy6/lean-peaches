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
def counts1 (i : Nat) : Nat := [1, 4, 10, 12, 8][i]?.getD 0
def limits1 (i : Nat) : Nat := [3, 3, 3, 3, 3][i]?.getD 0
theorem positive_1 : Positive 5 counts1 := by
  exact positiveCheck counts1 5 rfl
theorem bill_1 : Bill 5 5 counts1 limits1=48 ∧ Cutoff 5 counts1 limits1=7 := by
  exact billCheck 5 5 counts1 limits1 48 7 rfl rfl
theorem lower_1 : Pay 5 6 counts1 limits1 := by
  exact minCheck 5 5 counts1 limits1 positive_1 rfl rfl
theorem fail_1 : ¬ Possible 5 5 counts1 limits1 := by
  exact overCheck 5 5 counts1 limits1 rfl
def counts2 (i : Nat) : Nat := [1, 4, 3][i]?.getD 0
def limits2 (i : Nat) : Nat := [3, 3, 3][i]?.getD 0
theorem positive_2 : Positive 3 counts2 := by
  exact positiveCheck counts2 3 rfl
theorem bill_2 : Bill 3 3 counts2 limits2=9 ∧ Cutoff 3 counts2 limits2=5 := by
  exact billCheck 3 3 counts2 limits2 9 5 rfl rfl
theorem lower_2 : Pay 3 4 counts2 limits2 := by
  exact minCheck 3 3 counts2 limits2 positive_2 rfl rfl
theorem fail_2 : ¬ Possible 3 3 counts2 limits2 := by
  exact overCheck 3 3 counts2 limits2 rfl
def counts3 (i : Nat) : Nat := [1, 4, 3][i]?.getD 0
def limits3 (i : Nat) : Nat := [4, 4, 4][i]?.getD 0
theorem positive_3 : Positive 3 counts3 := by
  exact positiveCheck counts3 3 rfl
theorem bill_3 : Bill 3 4 counts3 limits3=9 ∧ Cutoff 3 counts3 limits3=6 := by
  exact billCheck 3 4 counts3 limits3 9 6 rfl rfl
theorem lower_3 : Pay 3 4 counts3 limits3 := by
  exact minCheck 3 3 counts3 limits3 positive_3 rfl rfl
def widths3 (i : Nat) : Nat := [0, 2, 2][i]?.getD 0
def codes3 (i : Nat) : Nat := [8, 0, 1][i]?.getD 0
theorem fits_3 : Possible 3 4 counts3 limits3 := by
  exact liveCheck 3 4 counts3 limits3 positive_3 rfl
theorem code_3 : Code 3 4 counts3 limits3 widths3 codes3 := by
  exact codeCheck 3 4 counts3 limits3 widths3 codes3 fits_3 rfl rfl
theorem word_3 : 6<power 4 ∧ 2≤limits3 2 ∧ Head widths3 2 6=codes3 2 ∧ Tail widths3 2 6=2 ∧ (∀ j,j<3 → (Head widths3 j 6=codes3 j ↔ 2=j)) ∧ (∀ y,y<counts3 2 → Head widths3 2 (Word widths3 codes3 2 y)=codes3 2) := by
  exact packetCheck 3 4 counts3 limits3 widths3 codes3 2 2 6 2 code_3 rfl rfl rfl rfl
def counts4 (i : Nat) : Nat := [4, 2, 2][i]?.getD 0
def limits4 (i : Nat) : Nat := [1, 2, 2][i]?.getD 0
theorem positive_4 : Positive 3 counts4 := by
  exact positiveCheck counts4 3 rfl
theorem bill_4 : Bill 3 3 counts4 limits4=8 ∧ Cutoff 3 counts4 limits4=3 := by
  exact billCheck 3 3 counts4 limits4 8 3 rfl rfl
theorem lower_4 : Pay 3 3 counts4 limits4 := by
  exact minCheck 3 2 counts4 limits4 positive_4 rfl rfl
def widths4 (i : Nat) : Nat := [2, 1, 1][i]?.getD 0
def codes4 (i : Nat) : Nat := [0, 2, 3][i]?.getD 0
theorem fits_4 : Possible 3 3 counts4 limits4 := by
  exact liveCheck 3 3 counts4 limits4 positive_4 rfl
theorem code_4 : Code 3 3 counts4 limits4 widths4 codes4 := by
  exact codeCheck 3 3 counts4 limits4 widths4 codes4 fits_4 rfl rfl
theorem word_4 : 3<power 3 ∧ 1≤limits4 0 ∧ Head widths4 0 3=codes4 0 ∧ Tail widths4 0 3=3 ∧ (∀ j,j<3 → (Head widths4 j 3=codes4 j ↔ 0=j)) ∧ (∀ y,y<counts4 0 → Head widths4 0 (Word widths4 codes4 0 y)=codes4 0) := by
  exact packetCheck 3 3 counts4 limits4 widths4 codes4 0 3 3 1 code_4 rfl rfl rfl rfl
def counts5 (i : Nat) : Nat := [4, 2, 2][i]?.getD 0
def limits5 (i : Nat) : Nat := [2, 1, 2][i]?.getD 0
theorem positive_5 : Positive 3 counts5 := by
  exact positiveCheck counts5 3 rfl
theorem bill_5 : Bill 3 3 counts5 limits5=10 ∧ Cutoff 3 counts5 limits5=4 := by
  exact billCheck 3 3 counts5 limits5 10 4 rfl rfl
theorem lower_5 : Pay 3 4 counts5 limits5 := by
  exact minCheck 3 3 counts5 limits5 positive_5 rfl rfl
theorem fail_5 : ¬ Possible 3 3 counts5 limits5 := by
  exact overCheck 3 3 counts5 limits5 rfl
def counts6 (i : Nat) : Nat := [1, 2, 3][i]?.getD 0
def limits6 (i : Nat) : Nat := [1, 1, 1][i]?.getD 0
theorem positive_6 : Positive 3 counts6 := by
  exact positiveCheck counts6 3 rfl
theorem bill_6 : Bill 3 6 counts6 limits6=96 ∧ Cutoff 3 counts6 limits6=3 := by
  exact billCheck 3 6 counts6 limits6 96 3 rfl rfl
theorem lower_6 : ¬ Ever 3 counts6 limits6 := by
  exact neverCheck 3 counts6 limits6 positive_6 rfl
theorem fail_6 : ¬ Possible 3 6 counts6 limits6 := by
  exact overCheck 3 6 counts6 limits6 rfl
def counts7 (i : Nat) : Nat := [1][i]?.getD 0
def limits7 (i : Nat) : Nat := [0][i]?.getD 0
theorem positive_7 : Positive 1 counts7 := by
  exact positiveCheck counts7 1 rfl
theorem bill_7 : Bill 1 0 counts7 limits7=1 ∧ Cutoff 1 counts7 limits7=0 := by
  exact billCheck 1 0 counts7 limits7 1 0 rfl rfl
theorem lower_7 : Pay 1 0 counts7 limits7 := by
  exact zeroCheck 1 counts7 limits7 positive_7 rfl
def widths7 (i : Nat) : Nat := [0][i]?.getD 0
def codes7 (i : Nat) : Nat := [0][i]?.getD 0
theorem fits_7 : Possible 1 0 counts7 limits7 := by
  exact liveCheck 1 0 counts7 limits7 positive_7 rfl
theorem code_7 : Code 1 0 counts7 limits7 widths7 codes7 := by
  exact codeCheck 1 0 counts7 limits7 widths7 codes7 fits_7 rfl rfl
theorem word_7 : 0<power 0 ∧ 0≤limits7 0 ∧ Head widths7 0 0=codes7 0 ∧ Tail widths7 0 0=0 ∧ (∀ j,j<1 → (Head widths7 j 0=codes7 j ↔ 0=j)) ∧ (∀ y,y<counts7 0 → Head widths7 0 (Word widths7 codes7 0 y)=codes7 0) := by
  exact packetCheck 1 0 counts7 limits7 widths7 codes7 0 0 0 0 code_7 rfl rfl rfl rfl
def counts8 (i : Nat) : Nat := [5][i]?.getD 0
def limits8 (i : Nat) : Nat := [0][i]?.getD 0
theorem positive_8 : Positive 1 counts8 := by
  exact positiveCheck counts8 1 rfl
theorem bill_8 : Bill 1 3 counts8 limits8=8 ∧ Cutoff 1 counts8 limits8=3 := by
  exact billCheck 1 3 counts8 limits8 8 3 rfl rfl
theorem lower_8 : Pay 1 3 counts8 limits8 := by
  exact minCheck 1 2 counts8 limits8 positive_8 rfl rfl
def widths8 (i : Nat) : Nat := [3][i]?.getD 0
def codes8 (i : Nat) : Nat := [0][i]?.getD 0
theorem fits_8 : Possible 1 3 counts8 limits8 := by
  exact liveCheck 1 3 counts8 limits8 positive_8 rfl
theorem code_8 : Code 1 3 counts8 limits8 widths8 codes8 := by
  exact codeCheck 1 3 counts8 limits8 widths8 codes8 fits_8 rfl rfl
theorem word_8 : 4<power 3 ∧ 0≤limits8 0 ∧ Head widths8 0 4=codes8 0 ∧ Tail widths8 0 4=4 ∧ (∀ j,j<1 → (Head widths8 j 4=codes8 j ↔ 0=j)) ∧ (∀ y,y<counts8 0 → Head widths8 0 (Word widths8 codes8 0 y)=codes8 0) := by
  exact packetCheck 1 3 counts8 limits8 widths8 codes8 0 4 4 0 code_8 rfl rfl rfl rfl
def counts9 (i : Nat) : Nat := [1, 6, 10, 4][i]?.getD 0
def limits9 (i : Nat) : Nat := [3, 3, 3, 3][i]?.getD 0
theorem positive_9 : Positive 4 counts9 := by
  exact positiveCheck counts9 4 rfl
theorem bill_9 : Bill 4 5 counts9 limits9=32 ∧ Cutoff 4 counts9 limits9=7 := by
  exact billCheck 4 5 counts9 limits9 32 7 rfl rfl
theorem lower_9 : Pay 4 5 counts9 limits9 := by
  exact minCheck 4 4 counts9 limits9 positive_9 rfl rfl
def widths9 (i : Nat) : Nat := [2, 3, 4, 2][i]?.getD 0
def codes9 (i : Nat) : Nat := [6, 2, 0, 7][i]?.getD 0
theorem fits_9 : Possible 4 5 counts9 limits9 := by
  exact liveCheck 4 5 counts9 limits9 positive_9 rfl
theorem code_9 : Code 4 5 counts9 limits9 widths9 codes9 := by
  exact codeCheck 4 5 counts9 limits9 widths9 codes9 fits_9 rfl rfl
theorem word_9 : 5<power 5 ∧ 1≤limits9 2 ∧ Head widths9 2 5=codes9 2 ∧ Tail widths9 2 5=5 ∧ (∀ j,j<4 → (Head widths9 j 5=codes9 j ↔ 2=j)) ∧ (∀ y,y<counts9 2 → Head widths9 2 (Word widths9 codes9 2 y)=codes9 2) := by
  exact packetCheck 4 5 counts9 limits9 widths9 codes9 2 5 5 1 code_9 rfl rfl rfl rfl
def counts10 (i : Nat) : Nat := [1, 6, 10, 4][i]?.getD 0
def limits10 (i : Nat) : Nat := [2, 2, 2, 2][i]?.getD 0
theorem positive_10 : Positive 4 counts10 := by
  exact positiveCheck counts10 4 rfl
theorem bill_10 : Bill 4 5 counts10 limits10=40 ∧ Cutoff 4 counts10 limits10=6 := by
  exact billCheck 4 5 counts10 limits10 40 6 rfl rfl
theorem lower_10 : Pay 4 6 counts10 limits10 := by
  exact minCheck 4 5 counts10 limits10 positive_10 rfl rfl
theorem fail_10 : ¬ Possible 4 5 counts10 limits10 := by
  exact overCheck 4 5 counts10 limits10 rfl
def counts11 (i : Nat) : Nat := [1, 1, 1, 1][i]?.getD 0
def limits11 (i : Nat) : Nat := [2, 2, 2, 2][i]?.getD 0
theorem positive_11 : Positive 4 counts11 := by
  exact positiveCheck counts11 4 rfl
theorem bill_11 : Bill 4 4 counts11 limits11=16 ∧ Cutoff 4 counts11 limits11=2 := by
  exact billCheck 4 4 counts11 limits11 16 2 rfl rfl
theorem lower_11 : Pay 4 2 counts11 limits11 := by
  exact minCheck 4 1 counts11 limits11 positive_11 rfl rfl
def widths11 (i : Nat) : Nat := [2, 2, 2, 2][i]?.getD 0
def codes11 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
theorem fits_11 : Possible 4 4 counts11 limits11 := by
  exact liveCheck 4 4 counts11 limits11 positive_11 rfl
theorem code_11 : Code 4 4 counts11 limits11 widths11 codes11 := by
  exact codeCheck 4 4 counts11 limits11 widths11 codes11 fits_11 rfl rfl
theorem word_11 : 12<power 4 ∧ 2≤limits11 3 ∧ Head widths11 3 12=codes11 3 ∧ Tail widths11 3 12=0 ∧ (∀ j,j<4 → (Head widths11 j 12=codes11 j ↔ 3=j)) ∧ (∀ y,y<counts11 3 → Head widths11 3 (Word widths11 codes11 3 y)=codes11 3) := by
  exact packetCheck 4 4 counts11 limits11 widths11 codes11 3 0 12 2 code_11 rfl rfl rfl rfl
def counts12 (i : Nat) : Nat := [1, 1][i]?.getD 0
def limits12 (i : Nat) : Nat := [1, 1][i]?.getD 0
theorem positive_12 : Positive 2 counts12 := by
  exact positiveCheck counts12 2 rfl
theorem bill_12 : Bill 2 1 counts12 limits12=2 ∧ Cutoff 2 counts12 limits12=1 := by
  exact billCheck 2 1 counts12 limits12 2 1 rfl rfl
theorem lower_12 : Pay 2 1 counts12 limits12 := by
  exact minCheck 2 0 counts12 limits12 positive_12 rfl rfl
def widths12 (i : Nat) : Nat := [0, 0][i]?.getD 0
def codes12 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem fits_12 : Possible 2 1 counts12 limits12 := by
  exact liveCheck 2 1 counts12 limits12 positive_12 rfl
theorem code_12 : Code 2 1 counts12 limits12 widths12 codes12 := by
  exact codeCheck 2 1 counts12 limits12 widths12 codes12 fits_12 rfl rfl
theorem word_12 : 1<power 1 ∧ 1≤limits12 1 ∧ Head widths12 1 1=codes12 1 ∧ Tail widths12 1 1=0 ∧ (∀ j,j<2 → (Head widths12 j 1=codes12 j ↔ 1=j)) ∧ (∀ y,y<counts12 1 → Head widths12 1 (Word widths12 codes12 1 y)=codes12 1) := by
  exact packetCheck 2 1 counts12 limits12 widths12 codes12 1 0 1 1 code_12 rfl rfl rfl rfl
def counts13 (i : Nat) : Nat := [1, 2, 1][i]?.getD 0
def limits13 (i : Nat) : Nat := [2, 2, 2][i]?.getD 0
theorem positive_13 : Positive 3 counts13 := by
  exact positiveCheck counts13 3 rfl
theorem bill_13 : Bill 3 3 counts13 limits13=6 ∧ Cutoff 3 counts13 limits13=3 := by
  exact billCheck 3 3 counts13 limits13 6 3 rfl rfl
theorem lower_13 : Pay 3 2 counts13 limits13 := by
  exact minCheck 3 1 counts13 limits13 positive_13 rfl rfl
def widths13 (i : Nat) : Nat := [1, 1, 1][i]?.getD 0
def codes13 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
theorem fits_13 : Possible 3 3 counts13 limits13 := by
  exact liveCheck 3 3 counts13 limits13 positive_13 rfl
theorem code_13 : Code 3 3 counts13 limits13 widths13 codes13 := by
  exact codeCheck 3 3 counts13 limits13 widths13 codes13 fits_13 rfl rfl
theorem word_13 : 3<power 3 ∧ 2≤limits13 1 ∧ Head widths13 1 3=codes13 1 ∧ Tail widths13 1 3=1 ∧ (∀ j,j<3 → (Head widths13 j 3=codes13 j ↔ 1=j)) ∧ (∀ y,y<counts13 1 → Head widths13 1 (Word widths13 codes13 1 y)=codes13 1) := by
  exact packetCheck 3 3 counts13 limits13 widths13 codes13 1 1 3 2 code_13 rfl rfl rfl rfl
def counts14 (i : Nat) : Nat := [11, 3, 4][i]?.getD 0
def limits14 (i : Nat) : Nat := [2, 3, 1][i]?.getD 0
theorem positive_14 : Positive 3 counts14 := by
  exact positiveCheck counts14 3 rfl
theorem bill_14 : Bill 3 8 counts14 limits14=224 ∧ Cutoff 3 counts14 limits14=6 := by
  exact billCheck 3 8 counts14 limits14 224 6 rfl rfl
theorem lower_14 : Pay 3 6 counts14 limits14 := by
  exact minCheck 3 5 counts14 limits14 positive_14 rfl rfl
def widths14 (i : Nat) : Nat := [6, 5, 7][i]?.getD 0
def codes14 (i : Nat) : Nat := [2, 6, 0][i]?.getD 0
theorem fits_14 : Possible 3 8 counts14 limits14 := by
  exact liveCheck 3 8 counts14 limits14 positive_14 rfl
theorem code_14 : Code 3 8 counts14 limits14 widths14 codes14 := by
  exact codeCheck 3 8 counts14 limits14 widths14 codes14 fits_14 rfl rfl
theorem word_14 : 193<power 8 ∧ 3≤limits14 1 ∧ Head widths14 1 193=codes14 1 ∧ Tail widths14 1 193=1 ∧ (∀ j,j<3 → (Head widths14 j 193=codes14 j ↔ 1=j)) ∧ (∀ y,y<counts14 1 → Head widths14 1 (Word widths14 codes14 1 y)=codes14 1) := by
  exact packetCheck 3 8 counts14 limits14 widths14 codes14 1 1 193 3 code_14 rfl rfl rfl rfl
