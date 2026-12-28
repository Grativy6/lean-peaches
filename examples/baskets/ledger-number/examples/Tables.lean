import LedgerNumber
open RunNames LineItems TwoMore LedgerNumber
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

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

theorem fitCheck (n : Nat) (a b : View)
    (w : Old n a (n+1)=accMass b (n+2))
    (left : allTests (n+1) (fun i => decide (accMass b (i+1) ≤ Old n a (i+1)))=true)
    (right : allTests (n+1) (fun i => decide (Old n a i ≤ accMass b (i+2)))=true) :
    TwoMore.Fits n a b := by
  refine ⟨w,?_⟩
  intro i hi
  unfold both leN successor
  exact ⟨of_decide_eq_true ((allTests_iff _ _).mp left i (Nat.lt_succ_of_le hi)),
    of_decide_eq_true ((allTests_iff _ _).mp right i (Nat.lt_succ_of_le hi))⟩

theorem claimCheck (n : Nat) (a b s t f : View) (k : Nat)
    (start : f 0=0)
    (rows : allTests (n+1) (fun i => sameN (Pad n a i) (s i+t i+f (i+1)))=true)
    (first : b 0=s 0)
    (cols : allTests n (fun i => sameN (b (i+1)) (s (i+1)+t i+f i))=true)
    (last : b (n+1)=f n) (amount : Amount n f=k) :
    Ledger n a b s t f ∧ Amount n f=k ∧ Occurs n a b k := by
  have h : Ledger n a b s t f := by
    unfold Ledger both eqN addN successor allN implies zero
    exact ⟨start,fun i hi => of_decide_eq_true ((allTests_iff _ _).mp rows i (Nat.lt_succ_of_le hi)),
      first,fun i hi => of_decide_eq_true ((allTests_iff _ _).mp cols i hi),last⟩
  exact ⟨h,amount,_,⟨_,_,h⟩,amount⟩

theorem sourceCheck (n : Nat) (a b : View) (r : Row) (l u : Nat)
    (h : stock n a b=r) (lo : Low n a b=l) (hi : High n a b=u) :
    stock n a b=r ∧ Low n a b=l ∧ High n a b=u := ⟨h,lo,hi⟩

theorem modeCheck (n : Nat) (a b : View) (l j k : Nat)
    (base : Low n a b=l) (got : l+j=k) :
    ∀ f,SameTotal n a b (j+1) f ↔ Amount n f=k := by
  intro f
  unfold SameTotal either someN both eqN addN zero successor
  constructor
  · rintro (e|⟨i,y,h⟩) <;> omega
  · exact fun h => .inr ⟨j,rfl,by omega⟩

theorem countCheck (r : Row) (q n b : Nat)
    (eq : Count r q=n) (pos : decide (0<n)=true)
    (fits : decide (n≤power b)=true)
    (tight : decide (b=0 ∨ power (b-1)<n)=true) :
    Count r q=n ∧ n>0 ∧ Taggable r q b ∧ (b=0 ∨ ¬ Taggable r q (b-1)) := by
  refine ⟨eq,of_decide_eq_true pos,(tags_law _ _ _).mpr ?_,?_⟩
  · unfold leN;rw [eq];exact of_decide_eq_true fits
  · rcases of_decide_eq_true tight with h|h
    · exact .inl h
    · right
      intro g
      have x : Count r q≤power (b-1) := (tags_law _ _ _).mp g
      omega

theorem chosenCheck (n : Nat) (a b : View) (r : Row) (q i : Nat) (e : Row) (d : View)
    (fit : TwoMore.Fits n a b) (source : stock n a b=r)
    (ix : decide (i<Count r q)=true) (p : page (Catalog r q) i=e)
    (v : allTests (n+1) (fun j => sameN (d j) (Named n a b e j))=true) :
    i<Count r q ∧ page (Catalog r q) i=e ∧ Admits r q e ∧
    Matches n d (Named n a b e) ∧ SameTotal n a b q (Named n a b e) := by
  have l := of_decide_eq_true ix
  have t := page_law r q i l
  rw [p] at t
  refine ⟨l,p,t,?_,?_⟩
  · intro j hi
    exact show d j=Named n a b e j from
      of_decide_eq_true ((allTests_iff _ _).mp v j (Nat.lt_succ_of_le hi))
  · apply (witness_law n a b q e fit _).2
    rw [source]
    exact (listing_law _ _ _).mpr t

theorem excludeCheck (n : Nat) (a b : View) (k : Nat)
    (bad : decide (Low n a b≤k ∧ k≤High n a b)=false) :
    ¬ Occurs n a b k := by
  intro h
  exact of_decide_eq_false bad ((TwoMore.range_law _ _ _ _).mp h).2

theorem outsideCheck (r : Row) (q i : Nat) (bad : decide (i<Count r q)=false) :
    ¬(i<Count r q) := of_decide_eq_false bad

theorem seventeenCheck :
    Whole (fill 17)=2584 ∧ Slice (fill 17) 5=792 ∧
    Taggable (fill 17) 0 12 ∧ ¬ Taggable (fill 17) 0 11 ∧
    Taggable (fill 17) 6 10 ∧ ¬ Taggable (fill 17) 6 9 := by
  have a : Count (fill 17) 0=2584 := (singleton_law 17 0).2
  have b : Count (fill 17) 6=792 := (singleton_law 17 6).2
  refine ⟨a,b,?_,?_,?_,?_⟩
  · apply (tags_law _ _ _).mpr
    unfold leN;rw [a];decide
  · intro u
    have w : Count (fill 17) 0 ≤ power 11 := (tags_law _ _ _).mp u
    rw [a] at w
    exact (by decide : ¬ 2584≤power 11) w
  · apply (tags_law _ _ _).mpr
    unfold leN;rw [b];decide
  · intro u
    have w : Count (fill 17) 6 ≤ power 9 := (tags_law _ _ _).mp u
    rw [b] at w
    exact (by decide : ¬ 792≤power 9) w
def oldRow0 (i : Nat) : Nat := [7, 2, 6, 2, 6][i]?.getD 0
def newRow0 (i : Nat) : Nat := [1, 4, 6, 3, 4, 4, 1][i]?.getD 0
def room0 : Row := [4, 2, 3, 2, 4]
theorem fit_0 : TwoMore.Fits 5 oldRow0 newRow0 := by
  exact fitCheck 5 oldRow0 newRow0 rfl rfl rfl
theorem input_0 : stock 5 oldRow0 newRow0=room0 ∧ Low 5 oldRow0 newRow0=4 ∧ High 5 oldRow0 newRow0=8 := by
  exact sourceCheck 5 oldRow0 newRow0 room0 4 8 rfl rfl rfl
theorem full_0 : Count room0 0=35 ∧ 35>0 ∧ Taggable room0 0 6 ∧ (6=0 ∨ ¬ Taggable room0 0 (6-1)) := by
  exact countCheck room0 0 35 6 rfl rfl rfl rfl
def trades0 : Row := [2, 0, 0, 0, 0]
def stays0 (i : Nat) : Nat := [1, 2, 2, 0, 1][i]?.getD 0
def single0 (i : Nat) : Nat := [2, 0, 3, 2, 4][i]?.getD 0
def twice0 (i : Nat) : Nat := [0, 4, 0, 1, 0, 1][i]?.getD 0
theorem page_0 : 29<Count room0 0 ∧ page (Catalog room0 0) 29=trades0 ∧ Admits room0 0 trades0 ∧ Matches 5 twice0 (Named 5 oldRow0 newRow0 trades0) ∧ SameTotal 5 oldRow0 newRow0 0 (Named 5 oldRow0 newRow0 trades0) := by
  exact chosenCheck 5 oldRow0 newRow0 room0 0 29 trades0 twice0 fit_0 rfl rfl rfl rfl
theorem ledger_0 : Ledger 5 oldRow0 newRow0 stays0 single0 twice0 ∧ Amount 5 twice0=6 ∧ Occurs 5 oldRow0 newRow0 6 := by
  exact claimCheck 5 oldRow0 newRow0 stays0 single0 twice0 6 rfl rfl rfl rfl rfl rfl
def oldRow1 (i : Nat) : Nat := [7, 2, 6, 2, 6][i]?.getD 0
def newRow1 (i : Nat) : Nat := [1, 4, 6, 3, 4, 4, 1][i]?.getD 0
def room1 : Row := [4, 2, 3, 2, 4]
theorem fit_1 : TwoMore.Fits 5 oldRow1 newRow1 := by
  exact fitCheck 5 oldRow1 newRow1 rfl rfl rfl
theorem input_1 : stock 5 oldRow1 newRow1=room1 ∧ Low 5 oldRow1 newRow1=4 ∧ High 5 oldRow1 newRow1=8 := by
  exact sourceCheck 5 oldRow1 newRow1 room1 4 8 rfl rfl rfl
theorem full_1 : Count room1 0=35 ∧ 35>0 ∧ Taggable room1 0 6 ∧ (6=0 ∨ ¬ Taggable room1 0 (6-1)) := by
  exact countCheck room1 0 35 6 rfl rfl rfl rfl
theorem total_1 : ∀ f,SameTotal 5 oldRow1 newRow1 3 f ↔ Amount 5 f=6 := by
  exact modeCheck 5 oldRow1 newRow1 4 2 6 rfl rfl
theorem group_1 : Count room1 3=10 ∧ 10>0 ∧ Taggable room1 3 4 ∧ (4=0 ∨ ¬ Taggable room1 3 (4-1)) := by
  exact countCheck room1 3 10 4 rfl rfl rfl rfl
def trades1 : Row := [2, 0, 0, 0, 0]
def stays1 (i : Nat) : Nat := [1, 2, 2, 0, 1][i]?.getD 0
def single1 (i : Nat) : Nat := [2, 0, 3, 2, 4][i]?.getD 0
def twice1 (i : Nat) : Nat := [0, 4, 0, 1, 0, 1][i]?.getD 0
theorem page_1 : 9<Count room1 3 ∧ page (Catalog room1 3) 9=trades1 ∧ Admits room1 3 trades1 ∧ Matches 5 twice1 (Named 5 oldRow1 newRow1 trades1) ∧ SameTotal 5 oldRow1 newRow1 3 (Named 5 oldRow1 newRow1 trades1) := by
  exact chosenCheck 5 oldRow1 newRow1 room1 3 9 trades1 twice1 fit_1 rfl rfl rfl rfl
theorem ledger_1 : Ledger 5 oldRow1 newRow1 stays1 single1 twice1 ∧ Amount 5 twice1=6 ∧ Occurs 5 oldRow1 newRow1 6 := by
  exact claimCheck 5 oldRow1 newRow1 stays1 single1 twice1 6 rfl rfl rfl rfl rfl rfl
def oldRow2 (i : Nat) : Nat := [2, 1, 2][i]?.getD 0
def newRow2 (i : Nat) : Nat := [0, 2, 1, 2, 0][i]?.getD 0
def room2 : Row := [2, 1, 2]
theorem fit_2 : TwoMore.Fits 3 oldRow2 newRow2 := by
  exact fitCheck 3 oldRow2 newRow2 rfl rfl rfl
theorem input_2 : stock 3 oldRow2 newRow2=room2 ∧ Low 3 oldRow2 newRow2=0 ∧ High 3 oldRow2 newRow2=1 := by
  exact sourceCheck 3 oldRow2 newRow2 room2 0 1 rfl rfl rfl
theorem full_2 : Count room2 0=3 ∧ 3>0 ∧ Taggable room2 0 2 ∧ (2=0 ∨ ¬ Taggable room2 0 (2-1)) := by
  exact countCheck room2 0 3 2 rfl rfl rfl rfl
theorem total_2 : ∀ f,SameTotal 3 oldRow2 newRow2 2 f ↔ Amount 3 f=1 := by
  exact modeCheck 3 oldRow2 newRow2 0 1 1 rfl rfl
theorem group_2 : Count room2 2=2 ∧ 2>0 ∧ Taggable room2 2 1 ∧ (1=0 ∨ ¬ Taggable room2 2 (1-1)) := by
  exact countCheck room2 2 2 1 rfl rfl rfl rfl
def trades2 : Row := [1, 0, 0]
def stays2 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
def single2 (i : Nat) : Nat := [1, 0, 2][i]?.getD 0
def twice2 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
theorem page_2 : 1<Count room2 2 ∧ page (Catalog room2 2) 1=trades2 ∧ Admits room2 2 trades2 ∧ Matches 3 twice2 (Named 3 oldRow2 newRow2 trades2) ∧ SameTotal 3 oldRow2 newRow2 2 (Named 3 oldRow2 newRow2 trades2) := by
  exact chosenCheck 3 oldRow2 newRow2 room2 2 1 trades2 twice2 fit_2 rfl rfl rfl rfl
theorem ledger_2 : Ledger 3 oldRow2 newRow2 stays2 single2 twice2 ∧ Amount 3 twice2=1 ∧ Occurs 3 oldRow2 newRow2 1 := by
  exact claimCheck 3 oldRow2 newRow2 stays2 single2 twice2 1 rfl rfl rfl rfl rfl rfl
def oldRow3 (i : Nat) : Nat := [2, 1, 2][i]?.getD 0
def newRow3 (i : Nat) : Nat := [0, 2, 1, 2, 0][i]?.getD 0
def room3 : Row := [2, 1, 2]
theorem fit_3 : TwoMore.Fits 3 oldRow3 newRow3 := by
  exact fitCheck 3 oldRow3 newRow3 rfl rfl rfl
theorem input_3 : stock 3 oldRow3 newRow3=room3 ∧ Low 3 oldRow3 newRow3=0 ∧ High 3 oldRow3 newRow3=1 := by
  exact sourceCheck 3 oldRow3 newRow3 room3 0 1 rfl rfl rfl
theorem full_3 : Count room3 0=3 ∧ 3>0 ∧ Taggable room3 0 2 ∧ (2=0 ∨ ¬ Taggable room3 0 (2-1)) := by
  exact countCheck room3 0 3 2 rfl rfl rfl rfl
theorem total_3 : ∀ f,SameTotal 3 oldRow3 newRow3 1 f ↔ Amount 3 f=0 := by
  exact modeCheck 3 oldRow3 newRow3 0 0 0 rfl rfl
theorem group_3 : Count room3 1=1 ∧ 1>0 ∧ Taggable room3 1 0 ∧ (0=0 ∨ ¬ Taggable room3 1 (0-1)) := by
  exact countCheck room3 1 1 0 rfl rfl rfl rfl
def trades3 : Row := [0, 0, 0]
def stays3 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def single3 (i : Nat) : Nat := [2, 1, 2][i]?.getD 0
def twice3 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
theorem page_3 : 0<Count room3 1 ∧ page (Catalog room3 1) 0=trades3 ∧ Admits room3 1 trades3 ∧ Matches 3 twice3 (Named 3 oldRow3 newRow3 trades3) ∧ SameTotal 3 oldRow3 newRow3 1 (Named 3 oldRow3 newRow3 trades3) := by
  exact chosenCheck 3 oldRow3 newRow3 room3 1 0 trades3 twice3 fit_3 rfl rfl rfl rfl
theorem ledger_3 : Ledger 3 oldRow3 newRow3 stays3 single3 twice3 ∧ Amount 3 twice3=0 ∧ Occurs 3 oldRow3 newRow3 0 := by
  exact claimCheck 3 oldRow3 newRow3 stays3 single3 twice3 0 rfl rfl rfl rfl rfl rfl
def oldRow4 (i : Nat) : Nat := [2, 1, 2][i]?.getD 0
def newRow4 (i : Nat) : Nat := [0, 2, 1, 2, 0][i]?.getD 0
def room4 : Row := [2, 1, 2]
theorem fit_4 : TwoMore.Fits 3 oldRow4 newRow4 := by
  exact fitCheck 3 oldRow4 newRow4 rfl rfl rfl
theorem input_4 : stock 3 oldRow4 newRow4=room4 ∧ Low 3 oldRow4 newRow4=0 ∧ High 3 oldRow4 newRow4=1 := by
  exact sourceCheck 3 oldRow4 newRow4 room4 0 1 rfl rfl rfl
theorem full_4 : Count room4 0=3 ∧ 3>0 ∧ Taggable room4 0 2 ∧ (2=0 ∨ ¬ Taggable room4 0 (2-1)) := by
  exact countCheck room4 0 3 2 rfl rfl rfl rfl
theorem empty_4 : ¬ Occurs 3 oldRow4 newRow4 2 := by
  exact excludeCheck 3 oldRow4 newRow4 2 rfl
def oldRow5 (i : Nat) : Nat := [2, 1, 2][i]?.getD 0
def newRow5 (i : Nat) : Nat := [0, 2, 1, 2, 0][i]?.getD 0
def room5 : Row := [2, 1, 2]
theorem fit_5 : TwoMore.Fits 3 oldRow5 newRow5 := by
  exact fitCheck 3 oldRow5 newRow5 rfl rfl rfl
theorem input_5 : stock 3 oldRow5 newRow5=room5 ∧ Low 3 oldRow5 newRow5=0 ∧ High 3 oldRow5 newRow5=1 := by
  exact sourceCheck 3 oldRow5 newRow5 room5 0 1 rfl rfl rfl
theorem full_5 : Count room5 0=3 ∧ 3>0 ∧ Taggable room5 0 2 ∧ (2=0 ∨ ¬ Taggable room5 0 (2-1)) := by
  exact countCheck room5 0 3 2 rfl rfl rfl rfl
theorem total_5 : ∀ f,SameTotal 3 oldRow5 newRow5 2 f ↔ Amount 3 f=1 := by
  exact modeCheck 3 oldRow5 newRow5 0 1 1 rfl rfl
theorem group_5 : Count room5 2=2 ∧ 2>0 ∧ Taggable room5 2 1 ∧ (1=0 ∨ ¬ Taggable room5 2 (1-1)) := by
  exact countCheck room5 2 2 1 rfl rfl rfl rfl
theorem outside_5 : ¬ (2<Count room5 2) := by
  exact outsideCheck room5 2 2 rfl
def oldRow6 (i : Nat) : Nat := [1, 1, 1, 1, 1][i]?.getD 0
def newRow6 (i : Nat) : Nat := [0, 1, 1, 1, 1, 1, 0][i]?.getD 0
def room6 : Row := [1, 1, 1, 1, 1]
theorem fit_6 : TwoMore.Fits 5 oldRow6 newRow6 := by
  exact fitCheck 5 oldRow6 newRow6 rfl rfl rfl
theorem input_6 : stock 5 oldRow6 newRow6=room6 ∧ Low 5 oldRow6 newRow6=0 ∧ High 5 oldRow6 newRow6=2 := by
  exact sourceCheck 5 oldRow6 newRow6 room6 0 2 rfl rfl rfl
theorem full_6 : Count room6 0=8 ∧ 8>0 ∧ Taggable room6 0 3 ∧ (3=0 ∨ ¬ Taggable room6 0 (3-1)) := by
  exact countCheck room6 0 8 3 rfl rfl rfl rfl
def trades6 : Row := [1, 0, 0, 0, 0]
def stays6 (i : Nat) : Nat := [0, 1, 0, 0, 0][i]?.getD 0
def single6 (i : Nat) : Nat := [0, 0, 1, 1, 1][i]?.getD 0
def twice6 (i : Nat) : Nat := [0, 1, 0, 0, 0, 0][i]?.getD 0
theorem page_6 : 5<Count room6 0 ∧ page (Catalog room6 0) 5=trades6 ∧ Admits room6 0 trades6 ∧ Matches 5 twice6 (Named 5 oldRow6 newRow6 trades6) ∧ SameTotal 5 oldRow6 newRow6 0 (Named 5 oldRow6 newRow6 trades6) := by
  exact chosenCheck 5 oldRow6 newRow6 room6 0 5 trades6 twice6 fit_6 rfl rfl rfl rfl
theorem ledger_6 : Ledger 5 oldRow6 newRow6 stays6 single6 twice6 ∧ Amount 5 twice6=1 ∧ Occurs 5 oldRow6 newRow6 1 := by
  exact claimCheck 5 oldRow6 newRow6 stays6 single6 twice6 1 rfl rfl rfl rfl rfl rfl
def oldRow7 (i : Nat) : Nat := [1][i]?.getD 0
def newRow7 (i : Nat) : Nat := [0, 0, 1][i]?.getD 0
def room7 : Row := [0]
theorem fit_7 : TwoMore.Fits 1 oldRow7 newRow7 := by
  exact fitCheck 1 oldRow7 newRow7 rfl rfl rfl
theorem input_7 : stock 1 oldRow7 newRow7=room7 ∧ Low 1 oldRow7 newRow7=1 ∧ High 1 oldRow7 newRow7=1 := by
  exact sourceCheck 1 oldRow7 newRow7 room7 1 1 rfl rfl rfl
theorem full_7 : Count room7 0=1 ∧ 1>0 ∧ Taggable room7 0 0 ∧ (0=0 ∨ ¬ Taggable room7 0 (0-1)) := by
  exact countCheck room7 0 1 0 rfl rfl rfl rfl
theorem empty_7 : ¬ Occurs 1 oldRow7 newRow7 0 := by
  exact excludeCheck 1 oldRow7 newRow7 0 rfl
def oldRow8 (i : Nat) : Nat := [0][i]?.getD 0
def newRow8 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def room8 : Row := [0]
theorem fit_8 : TwoMore.Fits 1 oldRow8 newRow8 := by
  exact fitCheck 1 oldRow8 newRow8 rfl rfl rfl
theorem input_8 : stock 1 oldRow8 newRow8=room8 ∧ Low 1 oldRow8 newRow8=0 ∧ High 1 oldRow8 newRow8=0 := by
  exact sourceCheck 1 oldRow8 newRow8 room8 0 0 rfl rfl rfl
theorem full_8 : Count room8 0=1 ∧ 1>0 ∧ Taggable room8 0 0 ∧ (0=0 ∨ ¬ Taggable room8 0 (0-1)) := by
  exact countCheck room8 0 1 0 rfl rfl rfl rfl
def trades8 : Row := [0]
def stays8 (i : Nat) : Nat := [0][i]?.getD 0
def single8 (i : Nat) : Nat := [0][i]?.getD 0
def twice8 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem page_8 : 0<Count room8 0 ∧ page (Catalog room8 0) 0=trades8 ∧ Admits room8 0 trades8 ∧ Matches 1 twice8 (Named 1 oldRow8 newRow8 trades8) ∧ SameTotal 1 oldRow8 newRow8 0 (Named 1 oldRow8 newRow8 trades8) := by
  exact chosenCheck 1 oldRow8 newRow8 room8 0 0 trades8 twice8 fit_8 rfl rfl rfl rfl
theorem ledger_8 : Ledger 1 oldRow8 newRow8 stays8 single8 twice8 ∧ Amount 1 twice8=0 ∧ Occurs 1 oldRow8 newRow8 0 := by
  exact claimCheck 1 oldRow8 newRow8 stays8 single8 twice8 0 rfl rfl rfl rfl rfl rfl
def oldRow9 (i : Nat) : Nat := [2, 2][i]?.getD 0
def newRow9 (i : Nat) : Nat := [0, 2, 2, 0][i]?.getD 0
def room9 : Row := [2, 2]
theorem fit_9 : TwoMore.Fits 2 oldRow9 newRow9 := by
  exact fitCheck 2 oldRow9 newRow9 rfl rfl rfl
theorem input_9 : stock 2 oldRow9 newRow9=room9 ∧ Low 2 oldRow9 newRow9=0 ∧ High 2 oldRow9 newRow9=2 := by
  exact sourceCheck 2 oldRow9 newRow9 room9 0 2 rfl rfl rfl
theorem full_9 : Count room9 0=3 ∧ 3>0 ∧ Taggable room9 0 2 ∧ (2=0 ∨ ¬ Taggable room9 0 (2-1)) := by
  exact countCheck room9 0 3 2 rfl rfl rfl rfl
theorem total_9 : ∀ f,SameTotal 2 oldRow9 newRow9 3 f ↔ Amount 2 f=2 := by
  exact modeCheck 2 oldRow9 newRow9 0 2 2 rfl rfl
theorem group_9 : Count room9 3=1 ∧ 1>0 ∧ Taggable room9 3 0 ∧ (0=0 ∨ ¬ Taggable room9 3 (0-1)) := by
  exact countCheck room9 3 1 0 rfl rfl rfl rfl
def trades9 : Row := [2, 0]
def stays9 (i : Nat) : Nat := [0, 2][i]?.getD 0
def single9 (i : Nat) : Nat := [0, 0][i]?.getD 0
def twice9 (i : Nat) : Nat := [0, 2, 0][i]?.getD 0
theorem page_9 : 0<Count room9 3 ∧ page (Catalog room9 3) 0=trades9 ∧ Admits room9 3 trades9 ∧ Matches 2 twice9 (Named 2 oldRow9 newRow9 trades9) ∧ SameTotal 2 oldRow9 newRow9 3 (Named 2 oldRow9 newRow9 trades9) := by
  exact chosenCheck 2 oldRow9 newRow9 room9 3 0 trades9 twice9 fit_9 rfl rfl rfl rfl
theorem ledger_9 : Ledger 2 oldRow9 newRow9 stays9 single9 twice9 ∧ Amount 2 twice9=2 ∧ Occurs 2 oldRow9 newRow9 2 := by
  exact claimCheck 2 oldRow9 newRow9 stays9 single9 twice9 2 rfl rfl rfl rfl rfl rfl
def oldRow10 (i : Nat) : Nat := [1, 0, 1][i]?.getD 0
def newRow10 (i : Nat) : Nat := [0, 1, 0, 1, 0][i]?.getD 0
def room10 : Row := [1, 0, 1]
theorem fit_10 : TwoMore.Fits 3 oldRow10 newRow10 := by
  exact fitCheck 3 oldRow10 newRow10 rfl rfl rfl
theorem input_10 : stock 3 oldRow10 newRow10=room10 ∧ Low 3 oldRow10 newRow10=0 ∧ High 3 oldRow10 newRow10=0 := by
  exact sourceCheck 3 oldRow10 newRow10 room10 0 0 rfl rfl rfl
theorem full_10 : Count room10 0=1 ∧ 1>0 ∧ Taggable room10 0 0 ∧ (0=0 ∨ ¬ Taggable room10 0 (0-1)) := by
  exact countCheck room10 0 1 0 rfl rfl rfl rfl
theorem outside_10 : ¬ (1<Count room10 0) := by
  exact outsideCheck room10 0 1 rfl
