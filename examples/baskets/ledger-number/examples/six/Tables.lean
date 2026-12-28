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
theorem total_0 : ∀ f,SameTotal 5 oldRow0 newRow0 3 f ↔ Amount 5 f=6 := by
  exact modeCheck 5 oldRow0 newRow0 4 2 6 rfl rfl
theorem group_0 : Count room0 3=10 ∧ 10>0 ∧ Taggable room0 3 4 ∧ (4=0 ∨ ¬ Taggable room0 3 (4-1)) := by
  exact countCheck room0 3 10 4 rfl rfl rfl rfl
def trades0 : Row := [2, 0, 0, 0, 0]
def stays0 (i : Nat) : Nat := [1, 2, 2, 0, 1][i]?.getD 0
def single0 (i : Nat) : Nat := [2, 0, 3, 2, 4][i]?.getD 0
def twice0 (i : Nat) : Nat := [0, 4, 0, 1, 0, 1][i]?.getD 0
theorem page_0 : 9<Count room0 3 ∧ page (Catalog room0 3) 9=trades0 ∧ Admits room0 3 trades0 ∧ Matches 5 twice0 (Named 5 oldRow0 newRow0 trades0) ∧ SameTotal 5 oldRow0 newRow0 3 (Named 5 oldRow0 newRow0 trades0) := by
  exact chosenCheck 5 oldRow0 newRow0 room0 3 9 trades0 twice0 fit_0 rfl rfl rfl rfl
theorem ledger_0 : Ledger 5 oldRow0 newRow0 stays0 single0 twice0 ∧ Amount 5 twice0=6 ∧ Occurs 5 oldRow0 newRow0 6 := by
  exact claimCheck 5 oldRow0 newRow0 stays0 single0 twice0 6 rfl rfl rfl rfl rfl rfl
