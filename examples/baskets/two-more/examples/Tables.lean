import TwoMore
open RunNames LineItems TwoMore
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

theorem fitCheck (n : Nat) (a b : View)
    (w : Old n a (n+1)=accMass b (n+2))
    (left : allTests (n+1) (fun i => decide (accMass b (i+1) ≤ Old n a (i+1)))=true)
    (right : allTests (n+1) (fun i => decide (Old n a i ≤ accMass b (i+2)))=true) :
    Fits n a b := by
  refine ⟨w,?_⟩
  intro i hi
  unfold both leN successor
  exact ⟨of_decide_eq_true ((allTests_iff _ _).mp left i (Nat.lt_succ_of_le hi)),
    of_decide_eq_true ((allTests_iff _ _).mp right i (Nat.lt_succ_of_le hi))⟩

theorem rangeCheck (n : Nat) (a b : View) (l u : Nat) (p : Fits n a b)
    (h : Low n a b=l) (v : High n a b=u) :
    (∀ k,Occurs n a b k ↔ l≤k ∧ k≤u) ∧ (UniqueLedger n a b ↔ l=u) := by
  subst l u
  exact ⟨fun k => Iff.trans (range_law _ _ _ k) (and_iff_right p),count_law _ _ _ p⟩

theorem binCheck (n : Nat) (a b d r w : View) (p : Fits n a b)
    (lo : allTests n (fun i => sameN (Base n a b (i+1)) (d i))=true)
    (rd : allTests (n+1) (fun i => sameN (Room n a b i) (r i))=true)
    (hi : allTests n (fun i => sameN (d i+min (r i) (r (i+1))) (w i))=true) :
    (∀ i,i≤n → Room n a b i=r i) ∧
    (∀ i,i<n → Base n a b (i+1)=d i ∧
      ∀ k,(∃ f,Flows n a b f ∧ f (i+1)=k) ↔ d i≤k ∧ k≤w i) := by
  have eq (i) (h : i≤n) : Room n a b i=r i :=
    of_decide_eq_true ((allTests_iff _ _).mp rd i (Nat.lt_succ_of_le h))
  refine ⟨eq,?_⟩
  intro i l
  have x : Base n a b (i+1)=d i := of_decide_eq_true ((allTests_iff _ _).mp lo i l)
  have y : d i+min (r i) (r (i+1))=w i := of_decide_eq_true ((allTests_iff _ _).mp hi i l)
  refine ⟨x,?_⟩
  intro k
  apply Iff.trans (window_law n a b i k l)
  apply Iff.trans (and_iff_right p)
  unfold both leN successor addN least
  rw [x,eq i (Nat.le_of_lt l),eq (i+1) l,y]

theorem billCheck (n : Nat) (r z c : View) (m : Nat)
    (a : z 0=0)
    (b : allTests (n+1) (fun i => decide (z i+z (i+1)≤r i))=true)
    (d : allTests (n+1) (fun i => sameN (c i) 0 || sameN (c i) (r i))=true)
    (e : allTests n (fun i => sameN (c i) (r i) || sameN (c (i+1)) (r (i+1)))=true)
    (f : Amount n z=m) (g : Amount n c=m) :
    Trade n r z ∧ Price n r c ∧ Amount n z=m ∧ Amount n c=m ∧ Limit n r=m := by
  have t : Trade n r z := ⟨a,fun i h => show z i+z (i+1)≤r i from
    of_decide_eq_true ((allTests_iff _ _).mp b i (Nat.lt_succ_of_le h))⟩
  have p : Price n r c := by
    unfold Price both allN implies leN ltN either eqN zero successor
    constructor
    · intro i hi
      have ok := (allTests_iff _ _).mp d i (Nat.lt_succ_of_le hi)
      simpa only [sameN,Bool.or_eq_true,decide_eq_true_iff] using ok
    · intro i hi
      have ok := (allTests_iff _ _).mp e i hi
      simpa only [sameN,Bool.or_eq_true,decide_eq_true_iff] using ok
  have h : Amount n z=Limit n r := invoice_law _ _ _ _ t p (f.trans g.symm)
  exact ⟨t,p,f,g,h.symm.trans f⟩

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

theorem outsideCheck (n : Nat) (a b : View) (l u k : Nat)
    (h : ∀ x,Occurs n a b x ↔ l≤x ∧ x≤u) (bad : decide (l≤k ∧ k≤u)=false) :
    ¬ Occurs n a b k := fun x => of_decide_eq_false bad ((h k).mp x)

theorem totalCheck (n : Nat) (a b : View) (x z : Nat)
    (ha : Old n a (n+1)=x) (hb : accMass b (n+2)=z) (hne : sameN x z=false) :
    ¬(∃ f,Flows n a b f) ∧ Old n a (n+1)=x ∧ accMass b (n+2)=z := by
  refine ⟨fun h => ?_,ha,hb⟩
  have t : Old n a (n+1)=accMass b (n+2) := ((reports_law _ _ _).mp h).1
  unfold sameN at hne
  exact of_decide_eq_false hne (ha.symm.trans (t.trans hb))

theorem belowCheck (n : Nat) (a b : View) (i z : Nat) (ok : decide (i≤n)=true)
    (nz : decide (0<z)=true) (w : Old n a i=accMass b (i+2)+z) :
    ¬(∃ f,Flows n a b f) ∧ Old n a i=accMass b (i+2)+z ∧ 0<z := by
  have h := of_decide_eq_true nz
  refine ⟨fun p => ?_,w,h⟩
  have l : Old n a i ≤ accMass b (i+2) :=
    (((reports_law _ _ _).mp p).2 i (show i≤n from of_decide_eq_true ok)).2
  omega

theorem aboveCheck (n : Nat) (a b : View) (i z : Nat) (ok : decide (i≤n)=true)
    (nz : decide (0<z)=true) (w : accMass b (i+1)=Old n a (i+1)+z) :
    ¬(∃ f,Flows n a b f) ∧ accMass b (i+1)=Old n a (i+1)+z ∧ 0<z := by
  have h := of_decide_eq_true nz
  refine ⟨fun p => ?_,w,h⟩
  have l : accMass b (i+1) ≤ Old n a (i+1) :=
    (((reports_law _ _ _).mp p).2 i (show i≤n from of_decide_eq_true ok)).1
  omega
def oldRow0 (i : Nat) : Nat := [7, 2, 6, 2, 6][i]?.getD 0
def newRow0 (i : Nat) : Nat := [1, 4, 6, 3, 4, 4, 1][i]?.getD 0
def forced0 (i : Nat) : Nat := [2, 0, 1, 0, 1][i]?.getD 0
def single0 (i : Nat) : Nat := [4, 2, 3, 2, 4][i]?.getD 0
def ceiling0 (i : Nat) : Nat := [4, 2, 3, 2, 1][i]?.getD 0
def bill0 (i : Nat) : Nat := [0, 2, 0, 2, 0][i]?.getD 0
def step0 (i : Nat) : Nat := [0, 2, 0, 2, 0, 0][i]?.getD 0
theorem fit_0 : Fits 5 oldRow0 newRow0 := by
  exact fitCheck 5 oldRow0 newRow0 rfl rfl rfl
theorem range_0 : (∀ k,Occurs 5 oldRow0 newRow0 k ↔ 4≤k ∧ k≤8) ∧ (UniqueLedger 5 oldRow0 newRow0 ↔ 4=8) := by
  exact rangeCheck 5 oldRow0 newRow0 4 8 fit_0 rfl rfl
theorem bins_0 : (∀ i,i≤5 → Room 5 oldRow0 newRow0 i=single0 i) ∧ (∀ i,i<5 → Base 5 oldRow0 newRow0 (i+1)=forced0 i ∧ ∀ k,(∃ f,Flows 5 oldRow0 newRow0 f ∧ f (i+1)=k) ↔ forced0 i≤k ∧ k≤ceiling0 i) := by
  exact binCheck 5 oldRow0 newRow0 forced0 single0 ceiling0 fit_0 rfl rfl rfl
theorem bill_0 : Trade 5 single0 step0 ∧ Price 5 single0 bill0 ∧ Amount 5 step0=4 ∧ Amount 5 bill0=4 ∧ Limit 5 single0=4 := by
  exact billCheck 5 single0 step0 bill0 4 rfl rfl rfl rfl rfl rfl
def stay0 (i : Nat) : Nat := [1, 2, 2, 0, 1][i]?.getD 0
def alone0 (i : Nat) : Nat := [2, 0, 3, 2, 4][i]?.getD 0
def bothNew0 (i : Nat) : Nat := [0, 4, 0, 1, 0, 1][i]?.getD 0
theorem claim_0 : Ledger 5 oldRow0 newRow0 stay0 alone0 bothNew0 ∧ Amount 5 bothNew0=6 ∧ Occurs 5 oldRow0 newRow0 6 := by
  exact claimCheck 5 oldRow0 newRow0 stay0 alone0 bothNew0 6 rfl rfl rfl rfl rfl rfl
def oldRow1 (i : Nat) : Nat := [2, 1, 2][i]?.getD 0
def newRow1 (i : Nat) : Nat := [0, 2, 1, 2, 0][i]?.getD 0
def forced1 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def single1 (i : Nat) : Nat := [2, 1, 2][i]?.getD 0
def ceiling1 (i : Nat) : Nat := [1, 1, 0][i]?.getD 0
def bill1 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
def step1 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
theorem fit_1 : Fits 3 oldRow1 newRow1 := by
  exact fitCheck 3 oldRow1 newRow1 rfl rfl rfl
theorem range_1 : (∀ k,Occurs 3 oldRow1 newRow1 k ↔ 0≤k ∧ k≤1) ∧ (UniqueLedger 3 oldRow1 newRow1 ↔ 0=1) := by
  exact rangeCheck 3 oldRow1 newRow1 0 1 fit_1 rfl rfl
theorem bins_1 : (∀ i,i≤3 → Room 3 oldRow1 newRow1 i=single1 i) ∧ (∀ i,i<3 → Base 3 oldRow1 newRow1 (i+1)=forced1 i ∧ ∀ k,(∃ f,Flows 3 oldRow1 newRow1 f ∧ f (i+1)=k) ↔ forced1 i≤k ∧ k≤ceiling1 i) := by
  exact binCheck 3 oldRow1 newRow1 forced1 single1 ceiling1 fit_1 rfl rfl rfl
theorem bill_1 : Trade 3 single1 step1 ∧ Price 3 single1 bill1 ∧ Amount 3 step1=1 ∧ Amount 3 bill1=1 ∧ Limit 3 single1=1 := by
  exact billCheck 3 single1 step1 bill1 1 rfl rfl rfl rfl rfl rfl
theorem claim_1 : ¬ Occurs 3 oldRow1 newRow1 2 := by
  exact outsideCheck 3 oldRow1 newRow1 0 1 2 range_1.1 rfl
def oldRow2 (i : Nat) : Nat := [7, 2, 6, 2, 6][i]?.getD 0
def newRow2 (i : Nat) : Nat := [1, 4, 6, 3, 4, 4, 1][i]?.getD 0
def forced2 (i : Nat) : Nat := [2, 0, 1, 0, 1][i]?.getD 0
def single2 (i : Nat) : Nat := [4, 2, 3, 2, 4][i]?.getD 0
def ceiling2 (i : Nat) : Nat := [4, 2, 3, 2, 1][i]?.getD 0
def bill2 (i : Nat) : Nat := [0, 2, 0, 2, 0][i]?.getD 0
def step2 (i : Nat) : Nat := [0, 2, 0, 2, 0, 0][i]?.getD 0
theorem fit_2 : Fits 5 oldRow2 newRow2 := by
  exact fitCheck 5 oldRow2 newRow2 rfl rfl rfl
theorem range_2 : (∀ k,Occurs 5 oldRow2 newRow2 k ↔ 4≤k ∧ k≤8) ∧ (UniqueLedger 5 oldRow2 newRow2 ↔ 4=8) := by
  exact rangeCheck 5 oldRow2 newRow2 4 8 fit_2 rfl rfl
theorem bins_2 : (∀ i,i≤5 → Room 5 oldRow2 newRow2 i=single2 i) ∧ (∀ i,i<5 → Base 5 oldRow2 newRow2 (i+1)=forced2 i ∧ ∀ k,(∃ f,Flows 5 oldRow2 newRow2 f ∧ f (i+1)=k) ↔ forced2 i≤k ∧ k≤ceiling2 i) := by
  exact binCheck 5 oldRow2 newRow2 forced2 single2 ceiling2 fit_2 rfl rfl rfl
theorem bill_2 : Trade 5 single2 step2 ∧ Price 5 single2 bill2 ∧ Amount 5 step2=4 ∧ Amount 5 bill2=4 ∧ Limit 5 single2=4 := by
  exact billCheck 5 single2 step2 bill2 4 rfl rfl rfl rfl rfl rfl
theorem claim_2 : ¬ Occurs 5 oldRow2 newRow2 3 := by
  exact outsideCheck 5 oldRow2 newRow2 4 8 3 range_2.1 rfl
def oldRow3 (i : Nat) : Nat := [1, 1][i]?.getD 0
def newRow3 (i : Nat) : Nat := [0, 1, 1, 0][i]?.getD 0
def forced3 (i : Nat) : Nat := [0, 0][i]?.getD 0
def single3 (i : Nat) : Nat := [1, 1][i]?.getD 0
def ceiling3 (i : Nat) : Nat := [1, 0][i]?.getD 0
def bill3 (i : Nat) : Nat := [1, 0][i]?.getD 0
def step3 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
theorem fit_3 : Fits 2 oldRow3 newRow3 := by
  exact fitCheck 2 oldRow3 newRow3 rfl rfl rfl
theorem range_3 : (∀ k,Occurs 2 oldRow3 newRow3 k ↔ 0≤k ∧ k≤1) ∧ (UniqueLedger 2 oldRow3 newRow3 ↔ 0=1) := by
  exact rangeCheck 2 oldRow3 newRow3 0 1 fit_3 rfl rfl
theorem bins_3 : (∀ i,i≤2 → Room 2 oldRow3 newRow3 i=single3 i) ∧ (∀ i,i<2 → Base 2 oldRow3 newRow3 (i+1)=forced3 i ∧ ∀ k,(∃ f,Flows 2 oldRow3 newRow3 f ∧ f (i+1)=k) ↔ forced3 i≤k ∧ k≤ceiling3 i) := by
  exact binCheck 2 oldRow3 newRow3 forced3 single3 ceiling3 fit_3 rfl rfl rfl
theorem bill_3 : Trade 2 single3 step3 ∧ Price 2 single3 bill3 ∧ Amount 2 step3=1 ∧ Amount 2 bill3=1 ∧ Limit 2 single3=1 := by
  exact billCheck 2 single3 step3 bill3 1 rfl rfl rfl rfl rfl rfl
def stay3 (i : Nat) : Nat := [0, 0][i]?.getD 0
def alone3 (i : Nat) : Nat := [1, 1][i]?.getD 0
def bothNew3 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
theorem claim_3 : Ledger 2 oldRow3 newRow3 stay3 alone3 bothNew3 ∧ Amount 2 bothNew3=0 ∧ Occurs 2 oldRow3 newRow3 0 := by
  exact claimCheck 2 oldRow3 newRow3 stay3 alone3 bothNew3 0 rfl rfl rfl rfl rfl rfl
def oldRow4 (i : Nat) : Nat := [1, 1][i]?.getD 0
def newRow4 (i : Nat) : Nat := [0, 1, 1, 0][i]?.getD 0
def forced4 (i : Nat) : Nat := [0, 0][i]?.getD 0
def single4 (i : Nat) : Nat := [1, 1][i]?.getD 0
def ceiling4 (i : Nat) : Nat := [1, 0][i]?.getD 0
def bill4 (i : Nat) : Nat := [1, 0][i]?.getD 0
def step4 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
theorem fit_4 : Fits 2 oldRow4 newRow4 := by
  exact fitCheck 2 oldRow4 newRow4 rfl rfl rfl
theorem range_4 : (∀ k,Occurs 2 oldRow4 newRow4 k ↔ 0≤k ∧ k≤1) ∧ (UniqueLedger 2 oldRow4 newRow4 ↔ 0=1) := by
  exact rangeCheck 2 oldRow4 newRow4 0 1 fit_4 rfl rfl
theorem bins_4 : (∀ i,i≤2 → Room 2 oldRow4 newRow4 i=single4 i) ∧ (∀ i,i<2 → Base 2 oldRow4 newRow4 (i+1)=forced4 i ∧ ∀ k,(∃ f,Flows 2 oldRow4 newRow4 f ∧ f (i+1)=k) ↔ forced4 i≤k ∧ k≤ceiling4 i) := by
  exact binCheck 2 oldRow4 newRow4 forced4 single4 ceiling4 fit_4 rfl rfl rfl
theorem bill_4 : Trade 2 single4 step4 ∧ Price 2 single4 bill4 ∧ Amount 2 step4=1 ∧ Amount 2 bill4=1 ∧ Limit 2 single4=1 := by
  exact billCheck 2 single4 step4 bill4 1 rfl rfl rfl rfl rfl rfl
def stay4 (i : Nat) : Nat := [0, 1][i]?.getD 0
def alone4 (i : Nat) : Nat := [0, 0][i]?.getD 0
def bothNew4 (i : Nat) : Nat := [0, 1, 0][i]?.getD 0
theorem claim_4 : Ledger 2 oldRow4 newRow4 stay4 alone4 bothNew4 ∧ Amount 2 bothNew4=1 ∧ Occurs 2 oldRow4 newRow4 1 := by
  exact claimCheck 2 oldRow4 newRow4 stay4 alone4 bothNew4 1 rfl rfl rfl rfl rfl rfl
def oldRow5 (i : Nat) : Nat := [3, 0, 2][i]?.getD 0
def newRow5 (i : Nat) : Nat := [0, 0, 2, 1, 2][i]?.getD 0
theorem failed_5 : ¬ (∃ f,Flows 3 oldRow5 newRow5 f) ∧ Old 3 oldRow5 1=accMass newRow5 3+1 ∧ 0<1 := by
  exact belowCheck 3 oldRow5 newRow5 1 1 rfl rfl rfl
def oldRow6 (i : Nat) : Nat := [3, 1, 2][i]?.getD 0
def newRow6 (i : Nat) : Nat := [4, 0, 0, 0, 2][i]?.getD 0
theorem failed_6 : ¬ (∃ f,Flows 3 oldRow6 newRow6 f) ∧ accMass newRow6 1=Old 3 oldRow6 1+1 ∧ 0<1 := by
  exact aboveCheck 3 oldRow6 newRow6 0 1 rfl rfl rfl
def oldRow7 (i : Nat) : Nat := [3, 0, 2][i]?.getD 0
def newRow7 (i : Nat) : Nat := [0, 0, 3, 1, 2][i]?.getD 0
theorem failed_7 : ¬ (∃ f,Flows 3 oldRow7 newRow7 f) ∧ Old 3 oldRow7 4=5 ∧ accMass newRow7 5=6 := by
  exact totalCheck 3 oldRow7 newRow7 5 6 rfl rfl rfl
def oldRow8 (i : Nat) : Nat := [0][i]?.getD 0
def newRow8 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def forced8 (i : Nat) : Nat := [0][i]?.getD 0
def single8 (i : Nat) : Nat := [0][i]?.getD 0
def ceiling8 (i : Nat) : Nat := [0][i]?.getD 0
def bill8 (i : Nat) : Nat := [0][i]?.getD 0
def step8 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem fit_8 : Fits 1 oldRow8 newRow8 := by
  exact fitCheck 1 oldRow8 newRow8 rfl rfl rfl
theorem range_8 : (∀ k,Occurs 1 oldRow8 newRow8 k ↔ 0≤k ∧ k≤0) ∧ (UniqueLedger 1 oldRow8 newRow8 ↔ 0=0) := by
  exact rangeCheck 1 oldRow8 newRow8 0 0 fit_8 rfl rfl
theorem bins_8 : (∀ i,i≤1 → Room 1 oldRow8 newRow8 i=single8 i) ∧ (∀ i,i<1 → Base 1 oldRow8 newRow8 (i+1)=forced8 i ∧ ∀ k,(∃ f,Flows 1 oldRow8 newRow8 f ∧ f (i+1)=k) ↔ forced8 i≤k ∧ k≤ceiling8 i) := by
  exact binCheck 1 oldRow8 newRow8 forced8 single8 ceiling8 fit_8 rfl rfl rfl
theorem bill_8 : Trade 1 single8 step8 ∧ Price 1 single8 bill8 ∧ Amount 1 step8=0 ∧ Amount 1 bill8=0 ∧ Limit 1 single8=0 := by
  exact billCheck 1 single8 step8 bill8 0 rfl rfl rfl rfl rfl rfl
def stay8 (i : Nat) : Nat := [0][i]?.getD 0
def alone8 (i : Nat) : Nat := [0][i]?.getD 0
def bothNew8 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem claim_8 : Ledger 1 oldRow8 newRow8 stay8 alone8 bothNew8 ∧ Amount 1 bothNew8=0 ∧ Occurs 1 oldRow8 newRow8 0 := by
  exact claimCheck 1 oldRow8 newRow8 stay8 alone8 bothNew8 0 rfl rfl rfl rfl rfl rfl
def oldRow9 (i : Nat) : Nat := [9][i]?.getD 0
def newRow9 (i : Nat) : Nat := [2, 3, 4][i]?.getD 0
def forced9 (i : Nat) : Nat := [4][i]?.getD 0
def single9 (i : Nat) : Nat := [3][i]?.getD 0
def ceiling9 (i : Nat) : Nat := [4][i]?.getD 0
def bill9 (i : Nat) : Nat := [0][i]?.getD 0
def step9 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem fit_9 : Fits 1 oldRow9 newRow9 := by
  exact fitCheck 1 oldRow9 newRow9 rfl rfl rfl
theorem range_9 : (∀ k,Occurs 1 oldRow9 newRow9 k ↔ 4≤k ∧ k≤4) ∧ (UniqueLedger 1 oldRow9 newRow9 ↔ 4=4) := by
  exact rangeCheck 1 oldRow9 newRow9 4 4 fit_9 rfl rfl
theorem bins_9 : (∀ i,i≤1 → Room 1 oldRow9 newRow9 i=single9 i) ∧ (∀ i,i<1 → Base 1 oldRow9 newRow9 (i+1)=forced9 i ∧ ∀ k,(∃ f,Flows 1 oldRow9 newRow9 f ∧ f (i+1)=k) ↔ forced9 i≤k ∧ k≤ceiling9 i) := by
  exact binCheck 1 oldRow9 newRow9 forced9 single9 ceiling9 fit_9 rfl rfl rfl
theorem bill_9 : Trade 1 single9 step9 ∧ Price 1 single9 bill9 ∧ Amount 1 step9=0 ∧ Amount 1 bill9=0 ∧ Limit 1 single9=0 := by
  exact billCheck 1 single9 step9 bill9 0 rfl rfl rfl rfl rfl rfl
def stay9 (i : Nat) : Nat := [2][i]?.getD 0
def alone9 (i : Nat) : Nat := [3][i]?.getD 0
def bothNew9 (i : Nat) : Nat := [0, 4][i]?.getD 0
theorem claim_9 : Ledger 1 oldRow9 newRow9 stay9 alone9 bothNew9 ∧ Amount 1 bothNew9=4 ∧ Occurs 1 oldRow9 newRow9 4 := by
  exact claimCheck 1 oldRow9 newRow9 stay9 alone9 bothNew9 4 rfl rfl rfl rfl rfl rfl
def oldRow10 (i : Nat) : Nat := [4, 0, 3][i]?.getD 0
def newRow10 (i : Nat) : Nat := [1, 3, 0, 2, 1][i]?.getD 0
def forced10 (i : Nat) : Nat := [0, 0, 1][i]?.getD 0
def single10 (i : Nat) : Nat := [3, 0, 2][i]?.getD 0
def ceiling10 (i : Nat) : Nat := [0, 0, 1][i]?.getD 0
def bill10 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def step10 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
theorem fit_10 : Fits 3 oldRow10 newRow10 := by
  exact fitCheck 3 oldRow10 newRow10 rfl rfl rfl
theorem range_10 : (∀ k,Occurs 3 oldRow10 newRow10 k ↔ 1≤k ∧ k≤1) ∧ (UniqueLedger 3 oldRow10 newRow10 ↔ 1=1) := by
  exact rangeCheck 3 oldRow10 newRow10 1 1 fit_10 rfl rfl
theorem bins_10 : (∀ i,i≤3 → Room 3 oldRow10 newRow10 i=single10 i) ∧ (∀ i,i<3 → Base 3 oldRow10 newRow10 (i+1)=forced10 i ∧ ∀ k,(∃ f,Flows 3 oldRow10 newRow10 f ∧ f (i+1)=k) ↔ forced10 i≤k ∧ k≤ceiling10 i) := by
  exact binCheck 3 oldRow10 newRow10 forced10 single10 ceiling10 fit_10 rfl rfl rfl
theorem bill_10 : Trade 3 single10 step10 ∧ Price 3 single10 bill10 ∧ Amount 3 step10=0 ∧ Amount 3 bill10=0 ∧ Limit 3 single10=0 := by
  exact billCheck 3 single10 step10 bill10 0 rfl rfl rfl rfl rfl rfl
def stay10 (i : Nat) : Nat := [1, 0, 0][i]?.getD 0
def alone10 (i : Nat) : Nat := [3, 0, 2][i]?.getD 0
def bothNew10 (i : Nat) : Nat := [0, 0, 0, 1][i]?.getD 0
theorem claim_10 : Ledger 3 oldRow10 newRow10 stay10 alone10 bothNew10 ∧ Amount 3 bothNew10=1 ∧ Occurs 3 oldRow10 newRow10 1 := by
  exact claimCheck 3 oldRow10 newRow10 stay10 alone10 bothNew10 1 rfl rfl rfl rfl rfl rfl
def oldRow11 (i : Nat) : Nat := [1, 1, 1, 1, 1][i]?.getD 0
def newRow11 (i : Nat) : Nat := [0, 1, 1, 1, 1, 1, 0][i]?.getD 0
def forced11 (i : Nat) : Nat := [0, 0, 0, 0, 0][i]?.getD 0
def single11 (i : Nat) : Nat := [1, 1, 1, 1, 1][i]?.getD 0
def ceiling11 (i : Nat) : Nat := [1, 1, 1, 1, 0][i]?.getD 0
def bill11 (i : Nat) : Nat := [0, 1, 0, 1, 0][i]?.getD 0
def step11 (i : Nat) : Nat := [0, 1, 0, 1, 0, 0][i]?.getD 0
theorem fit_11 : Fits 5 oldRow11 newRow11 := by
  exact fitCheck 5 oldRow11 newRow11 rfl rfl rfl
theorem range_11 : (∀ k,Occurs 5 oldRow11 newRow11 k ↔ 0≤k ∧ k≤2) ∧ (UniqueLedger 5 oldRow11 newRow11 ↔ 0=2) := by
  exact rangeCheck 5 oldRow11 newRow11 0 2 fit_11 rfl rfl
theorem bins_11 : (∀ i,i≤5 → Room 5 oldRow11 newRow11 i=single11 i) ∧ (∀ i,i<5 → Base 5 oldRow11 newRow11 (i+1)=forced11 i ∧ ∀ k,(∃ f,Flows 5 oldRow11 newRow11 f ∧ f (i+1)=k) ↔ forced11 i≤k ∧ k≤ceiling11 i) := by
  exact binCheck 5 oldRow11 newRow11 forced11 single11 ceiling11 fit_11 rfl rfl rfl
theorem bill_11 : Trade 5 single11 step11 ∧ Price 5 single11 bill11 ∧ Amount 5 step11=2 ∧ Amount 5 bill11=2 ∧ Limit 5 single11=2 := by
  exact billCheck 5 single11 step11 bill11 2 rfl rfl rfl rfl rfl rfl
def stay11 (i : Nat) : Nat := [0, 1, 0, 1, 0][i]?.getD 0
def alone11 (i : Nat) : Nat := [0, 0, 0, 0, 1][i]?.getD 0
def bothNew11 (i : Nat) : Nat := [0, 1, 0, 1, 0, 0][i]?.getD 0
theorem claim_11 : Ledger 5 oldRow11 newRow11 stay11 alone11 bothNew11 ∧ Amount 5 bothNew11=2 ∧ Occurs 5 oldRow11 newRow11 2 := by
  exact claimCheck 5 oldRow11 newRow11 stay11 alone11 bothNew11 2 rfl rfl rfl rfl rfl rfl
def oldRow12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 256][i]?.getD 0
def newRow12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256][i]?.getD 0
def forced12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 256][i]?.getD 0
def single12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def ceiling12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 256][i]?.getD 0
def bill12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def step12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem fit_12 : Fits 9 oldRow12 newRow12 := by
  exact fitCheck 9 oldRow12 newRow12 rfl rfl rfl
theorem range_12 : (∀ k,Occurs 9 oldRow12 newRow12 k ↔ 256≤k ∧ k≤256) ∧ (UniqueLedger 9 oldRow12 newRow12 ↔ 256=256) := by
  exact rangeCheck 9 oldRow12 newRow12 256 256 fit_12 rfl rfl
theorem bins_12 : (∀ i,i≤9 → Room 9 oldRow12 newRow12 i=single12 i) ∧ (∀ i,i<9 → Base 9 oldRow12 newRow12 (i+1)=forced12 i ∧ ∀ k,(∃ f,Flows 9 oldRow12 newRow12 f ∧ f (i+1)=k) ↔ forced12 i≤k ∧ k≤ceiling12 i) := by
  exact binCheck 9 oldRow12 newRow12 forced12 single12 ceiling12 fit_12 rfl rfl rfl
theorem bill_12 : Trade 9 single12 step12 ∧ Price 9 single12 bill12 ∧ Amount 9 step12=0 ∧ Amount 9 bill12=0 ∧ Limit 9 single12=0 := by
  exact billCheck 9 single12 step12 bill12 0 rfl rfl rfl rfl rfl rfl
def stay12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def alone12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def bothNew12 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 256][i]?.getD 0
theorem claim_12 : Ledger 9 oldRow12 newRow12 stay12 alone12 bothNew12 ∧ Amount 9 bothNew12=256 ∧ Occurs 9 oldRow12 newRow12 256 := by
  exact claimCheck 9 oldRow12 newRow12 stay12 alone12 bothNew12 256 rfl rfl rfl rfl rfl rfl
def oldRow13 (i : Nat) : Nat := [1, 2][i]?.getD 0
def newRow13 (i : Nat) : Nat := [0, 0, 0, 3][i]?.getD 0
theorem failed_13 : ¬ (∃ f,Flows 2 oldRow13 newRow13 f) ∧ Old 2 oldRow13 1=accMass newRow13 3+1 ∧ 0<1 := by
  exact belowCheck 2 oldRow13 newRow13 1 1 rfl rfl rfl
def oldRow14 (i : Nat) : Nat := [1, 1][i]?.getD 0
def newRow14 (i : Nat) : Nat := [0, 0, 0, 2][i]?.getD 0
theorem failed_14 : ¬ (∃ f,Flows 2 oldRow14 newRow14 f) ∧ Old 2 oldRow14 1=accMass newRow14 3+1 ∧ 0<1 := by
  exact belowCheck 2 oldRow14 newRow14 1 1 rfl rfl rfl
