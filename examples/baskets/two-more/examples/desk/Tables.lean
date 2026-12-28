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
