import TwoPencils
open RunNames LineItems TwoPencils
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

def cellOK (g : Grid) (m d : Nat) :=
  if m=0 then sameN (g m d) 1 else if m<d then sameN (g m d) 0
  else sameN (g m d) (g m (d+1)+g (m-d) d)

theorem tableCheck (n : Nat) (g : Grid)
    (h : allTests (n+1) (fun m=>allTests (n+1) (fun i=>cellOK g m (i+1)))=true) :
    Table n g := by
  intro m d l p u
  unfold leN at l u
  change 0<d at p
  unfold successor at u
  have t := (allTests_iff _ _).mp ((allTests_iff _ _).mp h m (by omega)) (d-1) (by omega)
  rw [show d-1+1=d by omega] at t
  unfold Cell both implies eqN leN ltN zero one addN minus successor
  unfold cellOK sameN at t
  split at t
  · rename_i e
    exact ⟨fun _ => of_decide_eq_true t,by intro;omega⟩
  · split at t
    · exact ⟨by intro;omega,fun _ => ⟨fun _ => of_decide_eq_true t,by intro;omega⟩⟩
    · exact ⟨by intro;omega,fun _ => ⟨by intro;omega,fun _ => of_decide_eq_true t⟩⟩

theorem countCheck (k : Nat) (g : Grid) (a b w : Nat)
    (grid : Table (Room k) g) (lo : decide (2≤k)=true)
    (manuals : ReadCount k g=a) (plans : Orders k=b)
    (fit : decide (a≤power w)=true)
    (tight : decide (w=0 ∨ power (w-1)<a)=true) :
    Manuals k=a ∧ Layouts k=b ∧ CanLabel (Manuals k) (power w) ∧
      (w=0 ∨ ¬ CanLabel (Manuals k) (power (w-1))) := by
  have v : Manuals k=a := Eq.trans (read_law _ _ grid) manuals
  have l : 2≤k := of_decide_eq_true lo
  have t : Layouts k=b := Eq.trans (order_law _ l) plans
  rw [v,t]
  refine ⟨rfl,rfl,(RunNames.bits_law _ _).mpr (show a≤power w from of_decide_eq_true fit),?_⟩
  rcases of_decide_eq_true tight with h|h
  · exact .inl h
  · exact .inr (fun x => Nat.not_le_of_lt h ((RunNames.bits_law _ _).mp x))

theorem siteCheck (k : Nat) (r key : Row)
    (m : mass r = Room k) (v : legal false 2 r=true)
    (c : decide (3≤oddCount r)=true) (s : sorted r=key) :
    member (Wins off k) r ∧ member (Wins lit k) key ∧ Reorder r key := by
  have p := (list_law off k r).mpr ⟨⟨m,v⟩,show 3≤oddCount r from of_decide_eq_true c⟩
  subst key
  exact ⟨p,canonical_law k r p⟩

theorem differenceCheck (r t : Row) (d x y : Nat)
    (u : copies d r=x) (v : copies d t=y) (l : decide (x≠y)=true) :
    copies d r=x ∧ copies d t=y ∧ ¬ Reorder r t := by
  exact ⟨u,v,fun h => (of_decide_eq_true l) (u.symm.trans (Eq.trans (h d) v))⟩

theorem equalCheck (k : Nat) (r t : Row)
    (p : member (Wins off k) r) (q : member (Wins off k) t)
    (v : sorted r=sorted t) : Reorder r t := (quotient_law k r t p q).mp v

theorem refusalCheck (k : Nat) (r : Row)
    (z : oddCount r=1) : ¬ member (Wins off k) r := by
  intro p
  have x : 3≤oddCount r := ((list_law _ _ _).mp p).2
  omega

-- Internal drawer positions begin at zero. A true bit denotes the edge to the right.
def edgeRight : Row → Nat → Bool
  | [],_ => false
  | x::t,i => if i<x then decide (i+1<x) else edgeRight t (i-x)

def Card (n k : Nat) (r v : Row) : Prop :=
  v.Nodup ∧ v.length≤k ∧ (∀ i,i∈v → i<n) ∧
  ∀ i,i<n → edgeRight r i=true → i∈v ∨ i+1∈v

def checkedMap (n : Nat) (r t : Row) (p q : View) :=
  allTests n (fun i => decide (p i<n) && sameN (q (p i)) i &&
    (!edgeRight r i || (decide (i+1<n) && edgeRight t (p i) && sameN (p (i+1)) (p i+1))))

def Carries (n k : Nat) (r t : Row) (p q : View) : Prop :=
  ∀ v,Card n k r v → Card n k t (v.map p) ∧ (v.map p).map q=v

theorem mappingCheck (n : Nat) (r t : Row) (p q : View) (h : checkedMap n r t p q=true) :
    ∀ i,i<n → (p i<n ∧ q (p i)=i) ∧
      (edgeRight r i=true → (i+1<n ∧ edgeRight t (p i)=true) ∧ p (i+1)=p i+1) := by
  intro i hi
  have u := (allTests_iff _ _).mp h i hi
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',sameN,decide_eq_true_iff] at u
  refine ⟨u.1,?_⟩
  intro e
  rcases u.2 with v|v
  · rw [v] at e;contradiction
  · exact v

theorem transferCheck (n k : Nat) (r t : Row) (p q : View)
    (h : checkedMap n r t p q=true) (l : checkedMap n t r q p=true) :
    Carries n k r t p q := by
  intro v x
  have a := mappingCheck _ _ _ _ _ h
  have b := mappingCheck _ _ _ _ _ l
  have clean (xs : Row) (fresh : xs.Nodup) (ok : ∀ i,i∈xs → i<n) :
      (xs.map p).Nodup ∧ (xs.map p).map q=xs := by
    induction xs with
    | nil => exact ⟨List.nodup_nil,rfl⟩
    | cons i tail ih =>
      rw [List.nodup_cons] at fresh
      have left := (a i (ok i (List.mem_cons_self ..))).1.2
      have u (j : Nat) (e : j∈tail) := ok j (List.mem_cons_of_mem _ e)
      obtain ⟨s,w⟩ := ih fresh.2 u
      rw [List.map_cons,List.map_cons,List.nodup_cons,left,w]
      refine ⟨⟨?_,s⟩,rfl⟩
      intro hit
      obtain ⟨j,jt,e⟩ := List.mem_map.mp hit
      have eq := (a j (u j jt)).1.2
      rw [e,left] at eq
      exact fresh.1 (eq.symm ▸ jt)
  obtain ⟨s,u⟩ := clean v x.1 x.2.2.1
  refine ⟨⟨s,?_,?_,?_⟩,u⟩
  · rw [List.length_map];exact x.2.1
  · intro i hi
    obtain ⟨j,jv,rfl⟩ := List.mem_map.mp hi
    exact (a _ (x.2.2.1 j jv)).1.1
  · intro j hj edge
    obtain ⟨⟨z,back⟩,step⟩ := b j hj
    obtain ⟨⟨j1,hit⟩,right⟩ := step edge
    rcases x.2.2.2 (q j) z hit with v1|v2
    · exact .inl (List.mem_map.mpr ⟨q j,v1,back⟩)
    · exact .inr (List.mem_map.mpr ⟨q j+1,v2,by rw [← right];exact (b _ j1).1.2⟩)

theorem mapCheck (n k : Nat) (r t : Row) (p q : View)
    (h : checkedMap n r t p q=true) (l : checkedMap n t r q p=true) :
    Carries n k r t p q ∧ Carries n k t r q p :=
  ⟨transferCheck _ _ _ _ _ _ h l,transferCheck _ _ _ _ _ _ l h⟩
def panel4 (i j : Nat) : Nat := (([[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 5, 2, 1, 1, 0, 0, 0, 0, 0, 0], [0, 7, 2, 1, 1, 1, 0, 0, 0, 0, 0], [0, 11, 4, 2, 1, 1, 1, 0, 0, 0, 0], [0, 15, 4, 2, 1, 1, 1, 1, 0, 0, 0], [0, 22, 7, 3, 2, 1, 1, 1, 1, 0, 0], [0, 30, 8, 4, 2, 1, 1, 1, 1, 1, 0]][i]?.getD [])[j]?).getD 0
theorem grid_4 : Table 9 panel4 := by
  exact tableCheck 9 panel4 rfl
theorem count_4 : Manuals 4=1 ∧ Layouts 4=1 ∧ CanLabel (Manuals 4) (power 0) ∧ (0=0 ∨ ¬ CanLabel (Manuals 4) (power (0-1))) := by
  exact countCheck 4 panel4 1 1 0 grid_4 rfl rfl rfl rfl rfl
def panel5 (i j : Nat) : Nat := (([[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 5, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 7, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 11, 4, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 15, 4, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0], [0, 22, 7, 3, 2, 1, 1, 1, 1, 0, 0, 0, 0], [0, 30, 8, 4, 2, 1, 1, 1, 1, 1, 0, 0, 0], [0, 42, 12, 5, 3, 2, 1, 1, 1, 1, 1, 0, 0], [0, 56, 14, 6, 3, 2, 1, 1, 1, 1, 1, 1, 0]][i]?.getD [])[j]?).getD 0
theorem grid_5 : Table 11 panel5 := by
  exact tableCheck 11 panel5 rfl
theorem count_5 : Manuals 5=2 ∧ Layouts 5=7 ∧ CanLabel (Manuals 5) (power 1) ∧ (1=0 ∨ ¬ CanLabel (Manuals 5) (power (1-1))) := by
  exact countCheck 5 panel5 2 7 1 grid_5 rfl rfl rfl rfl rfl
def panel8 (i j : Nat) : Nat := (([[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 5, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 7, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 11, 4, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 15, 4, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 22, 7, 3, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 30, 8, 4, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 42, 12, 5, 3, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 56, 14, 6, 3, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 77, 21, 9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 101, 24, 10, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [0, 135, 34, 13, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], [0, 176, 41, 17, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], [0, 231, 55, 21, 11, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], [0, 297, 66, 25, 12, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]][i]?.getD [])[j]?).getD 0
theorem grid_8 : Table 17 panel8 := by
  exact tableCheck 17 panel8 rfl
theorem count_8 : Manuals 8=21 ∧ Layouts 8=411 ∧ CanLabel (Manuals 8) (power 5) ∧ (5=0 ∨ ¬ CanLabel (Manuals 8) (power (5-1))) := by
  exact countCheck 8 panel8 21 411 5 grid_8 rfl rfl rfl rfl rfl
def panel10 (i j : Nat) : Nat := (([[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 5, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 7, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 11, 4, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 15, 4, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 22, 7, 3, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 30, 8, 4, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 42, 12, 5, 3, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 56, 14, 6, 3, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 77, 21, 9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 101, 24, 10, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 135, 34, 13, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 176, 41, 17, 8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 231, 55, 21, 11, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 297, 66, 25, 12, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [0, 385, 88, 33, 16, 9, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], [0, 490, 105, 39, 18, 10, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], [0, 627, 137, 49, 24, 13, 8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], [0, 792, 165, 60, 27, 15, 9, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]][i]?.getD [])[j]?).getD 0
theorem grid_10 : Table 21 panel10 := by
  exact tableCheck 21 panel10 rfl
theorem count_10 : Manuals 10=68 ∧ Layouts 10=3949 ∧ CanLabel (Manuals 10) (power 7) ∧ (7=0 ∨ ¬ CanLabel (Manuals 10) (power (7-1))) := by
  exact countCheck 10 panel10 68 3949 7 grid_10 rfl rfl rfl rfl rfl
def leftRow0 : Row := [3, 3, 3, 2]
def key0_0 : Row := [2, 3, 3, 3]
theorem site_0_0 : member (Wins off 5) leftRow0 ∧ member (Wins lit 5) key0_0 ∧ Reorder leftRow0 key0_0 := by
  exact siteCheck 5 leftRow0 key0_0 rfl rfl rfl rfl
def rightRow0 : Row := [2, 3, 3, 3]
def key0_1 : Row := [2, 3, 3, 3]
theorem site_0_1 : member (Wins off 5) rightRow0 ∧ member (Wins lit 5) key0_1 ∧ Reorder rightRow0 key0_1 := by
  exact siteCheck 5 rightRow0 key0_1 rfl rfl rfl rfl
def direct0 (i : Nat) : Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1][i]?.getD 0
def inverse0 (i : Nat) : Nat := [9, 10, 0, 1, 2, 3, 4, 5, 6, 7, 8][i]?.getD 0
theorem match_0 : Reorder leftRow0 rightRow0 := by
  exact equalCheck 5 leftRow0 rightRow0 site_0_0.1 site_0_1.1 rfl
theorem move_0 : Carries 11 5 leftRow0 rightRow0 direct0 inverse0 ∧ Carries 11 5 rightRow0 leftRow0 inverse0 direct0 := by
  exact mapCheck 11 5 leftRow0 rightRow0 direct0 inverse0 rfl rfl
def leftRow1 : Row := [3, 3, 3, 2]
def key1_0 : Row := [2, 3, 3, 3]
theorem site_1_0 : member (Wins off 5) leftRow1 ∧ member (Wins lit 5) key1_0 ∧ Reorder leftRow1 key1_0 := by
  exact siteCheck 5 leftRow1 key1_0 rfl rfl rfl rfl
def rightRow1 : Row := [3, 3, 5]
def key1_1 : Row := [3, 3, 5]
theorem site_1_1 : member (Wins off 5) rightRow1 ∧ member (Wins lit 5) key1_1 ∧ Reorder rightRow1 key1_1 := by
  exact siteCheck 5 rightRow1 key1_1 rfl rfl rfl rfl
theorem miss_1 : copies 2 leftRow1=1 ∧ copies 2 rightRow1=0 ∧ ¬ Reorder leftRow1 rightRow1 := by
  exact differenceCheck leftRow1 rightRow1 2 1 0 rfl rfl rfl
def leftRow2 : Row := [3, 3, 3]
def key2_0 : Row := [3, 3, 3]
theorem site_2_0 : member (Wins off 4) leftRow2 ∧ member (Wins lit 4) key2_0 ∧ Reorder leftRow2 key2_0 := by
  exact siteCheck 4 leftRow2 key2_0 rfl rfl rfl rfl
def rightRow2 : Row := [3, 3, 3]
def key2_1 : Row := [3, 3, 3]
theorem site_2_1 : member (Wins off 4) rightRow2 ∧ member (Wins lit 4) key2_1 ∧ Reorder rightRow2 key2_1 := by
  exact siteCheck 4 rightRow2 key2_1 rfl rfl rfl rfl
def direct2 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8][i]?.getD 0
def inverse2 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8][i]?.getD 0
theorem match_2 : Reorder leftRow2 rightRow2 := by
  exact equalCheck 4 leftRow2 rightRow2 site_2_0.1 site_2_1.1 rfl
theorem move_2 : Carries 9 4 leftRow2 rightRow2 direct2 inverse2 ∧ Carries 9 4 rightRow2 leftRow2 inverse2 direct2 := by
  exact mapCheck 9 4 leftRow2 rightRow2 direct2 inverse2 rfl rfl
def leftRow3 : Row := [2, 9]
theorem site_3_0 : ¬ member (Wins off 5) leftRow3 := by
  exact refusalCheck 5 leftRow3 rfl
def rightRow3 : Row := [3, 3, 5]
def key3_1 : Row := [3, 3, 5]
theorem site_3_1 : member (Wins off 5) rightRow3 ∧ member (Wins lit 5) key3_1 ∧ Reorder rightRow3 key3_1 := by
  exact siteCheck 5 rightRow3 key3_1 rfl rfl rfl rfl
def leftRow4 : Row := [11]
theorem site_4_0 : ¬ member (Wins off 5) leftRow4 := by
  exact refusalCheck 5 leftRow4 rfl
def rightRow4 : Row := [2, 9]
theorem site_4_1 : ¬ member (Wins off 5) rightRow4 := by
  exact refusalCheck 5 rightRow4 rfl
def leftRow5 : Row := [3, 5, 2, 2, 5]
def key5_0 : Row := [2, 2, 3, 5, 5]
theorem site_5_0 : member (Wins off 8) leftRow5 ∧ member (Wins lit 8) key5_0 ∧ Reorder leftRow5 key5_0 := by
  exact siteCheck 8 leftRow5 key5_0 rfl rfl rfl rfl
def rightRow5 : Row := [2, 3, 5, 5, 2]
def key5_1 : Row := [2, 2, 3, 5, 5]
theorem site_5_1 : member (Wins off 8) rightRow5 ∧ member (Wins lit 8) key5_1 ∧ Reorder rightRow5 key5_1 := by
  exact siteCheck 8 rightRow5 key5_1 rfl rfl rfl rfl
def direct5 (i : Nat) : Nat := [2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 15, 16, 10, 11, 12, 13, 14][i]?.getD 0
def inverse5 (i : Nat) : Nat := [8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 10, 11][i]?.getD 0
theorem match_5 : Reorder leftRow5 rightRow5 := by
  exact equalCheck 8 leftRow5 rightRow5 site_5_0.1 site_5_1.1 rfl
theorem move_5 : Carries 17 8 leftRow5 rightRow5 direct5 inverse5 ∧ Carries 17 8 rightRow5 leftRow5 inverse5 direct5 := by
  exact mapCheck 17 8 leftRow5 rightRow5 direct5 inverse5 rfl rfl
def leftRow6 : Row := [3, 9, 9]
def key6_0 : Row := [3, 9, 9]
theorem site_6_0 : member (Wins off 10) leftRow6 ∧ member (Wins lit 10) key6_0 ∧ Reorder leftRow6 key6_0 := by
  exact siteCheck 10 leftRow6 key6_0 rfl rfl rfl rfl
def rightRow6 : Row := [5, 5, 11]
def key6_1 : Row := [5, 5, 11]
theorem site_6_1 : member (Wins off 10) rightRow6 ∧ member (Wins lit 10) key6_1 ∧ Reorder rightRow6 key6_1 := by
  exact siteCheck 10 rightRow6 key6_1 rfl rfl rfl rfl
theorem miss_6 : copies 3 leftRow6=1 ∧ copies 3 rightRow6=0 ∧ ¬ Reorder leftRow6 rightRow6 := by
  exact differenceCheck leftRow6 rightRow6 3 1 0 rfl rfl rfl
def leftRow7 : Row := [3, 9, 9]
def key7_0 : Row := [3, 9, 9]
theorem site_7_0 : member (Wins off 10) leftRow7 ∧ member (Wins lit 10) key7_0 ∧ Reorder leftRow7 key7_0 := by
  exact siteCheck 10 leftRow7 key7_0 rfl rfl rfl rfl
def rightRow7 : Row := [9, 3, 9]
def key7_1 : Row := [3, 9, 9]
theorem site_7_1 : member (Wins off 10) rightRow7 ∧ member (Wins lit 10) key7_1 ∧ Reorder rightRow7 key7_1 := by
  exact siteCheck 10 rightRow7 key7_1 rfl rfl rfl rfl
def direct7 (i : Nat) : Nat := [9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20][i]?.getD 0
def inverse7 (i : Nat) : Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 12, 13, 14, 15, 16, 17, 18, 19, 20][i]?.getD 0
theorem match_7 : Reorder leftRow7 rightRow7 := by
  exact equalCheck 10 leftRow7 rightRow7 site_7_0.1 site_7_1.1 rfl
theorem move_7 : Carries 21 10 leftRow7 rightRow7 direct7 inverse7 ∧ Carries 21 10 rightRow7 leftRow7 inverse7 direct7 := by
  exact mapCheck 21 10 leftRow7 rightRow7 direct7 inverse7 rfl rfl
def leftRow8 : Row := [3, 3, 3, 3, 5]
def key8_0 : Row := [3, 3, 3, 3, 5]
theorem site_8_0 : member (Wins off 8) leftRow8 ∧ member (Wins lit 8) key8_0 ∧ Reorder leftRow8 key8_0 := by
  exact siteCheck 8 leftRow8 key8_0 rfl rfl rfl rfl
def rightRow8 : Row := [5, 3, 3, 3, 3]
def key8_1 : Row := [3, 3, 3, 3, 5]
theorem site_8_1 : member (Wins off 8) rightRow8 ∧ member (Wins lit 8) key8_1 ∧ Reorder rightRow8 key8_1 := by
  exact siteCheck 8 rightRow8 key8_1 rfl rfl rfl rfl
def direct8 (i : Nat) : Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 1, 2, 3, 4][i]?.getD 0
def inverse8 (i : Nat) : Nat := [12, 13, 14, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11][i]?.getD 0
theorem match_8 : Reorder leftRow8 rightRow8 := by
  exact equalCheck 8 leftRow8 rightRow8 site_8_0.1 site_8_1.1 rfl
theorem move_8 : Carries 17 8 leftRow8 rightRow8 direct8 inverse8 ∧ Carries 17 8 rightRow8 leftRow8 inverse8 direct8 := by
  exact mapCheck 17 8 leftRow8 rightRow8 direct8 inverse8 rfl rfl
