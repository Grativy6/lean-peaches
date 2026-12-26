import Fingerprint

/-! A sender knows the exceptional index. The courier observes exactly
    the labels of the rows in the packet and the public selector. -/
namespace Partner
open RunNames Retired CompleteTable Keep Roof Fingerprint

abbrev Plan := Nat → Nat → Bool
def allPlan (p : Plan → Prop) := ∀ m,p m
def somePlan (p : Plan → Prop) := ∃ m,p m
def testLT (i j : Nat) := decide (i < j)
def parity (i : Nat) := i % 2
def total : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => total n f + f n

def Drop : Plan → Nat → Nat → Prop :=
fun m i j => eqB (m i j) lit

def Fit : Nat → Plan → Prop :=
fun n m => allN (fun i => allN (fun j => implies (Drop m i j)
  (both (ltN i n) (both (ltN j n) (neN i j)))))

def Absent : Plan → Nat → Nat → Nat → Prop :=
fun m i a b => either (both (eqN i a) (Drop m i b))
  (both (eqN i b) (Drop m i a))

def LooksSame : Plan → Nat → Plan → Nat → Prop :=
fun m i p j => allN (fun a => allN (fun b =>
  iffP (Absent m i a b) (Absent p j a b)))

def Full : Plan → Nat → Prop :=
fun m i => allN (fun j => deny (Drop m i j))

def Covered : Nat → Plan → Prop :=
fun n m => allN (fun i => implies (ltN i n)
  (someN (fun j => both (ltN j n) (both (neN i j) (LooksSame m i m j)))))

def Matching : Plan → Prop :=
fun m => allN (fun i => allN (fun j => implies (Drop m i j)
  (both (Drop m j i) (allN (fun k => implies (Drop m i k) (eqN j k))))))

def Company : Nat → Plan → Prop :=
fun n m => allN (fun i => implies (ltN i n) (implies (Full m i)
  (someN (fun j => both (ltN j n) (both (neN i j) (Full m j))))))

def Saved : Nat → Plan → Nat → Nat :=
fun n m i => total n (fun j => mark (m i j))

def Savings : Nat → Plan → Nat :=
fun n m => total n (Saved n m)

def Feasible : Nat → Nat → Prop :=
fun n s => somePlan (fun m =>
  both (Fit n m) (both (Covered n m) (eqN (Savings n m) s)))

def LegalCount : Nat → Nat → Prop :=
fun n s => both (leN s n) (both (eqN (parity s) zero) (neN (successor s) n))

def Block : Nat → Plan :=
fun s i j => andB (andB (testLT i s) (testLT j s))
  (andB (notB (sameN i j)) (sameN (half i) (half j)))

def Best : Nat → Nat :=
fun n => choose (sameN (parity n) zero) n (subN n three)

def Turn : Nat → Bool → Nat → Nat :=
fun n b i => choose b
  (choose (testLT (successor i) n) (successor i) zero)
  (choose (sameN i zero) (subN n one) (subN i one))

def Around : Nat → Bool → Plan :=
fun n b i j => andB (testLT i n) (sameN j (Turn n b i))

def SpareLaw : Prop :=
allN (fun n => allPlan (fun m => allB (fun b => allN (fun i => allN (fun j =>
  implies (leN three n) (implies (Fit n m) (implies (Drop m i j)
    (Spare n (Policy n i b) (flip (atIndex i) j)))))))))

def CollisionLaw : Prop :=
allPlan (fun m => allN (fun i => allPlan (fun p => allN (fun j =>
  implies (neN i j) (implies (LooksSame m i p j)
    (allN (fun k => implies (Drop m i k) (both (eqN k j) (Drop p j i)))))))))

def PriceLaw : Prop :=
allN (fun n => allPlan (fun m => allN (fun i => allPlan (fun p => allN (fun j =>
  implies (neN i j) (implies (LooksSame m i p j) (leN (Saved n m i) one)))))))

def CharacterLaw : Prop :=
allN (fun n => allPlan (fun m => implies (Fit n m)
  (iffP (Covered n m) (both (Matching m) (Company n m)))))

def EvenLaw : Prop :=
allN (fun n => allPlan (fun m => implies (Fit n m) (implies (Covered n m)
  (eqN (parity (Savings n m)) zero))))

def LimitLaw : Prop :=
allN (fun n => allPlan (fun m => implies (Fit n m) (implies (Covered n m)
  (LegalCount n (Savings n m)))))

def BuildLaw : Prop :=
allN (fun n => allN (fun s => implies (LegalCount n s)
  (both (Fit n (Block s)) (both (Covered n (Block s)) (eqN (Savings n (Block s)) s)))))

def SpectrumLaw : Prop :=
allN (fun n => allN (fun s => iffP (Feasible n s) (LegalCount n s)))

def BestLaw : Prop :=
allN (fun n => implies (leN two n)
  (both (Feasible n (Best n)) (allN (fun s => implies (Feasible n s) (leN s (Best n))))))

def OddLaw : Prop :=
allN (fun k => eqN (Best (addN (double k) three)) (double k))

def RingLaw : Prop :=
allN (fun n => allB (fun b => implies (leN three n)
  (both (Fit n (Around n b)) (allN (fun i => implies (ltN i n)
    (eqN (Saved n (Around n b) i) one))))))

def HiddenLaw : Prop :=
allN (fun n => allB (fun b => allN (fun i =>
  implies (leN three n) (implies (ltN i n)
    (both (ltN (Turn n b i) n) (both (neN i (Turn n b i))
      (LooksSame (Around n b) i (Around n (notB b)) (Turn n b i))))))))

def VisibleLaw : Prop :=
allN (fun n => allB (fun b => allN (fun i => allN (fun j =>
  implies (leN three n) (implies (ltN i n) (implies (ltN j n)
    (implies (LooksSame (Around n b) i (Around n b) j) (eqN i j))))))))

private theorem dist_step (n : Nat) (x y : Seen) :
    Dist (n+1) x y = Dist n x y + (if x n = y n then 0 else 1) := by
  unfold Dist addN gap
  rw [count,count]
  cases x n <;> cases y n <;> simp <;> omega

private theorem flip_dist (n i : Nat) (x : Seen) :
    Dist n (Roof.flip x i) x = if i<n then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dist_step,ih]
    by_cases h : n=i
    · subst n
      simp [Roof.flip]
    · simp only [Roof.flip,h,↓reduceIte]
      split <;> split <;> omega

theorem spare_law : SpareLaw := by
  intro n m b i j hn h d
  obtain ⟨hi,hj,_⟩ := h i j d
  exact (star_law n i b (by change 2≤n;change 3≤n at hn;omega) hi _).mpr
    ((flip_dist n j _).trans (ite_eq_left hj))

private theorem flip_view {m p : Plan} {i j : Nat} (e : LooksSame m i p j) :
    LooksSame p j m i := fun a b => (e a b).symm

theorem collision_law : CollisionLaw := by
  intro m i p j h e k d
  rcases (e i k).mp (Or.inl ⟨rfl,d⟩) with ⟨ji,_⟩ | ⟨jk,r⟩
  · exact (h ji.symm).elim
  · exact ⟨jk.symm,r⟩

private theorem hits {m p : Plan} {i j : Nat} (h : i≠j)
    (e : LooksSame m i p j) {k : Nat} (d : Drop m i k) : k=j ∧ Drop p j i :=
  collision_law m i p j h e k d

private theorem only_one {n : Nat} {f : Nat → Bool} {j : Nat}
    (h : ∀ k, f k = true → k=j) :
    total n (fun k => mark (f k)) = if j<n ∧ f j=true then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases t : n=j
    · subst j
      cases f n <;> simp [mark]
    · have : f n = false := by
        cases e : f n with
        | false => rfl
        | true => exact (t (h _ e)).elim
      rw [this, show mark false=0 from rfl]
      by_cases z : f j=true
      · simp only [z,and_true]
        split <;> split <;> omega
      · simp [z]

theorem price_law : PriceLaw := by
  intro n m i p j h e
  change total n (fun k => mark (m i k)) ≤ 1
  rw [only_one (j:=j) (fun _ d => (hits h e d).1)]
  split <;> decide

private theorem forced {n : Nat} {m : Plan} (h : Fit n m) (c : Covered n m) :
    Matching m := by
  intro i j d
  obtain ⟨x,_,ne,e⟩ := c i (h i j d).1
  obtain ⟨a,r⟩ := hits ne e d
  subst x
  exact ⟨r,fun _ u => (hits ne e u).1.symm⟩

private theorem live {m : Plan} {i j : Nat} (h : Matching m) (d : Drop m i j) :
    LooksSame m i m j := by
  have push : ∀ x y, Drop m x y → ∀ a b, Absent m x a b → Absent m y a b := by
    intro x y xy a b z
    obtain ⟨back,one⟩ := h x y xy
    rcases z with ⟨xa,xb⟩ | ⟨xb,xa⟩
    · subst a
      exact Or.inr ⟨one b xb,back⟩
    · subst b
      exact Or.inl ⟨one a xa,back⟩
  exact fun a b => ⟨push i j d a b,push j i (h i j d).1 a b⟩

private theorem no_label {m : Plan} {i : Nat} (h : Full m i) (a b : Nat) :
    ¬ Absent m i a b := by
  rintro (⟨_,d⟩ | ⟨_,d⟩)
  · exact h b d
  · exact h a d

theorem character_law : CharacterLaw := by
  intro n m h
  constructor
  · intro c
    refine ⟨forced h c,?_⟩
    intro i hi full
    obtain ⟨j,hj,d,e⟩ := c _ hi
    refine ⟨j,hj,d,?_⟩
    intro k z
    exact no_label full j k ((e j k).mpr (Or.inl ⟨rfl,z⟩))
  · rintro ⟨r,g⟩ i hi
    by_cases t : ∃ j, Drop m i j
    · obtain ⟨j,d⟩ := t
      obtain ⟨_,hj,ne⟩ := h _ _ d
      exact ⟨j,hj,ne,live r d⟩
    · have fi : Full m i := fun j d => t ⟨j,d⟩
      obtain ⟨j,hj,ne,fj⟩ := g i hi fi
      exact ⟨j,hj,ne,fun a b => iff_of_false (no_label fi a b) (no_label fj a b)⟩

private theorem total_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ k,k<n → f k=g k) : total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun k hk => h k (by omega)),h n (by omega)]

private theorem fuse (n : Nat) (f g : Nat → Nat) :
    total n (fun k => f k+g k)=total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih];omega

private theorem none_total (n : Nat) : total n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih]

private theorem commute (n r : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total r (f i))=total r (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => exact (none_total r).symm
  | succ n ih =>
    rw [total,ih,←fuse]
    rfl

private theorem half_edges (m : Plan) (n : Nat) (h : Fit n m) (r : Matching m) (i j : Nat) :
    mark (m i j) = (if i<j then mark (m i j) else 0) +
                    (if j<i then mark (m j i) else 0) := by
  have sym : m i j=m j i := by
    have a : m i j=true → m j i=true := fun b => (r i j b).1
    have b : m j i=true → m i j=true := fun z => (r j i z).1
    cases x : m i j <;> cases y : m j i <;> simp_all
  by_cases e : i=j
  · subst j
    have f : m i i ≠ true := fun d => (h i i d).2.2 rfl
    simp [mark,f]
  · rw [←sym]
    split <;> split <;> omega

theorem even_law : EvenLaw := by
  intro n m h c
  let upper := fun i j => if i<j then mark (m i j) else 0
  have e : Savings n m =
      total n (fun i => total n (upper i)) + total n (fun j => total n (fun i => upper i j)) := by
    rw [←fuse]
    apply total_congr
    intro i _
    rw [←fuse]
    exact total_congr fun j _ => half_edges m n h (forced h c) i j
  rw [commute n n upper] at e
  change Savings n m % 2=0
  omega

private theorem row_bound {m : Plan} {n : Nat} (c : Covered n m) (i : Nat) (hi : i<n) :
    Saved n m i≤1 := by
  obtain ⟨j,_,ne,e⟩ := c i hi
  exact price_law n m i m j ne e

private theorem row_value {m : Plan} {n : Nat} (h : Fit n m) (r : Matching m)
    {i j : Nat} (d : Drop m i j) : Saved n m i=1 := by
  have hj : j<n := (h _ _ d).2.1
  have dj : m i j=true := d
  exact (only_one (n:=n) (j:=j) (f:=m i) (fun k z => (r _ _ d).2 k z |>.symm)).trans
    (ite_eq_left ⟨hj,dj⟩)

private theorem empty_row {m : Plan} {i : Nat} (n : Nat) (e : Full m i) : Saved n m i=0 := by
  refine (total_congr ?_).trans (none_total n)
  intro j _
  have d : m i j≠true := e j
  simp [mark,d]

private theorem low {n : Nat} {f : Nat → Nat} (h : ∀ k,k<n → f k≤1) : total n f≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := ih (fun k hk => h k (by omega))
    have b := h n (by omega)
    rw [total]
    omega

private theorem ones (n : Nat) : total n (fun _ => 1)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih]

private theorem spike (n i : Nat) (h : i<n) : total n (fun k => if k=i then 1 else 0)=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases u : n=i
    · subst i
      have e : total n (fun k => if k=n then 1 else 0)=0 := by
        refine (total_congr ?_).trans (none_total n)
        intro k hk
        exact ite_eq_right (by omega)
      simp [e]
    · rw [ih (by omega),ite_eq_right u]

theorem limit_law : LimitLaw := by
  intro n m h c
  refine ⟨low (row_bound c),even_law n m h c,?_⟩
  intro deficit
  change Savings n m+1=n at deficit
  have miss : ∃ i,i<n ∧ Full m i := by
    apply Classical.byContradiction
    intro none
    have e : Savings n m=n := by
      refine (total_congr ?_).trans (ones n)
      intro k hk
      by_cases y : ∃ j,Drop m k j
      · obtain ⟨_,d⟩ := y
        exact row_value h (forced h c) d
      · exact (none ⟨k,hk,fun j d => y ⟨j,d⟩⟩).elim
    omega
  obtain ⟨i,hi,fi⟩ := miss
  obtain ⟨j,hj,ne,fj⟩ := ((character_law n m h).mp c).2 i hi fi
  have d : i≠j := ne
  have upper : Savings n m+1+1≤n := by
    suffices l : Savings n m+total n (fun k => if k=i then 1 else 0)+
        total n (fun k => if k=j then 1 else 0)≤n by
      rwa [spike n i hi,spike n j hj] at l
    unfold Savings
    rw [←fuse,←fuse]
    apply low
    intro k hk
    have a := row_bound c k hk
    by_cases e : k=i
    · subst k
      simp [empty_row n fi,d]
    · by_cases g : k=j
      · subst k
        simp [empty_row n fj,e]
      · simpa [e,g] using a
  omega

private theorem block_test (s i j : Nat) : Drop (Block s) i j ↔
    i<s ∧ j<s ∧ i≠j ∧ i/2=j/2 := by
  by_cases e : i/2=j/2 <;> simp [Drop,Block,eqB,lit,andB,testLT,notB,sameN,half,and_assoc,e]

private theorem partner {s i : Nat} (hs : s%2=0) (hi : i<s) :
    ∃ j, Drop (Block s) i j := by
  by_cases h : i%2=0
  · exact ⟨i+1,(block_test _ _ _).mpr (by omega)⟩
  · exact ⟨i-1,(block_test _ _ _).mpr (by omega)⟩

private theorem prefix_count (n s : Nat) :
    total n (fun k => if k<s then 1 else 0)=min s n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    split <;> omega

theorem build_law : BuildLaw := by
  intro n s ok
  obtain ⟨hs,hp,hn⟩ := ok
  change s≤n at hs
  change s%2=0 at hp
  change s+1≠n at hn
  have valid : Fit n (Block s) := by
    intro i j d
    obtain ⟨u,v,w,_⟩ := (block_test _ _ _).mp d
    exact ⟨Nat.lt_of_lt_of_le u hs,Nat.lt_of_lt_of_le v hs,w⟩
  have r : Matching (Block s) := by
    intro i j d
    have a := (block_test _ _ _).mp d
    refine ⟨(block_test _ _ _).mpr (by omega),?_⟩
    intro k m
    have b := (block_test _ _ _).mp m
    change j=k
    omega
  have tail : ∀ k,s≤k → Full (Block s) k := by
    intro k hk j d
    have z := (block_test _ _ _).mp d
    omega
  refine ⟨valid,(character_law n _ valid).mpr ⟨r,?_⟩,?_⟩
  · intro i hi e
    change i<n at hi
    have lo : s≤i := by
      by_cases q : i<s
      · obtain ⟨j,d⟩ := partner hp q
        exact (e j d).elim
      · omega
    by_cases eq : i=s
    · exact ⟨s+1,show s+1<n by omega,show i≠s+1 by omega,tail _ (by omega)⟩
    · exact ⟨s,show s<n by omega,eq,tail _ (Nat.le_refl _)⟩
  · have price : ∀ k,k<n → Saved n (Block s) k=(if k<s then 1 else 0) := by
      intro k _
      split
      · next hk =>
          obtain ⟨j,d⟩ := partner hp hk
          exact row_value valid r d
      · next hk => exact empty_row n (tail _ (by omega))
    exact (total_congr price).trans ((prefix_count n s).trans (Nat.min_eq_left hs))

theorem spectrum_law : SpectrumLaw := by
  intro n s
  constructor
  · rintro ⟨m,h,c,e⟩
    change Savings n m=s at e
    rw [←e]
    exact limit_law n m h c
  · intro e
    exact ⟨Block s,build_law n s e⟩

theorem best_law : BestLaw := by
  intro n hn
  change 2≤n at hn
  constructor
  · apply (spectrum_law n _).mpr
    change Best n≤n ∧ Best n%2=0 ∧ Best n+1≠n
    by_cases q : n%2=0 <;> simp [Best,choose,sameN,parity,zero,subN,three,q] <;> omega
  · intro s e
    have z := (spectrum_law n _).mp e
    change s≤n ∧ s%2=0 ∧ s+1≠n at z
    change s≤Best n
    by_cases q : n%2=0 <;> simp [Best,choose,sameN,parity,zero,subN,three,q] <;> omega

theorem odd_law : OddLaw := by
  intro k
  have q : (k+k+3)%2≠0 := by omega
  simp [Best,choose,sameN,parity,zero,subN,three,addN,double,eqN,q]

private theorem wind (n i : Nat) :
    Turn n true i=(if i+1<n then i+1 else 0) ∧
    Turn n false i=(if i=0 then n-1 else i-1) := by
  by_cases z : i=0 <;> by_cases h : i+1<n <;>
    simp [Turn,choose,sameN,testLT,successor,zero,one,subN,z,h]

private theorem circle {n : Nat} (h : 3≤n) (b : Bool) (i : Nat) (hi : i<n) :
    Turn n b i<n ∧ i≠Turn n b i ∧ Turn n (notB b) (Turn n b i)=i ∧
    Turn n b (Turn n b i)≠i := by
  cases b <;> simp only [notB,Bool.not_false,Bool.not_true,(wind n _).1,(wind n _).2] <;>
    split <;> split <;> split <;> omega

private theorem around_test (n : Nat) (b : Bool) (i j : Nat) :
    Drop (Around n b) i j ↔ i<n ∧ j=Turn n b i := by
  by_cases e : j=Turn n b i <;> simp [Drop,Around,andB,testLT,sameN,eqB,lit,e]

theorem ring_law : RingLaw := by
  intro n b h
  constructor
  · intro i j d
    obtain ⟨a,rfl⟩ := (around_test _ _ _ _).mp d
    have t := circle h b _ a
    exact ⟨a,t.1,t.2.1⟩
  · intro i hi
    have uniq : ∀ j,Around n b i j=true → j=Turn n b i :=
      fun j d => ((around_test _ _ _ _).mp d).2
    exact (only_one (n:=n) uniq).trans (ite_eq_left
      ⟨(circle h b i hi).1,(around_test n b i _).mpr ⟨hi,rfl⟩⟩)

private theorem opposite (n : Nat) (b : Bool) (i j : Nat) (hj : j<n)
    (a : Turn n b i=j) (r : Turn n (notB b) j=i) (x y : Nat) :
    Absent (Around n b) i x y → Absent (Around n (notB b)) j x y := by
  have k : Drop (Around n (notB b)) j i := (around_test _ _ _ _).mpr ⟨hj,r.symm⟩
  rintro (⟨u,v⟩ | ⟨u,v⟩)
  · have yj := ((around_test _ _ _ _).mp v).2.trans a
    subst y;subst x
    exact Or.inr ⟨rfl,k⟩
  · have xj := ((around_test _ _ _ _).mp v).2.trans a
    subst x;subst y
    exact Or.inl ⟨rfl,k⟩

theorem hidden_law : HiddenLaw := by
  intro n b i h hi
  obtain ⟨hj,ne,e,_⟩ := circle h b i hi
  refine ⟨hj,ne,?_⟩
  intro x y
  have a : notB (notB b)=b := by cases b <;> rfl
  refine ⟨opposite n b _ _ hj rfl e _ _,?_⟩
  have f := opposite n (notB b) _ _ hi e (by rw [a]) x y
  rw [a] at f
  exact f

theorem visible_law : VisibleLaw := by
  intro n b i j h hi _ e
  by_cases ne : i=j
  · exact ne
  have u := hits ne e ((around_test n b i _).mpr ⟨hi,rfl⟩)
  have y := ((around_test _ _ _ _).mp u.2).2
  rw [←u.1] at y
  exact ((circle h b i hi).2.2.2 y.symm).elim

end Partner
