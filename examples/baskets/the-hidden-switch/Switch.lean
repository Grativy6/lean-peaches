import Calibration
namespace Switch
open RunNames Retired

abbrev Label := Nat → Nat
abbrev Table := Nat → Bool → Nat
def allTable (p : Table → Prop) := ∀ f,p f
def someTable (p : Table → Prop) := ∃ f,p f
def anyPos (p : Nat → Prop) := ∃ i,p i
def ever : Nat → Seen → Bool
  | 0,_ => false
  | n+1,w => ever n w || w n

def Covered : Nat → Nat → Label → Prop :=
fun n k c => both (Fits n k c)
  (allN (fun j => implies (ltN j k) (anyPos (fun i => both (ltN i n) (eqN (c i) j)))))

def Split : Nat → Label → Seen → Seen :=
fun n c w j => ever n (fun i => andB (sameN (c i) j) (w i))

def Room : Nat → Seen → Nat :=
fun k v => addN k (count k v)

def Size : Nat → Nat → Label → Seen → Nat :=
fun n k c w => Room k (Split n c w)

def Within : Nat → Nat → Table → Prop :=
fun n slots f => allN (fun i => implies (ltN i n)
  (allB (fun b => ltN (f i b) slots)))

def Changes : Nat → Seen → Table → Prop :=
fun n w f => allN (fun i => implies (ltN i n)
  (iffP (eqB (w i) lit) (neN (f i off) (f i lit))))

def Blind : Nat → Label → Table → Prop :=
fun n c f => allN (fun i => allN (fun j => allB (fun b => allB (fun d =>
  implies (ltN i n) (implies (ltN j n) (implies (eqN (f i b) (f j d)) (eqN (c i) (c j))))))))

def Codec : Nat → Label → Table → Prop :=
fun n c f => someMap (fun g => allN (fun i => implies (ltN i n)
    (allB (fun b => eqN (g (f i b)) (c i)))))

def Plan : Nat → Nat → Label → Seen → Prop :=
fun n slots c w => someTable (fun f => both (Within n slots f)
  (both (Changes n w f) (Blind n c f)))

def Mint : Nat → Label → Seen → Table :=
fun n c w i b => addN (Room (c i) (Split n c w)) (choose (andB (w i) b) one zero)

def SplitLaw : Prop :=
allN (fun n => allMap (fun c => allSeen (fun w => allN (fun j =>
  iffP (eqB (Split n c w j) lit) (anyPos (fun i =>
    both (ltN i n) (both (eqN (c i) j) (eqB (w i) lit))))))))

def ReadLaw : Prop :=
allN (fun n => allMap (fun c => allTable (fun f =>
  iffP (Codec n c f) (Blind n c f))))

def MintLaw : Prop :=
allN (fun n => allN (fun k => allMap (fun c => allSeen (fun w =>
  implies (Fits n k c) (both (Within n (Size n k c w) (Mint n c w))
    (both (Changes n w (Mint n c w)) (Blind n c (Mint n c w))))))))

def SymbolsLaw : Prop :=
allN (fun n => allN (fun k => allMap (fun c => allSeen (fun w => allN (fun slots =>
  implies (Covered n k c) (iffP (Plan n slots c w) (leN (Size n k c w) slots)))))))

theorem ever_iff (n : Nat) (w : Seen) : ever n w=true ↔ ∃ i,i<n ∧ w i=true := by
  induction n with
  | zero => simp [ever]
  | succ n ih =>
    rw [ever,Bool.or_eq_true_iff,ih]
    constructor
    · rintro (⟨i,l,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n,by omega,e⟩
    · rintro ⟨i,l,e⟩
      by_cases eq : i=n
      · subst i;exact Or.inr e
      · exact Or.inl ⟨i,by omega,e⟩

theorem split_law : SplitLaw := by
  intro n c w j
  simp only [iffP,Split,eqB,lit,ever_iff,anyPos,both,ltN,eqN,sameN,andB,Bool.and_eq_true_iff,decide_eq_true_eq]

-- Try the last position first. The inputs are the received mark and the public table.
def read (c : Label) (f : Table) (mark : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if f n false=mark ∨ f n true=mark then c n else read c f mark n

theorem read_law : ReadLaw := by
  intro n c f
  constructor
  · rintro ⟨g,h⟩ i j b d x y eq
    exact Eq.trans (Eq.symm (h i x b)) (Eq.trans (congrArg g eq) (h j y d))
  · intro ok
    refine ⟨fun v => read c f v n,?_⟩
    have works (m : Nat) (e : m≤n) (i : Nat) (l : i<m) (b : Bool) :
        read c f (f i b) m=c i := by
      induction m with
      | zero => omega
      | succ m ih =>
        rw [read]
        split
        · rename_i same
          rcases same with a|a
          · exact ok m i false b e (Nat.lt_of_lt_of_le l e) a
          · exact ok m i true b e (Nat.lt_of_lt_of_le l e) a
        · rename_i different
          apply ih (by omega)
          by_cases eq : i=m
          · subst i;cases b <;> simp at different
          · omega
    exact fun i l b => works n (Nat.le_refl _) i l b

theorem count_mono (v : Seen) (i j : Nat) (l : i≤j) : count i v ≤ count j v := by
  induction j with
  | zero => have e : i=0 := by omega
            rw [e];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];exact Nat.le_refl _
    · rw [count]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem room_mono {v : Seen} {i j : Nat} (h : i≤j) : Room i v ≤ Room j v :=
  Nat.add_le_add h (count_mono v i j h)

theorem minted (n : Nat) (c : Label) (w : Seen) (i : Nat) (l : i<n) (b : Bool) :
    Room (c i) (Split n c w) ≤ Mint n c w i b ∧
    Mint n c w i b < Room (c i + 1) (Split n c w) := by
  have active : w i=true → Split n c w (c i)=true :=
    fun h => (split_law n c w (c i)).mpr ⟨i,l,rfl,h⟩
  unfold Mint Room addN
  rw [count]
  cases e : w i
  · cases Split n c w (c i) <;> simp [choose,andB,zero] <;> omega
  · rw [active e];cases b <;> simp [choose,andB,zero,one] <;> omega

theorem mint_law : MintLaw := by
  intro n k c w h
  refine ⟨fun i l b => Nat.lt_of_lt_of_le (minted n c w i l b).2 (room_mono (h _ l)),?_,?_⟩
  · intro i _
    unfold iffP eqB neN Mint lit off addN
    cases w i <;> simp [andB,choose,zero,one]
  · intro i j b d hi hj same
    have x := minted n c w i hi b
    have y := minted n c w j hj d
    change Mint n c w i b=Mint n c w j d at same
    unfold eqN
    rcases Nat.lt_trichotomy (c i) (c j) with l|e|l
    · have lim : Room (c i+1) (Split n c w) ≤ Room (c j) (Split n c w) := room_mono l
      omega
    · exact e
    · have lim : Room (c j+1) (Split n c w) ≤ Room (c i) (Split n c w) := room_mono l
      omega
theorem tickets (k : Nat) (v : Seen) (x : Nat) (l : x<Room k v) :
    ∃ i, i<k ∧ ∃ b : Bool, (b=true → v i=true) ∧ x=Room i v+(if b then 1 else 0) := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ k ih =>
    by_cases prior : x<Room k v
    · obtain ⟨i,t,b,u,e⟩ := ih prior
      exact ⟨i,Nat.lt_succ_of_lt t,b,u,e⟩
    · by_cases e : x=Room k v
      · exact ⟨k,Nat.lt_succ_self _,false,by intro bad;contradiction,e⟩
      · refine ⟨k,Nat.lt_succ_self _,true,?_⟩
        unfold Room addN at *
        rw [count] at l
        cases hv : v k <;> simp [hv] at l ⊢ <;> omega

theorem symbols_law : SymbolsLaw := by
  intro n k c w slots covered
  constructor
  · rintro ⟨f,fit,turns,blind⟩
    let v := Split n c w
    have oneFor (i : Nat) (li : i<k) : ∃ z,z<n ∧ c z=i ∧ (v i=true → w z=true) := by
      cases e : v i
      · obtain ⟨z,l,h⟩ := covered.2 i li
        exact ⟨z,l,h,by intro bad;contradiction⟩
      · obtain ⟨z,l,h,y⟩ := (split_law n c w i).mp e
        exact ⟨z,l,h,fun _ => y⟩
    obtain ⟨rep,hrep⟩ := Parcel.select_each k
      (fun i z => z<n ∧ c z=i ∧ (v i=true → w z=true)) oneFor
    let links := fun x tag => ∃ i,i<k ∧ ∃ b : Bool,(b=true → v i=true) ∧
      x=Room i v+(if b then 1 else 0) ∧ tag=f (rep i) b
    have pick (x : Nat) (l : x<Room k v) : ∃ y,links x y := by
      obtain ⟨i,h,b,u,e⟩ := tickets k v x l
      exact ⟨_,i,h,b,u,e,rfl⟩
    obtain ⟨mark,good⟩ := Parcel.select_each (Room k v) links pick
    apply (capacity_law (Room k v) slots).mp
    refine ⟨mark,?_,(label_law _ _).mpr ?_⟩
    · intro x l
      obtain ⟨i,h,b,_,_,eq⟩ := good x l
      rw [eq];exact fit _ (hrep i h).1 b
    · intro x y hx hy eq
      obtain ⟨i,hi,b,bv,xb,ex⟩ := good x hx
      obtain ⟨j,hj,d,dv,yd,ey⟩ := good y hy
      have same : f (rep i) b=f (rep j) d := ex.symm.trans (Eq.trans eq ey)
      have ij : i=j := (hrep i hi).2.1.symm.trans
        (Eq.trans (blind _ _ b d (hrep i hi).1 (hrep j hj).1 same) (hrep j hj).2.1)
      subst j
      have diff (h : v i=true) : f (rep i) false≠f (rep i) true :=
        (turns _ (hrep i hi).1).mp ((hrep i hi).2.2 h)
      have bd : b=d := by
        cases b <;> cases d
        · rfl
        · exact (diff (dv rfl) same).elim
        · exact (diff (bv rfl) same.symm).elim
        · rfl
      subst d
      exact xb.trans yd.symm
  · intro room
    obtain ⟨fit,turns,blind⟩ := mint_law n k c w covered.1
    exact ⟨Mint n c w,fun i l b => Nat.lt_of_lt_of_le (fit i l b) room,turns,blind⟩
end Switch
