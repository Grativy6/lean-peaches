import Roof

/-! What a genuinely minimal row manifest discloses. The exception is the
    special singleton. Its bit says which office takes the lone unit. -/
namespace Fingerprint
open RunNames Retired CompleteTable Keep Roof

def someBit (p : Bool → Prop) := ∃ b,p b
def same (n : Nat) (x y : Seen) := sameView n x y=true
def rise (n : Nat) (f : Rule) (x : Seen) (i : Nat) :=
  decide (Height n f x < Height n f (flip x i))
def atIndex (i : Nat) : Seen := flip empty i
def face (x : Seen) (i j : Nat) := flip (flip x i) j
def mark (b : Bool) : Nat := if b then 1 else 0
def pickView (b : Bool) (x y : Seen) := if b then x else y
def pickBit (b x y : Bool) := if b then x else y

def Runner : Nat → Rule → Prop :=
fun n f => both (Allowed n f)
  (both (AtLeast n f n) (deny (AtLeast n f (successor n))))

def Ways : Nat → Rule → Seen → Nat → Nat → Prop :=
fun n f x i j => both (both (ltN i n) (ltN j n))
  (both (Higher n f x i) (Lower n f x j))

def Fan : Nat → Rule → Seen → Nat → Nat → Points :=
fun n f x i j k => pickView (sameN k i) x
  (pickView (rise n f x k) (face x k j) (face x i k))

def Slope : Nat → Rule → Nat → Bool → Prop :=
fun n f i b => both (ltN i n) (allN (fun j => implies (ltN j n)
  (eqB (rise n f empty j) (pickBit (sameN i j) b (notB b)))))

def Alternating : Nat → Bool → Rule :=
fun n b x => half (addN (count n x) (mark (notB b)))

def Policy : Nat → Nat → Bool → Rule :=
fun n i b => edited n (Alternating n b) (atIndex i) (mark b)

def Matches : Rule → Rule → Prop :=
fun a b => allSeen (fun x => eqN (a x) (b x))

def Footprint : Nat → Rule → Rule → Prop :=
fun n f g => allSeen (fun x => iffP (Spare n f x) (Spare n g x))

def FanLaw : Prop :=
allN (fun n => allRule (fun f => allSeen (fun x => allN (fun i => allN (fun j =>
  implies (Allowed n f) (implies (Ways n f x i j)
    (both (Distinct n n (Fan n f x i j))
      (allN (fun k => implies (ltN k n) (Bend n f (Fan n f x i j k)))))))))))

def RootLaw : Prop :=
allN (fun n => allRule (fun f => implies (leN two n)
  (implies (Runner n f) (Bend n f empty))))

def SlopeLaw : Prop :=
allN (fun n => allRule (fun f => implies (leN two n) (implies (Runner n f)
  (someN (fun i => someBit (fun b => Slope n f i b))))))

def FormLaw : Prop :=
allN (fun n => allRule (fun f => allN (fun i => allB (fun b =>
  implies (leN two n) (implies (Runner n f) (implies (Slope n f i b) (Matches f (Policy n i b))))))))

def BuildLaw : Prop :=
allN (fun n => allN (fun i => allB (fun b => implies (leN two n) (implies (ltN i n)
  (both (Runner n (Policy n i b)) (Slope n (Policy n i b) i b))))))

def TemplateLaw : Prop :=
allN (fun n => allB (fun b => both (Allowed n (Alternating n b))
  (allSeen (fun x => implies (different n x empty) (CanChange n (Alternating n b) x)))))

def StarLaw : Prop :=
allN (fun n => allN (fun i => allB (fun b => implies (leN two n) (implies (ltN i n)
  (allSeen (fun x => iffP (Spare n (Policy n i b) x) (eqN (Dist n x (atIndex i)) one)))))))

def IndexLaw : Prop :=
allN (fun n => allN (fun i => allN (fun j => allB (fun b => allB (fun c =>
  implies (leN three n) (implies (ltN i n) (implies (ltN j n)
    (iffP (Footprint n (Policy n i b) (Policy n j c)) (eqN i j)))))))))

def ReadLaw : Prop :=
allN (fun n => allN (fun i => allB (fun b => allB (fun c => allN (fun j =>
  implies (ltN i n) (implies (ltN j n)
    (iffP (eqN (Policy n i b (atIndex j)) (Policy n i c (atIndex j))) (eqB b c))))))))

def TwoLaw : Prop :=
both (Matches (Policy two zero lit) (Policy two one off))
     (Matches (Policy two zero off) (Policy two one lit))

def ExactLaw : Prop :=
allN (fun n => allRule (fun f => implies (leN two n)
  (iffP (Runner n f) (someN (fun i => someBit (fun b =>
    both (ltN i n) (Matches f (Policy n i b))))))))

def RevealLaw : Prop :=
allN (fun n => allRule (fun f => allRule (fun g => allN (fun j =>
  implies (leN three n) (implies (ltN j n)
    (implies (Runner n f) (implies (Runner n g)
      (implies (Footprint n f g)
        (implies (eqN (f (atIndex j)) (g (atIndex j))) (Matches f g))))))))))

private theorem dist_step (n : Nat) (x y : Seen) :
    Dist (n+1) x y = Dist n x y + (if x n = y n then 0 else 1) := by
  unfold Dist addN gap
  rw [count,count]
  cases x n <;> cases y n <;> simp <;> omega

private theorem point (n : Nat) (x y : Seen) :
    Dist n x y = 0 ↔ ∀ i,i<n → x i=y i := by
  induction n with
  | zero => exact ⟨fun _ _ k => (Nat.not_lt_zero _ k).elim,fun _ => rfl⟩
  | succ n ih =>
    rw [dist_step]
    constructor
    · intro e i h
      have k := ih.mp (by split at e <;> omega)
      by_cases z : i=n
      · subst i
        split at e
        · assumption
        · omega
      · exact k _ (by omega)
    · intro e
      rw [ih.mpr (fun i h => e _ (by omega)),e n (by omega)]
      simp

private theorem diff {n : Nat} {x y : Seen} : different n x y ↔ Dist n x y ≠ 0 := by
  change decide (Dist n x y=0)=false ↔ _
  simp

private theorem exact_point {n : Nat} {x y : Seen} :
    sameView n x y = true ↔ ∀ i,i<n → x i=y i := by
  change decide (Dist n x y=0)=true ↔ _
  rw [decide_eq_true_eq]
  exact point n x y

private theorem tick (x : Seen) (i : Nat) : Roof.flip x i i = !x i := by simp [Roof.flip]
private theorem miss (x : Seen) {i j : Nat} (h : j≠i) : Roof.flip x i j = x j := by simp [Roof.flip,h]

private theorem count_le (n : Nat) (x : Seen) : count n x≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count];split <;> omega

private theorem distance (n : Nat) (x y : Seen) : count n x + gap n y x = count n y + gap n x y := by
  unfold gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,count,count]
    cases u : x n <;> cases v : y n <;> simp [u,v] at * <;> omega

private theorem facts {n : Nat} {f : Rule} (ok : Allowed n f) (x y : Seen) :
    Height n f x ≤ Height n f y + Dist n x y ∧
    Height n f y ≤ Height n f x + Dist n x y ∧
    (Height n f x = Height n f y + Dist n x y ↔ f x = f y + gap n x y) ∧
    (Height n f y = Height n f x + Dist n x y ↔ f y = f x + gap n y x) := by
  have l := count_le n x
  have r := count_le n y
  have e := distance n x y
  have h := ((rule_law _ _).mp ok).2
  have u : f x ≤ f y + gap n x y := h x y
  have v : f y ≤ f x + gap n y x := h y x
  unfold Height Dist addN double subN
  omega

private theorem level {n : Nat} {f : Rule} (ok : Allowed n f) {x y : Seen}
    (e : ∀i,i<n → x i=y i) : Height n f x=Height n f y := by
  have z := (point _ _ _).mpr e
  have := facts ok x y
  omega

private theorem bent {n : Nat} {f : Rule} {x : Seen} (_ok : Allowed n f)
    (p : Bend n f x) : Spare n f x := by
  obtain ⟨i,j,⟨hi,hj⟩,up,down⟩ := p
  rintro ⟨g,h,ne,same⟩
  have away (k : Nat) (e : k<n) : Height n g (Roof.flip x k)=Height n f (Roof.flip x k) := by
    have w : different n x (Roof.flip x k) := by
      apply diff.mpr
      intro u
      have t := (point _ _ _).mp u k e
      rw [tick] at t
      cases r : x k <;> simp [r] at t
    unfold Height
    rw [show g (Roof.flip x k) = f (Roof.flip x k) from same _ w]
  have a := edge_law n g h x i hi
  have b := edge_law n g h x j hj
  rw [away i hi] at a
  rw [away j hj] at b
  unfold Higher ltN at up
  unfold Lower ltN at down
  unfold either eqN successor at a b
  have eq : Height n g x = Height n f x := by omega
  exact ne (by unfold Height addN subN double at eq;omega)

private theorem polarity {n : Nat} {f : Rule} (ok : Allowed n f)
    (x : Seen) (i : Nat) (b : i<n) : Higher n f x i ∨ Lower n f x i := by
  have e := edge_law n f ok x i b
  unfold either eqN successor at e
  unfold Higher Lower ltN
  omega


private theorem same_corner {n : Nat} {x y : Seen} (e : same n x y)
    (i : Nat) : same n (Roof.flip x i) (Roof.flip y i) := by
  apply exact_point.mpr
  intro k hk
  have h := exact_point.mp e k hk
  unfold Roof.flip
  rw [h]

private theorem transfer_bend {n : Nat} {x y : Seen} {f : Rule}
    (ok : Allowed n f) (e : same n x y) (b : Bend n f x) : Bend n f y := by
  obtain ⟨i,j,hi,u,v⟩ := b
  have atY := level ok (exact_point.mp e)
  have up := level ok (exact_point.mp (same_corner e i))
  have dn := level ok (exact_point.mp (same_corner e j))
  refine ⟨i,j,hi,?_,?_⟩
  · unfold Higher
    rw [←atY,←up]
    exact u
  · unfold Lower
    rw [←atY,←dn]
    exact v

private theorem fan_root {n : Nat} {f : Rule} {x : Seen} {i j : Nat} :
    Fan n f x i j i=x := by simp [Fan,pickView,sameN]

private theorem fan_left {n k i j : Nat} {f : Rule} {x : Seen}
    (ne : k≠i) (h : Higher n f x k) :
    Fan n f x i j k=face x k j := by
  change Height _ _ _ < Height _ _ _ at h
  simp [Fan,pickView,sameN,ne,rise,h]

private theorem fan_right {n k i j : Nat} {f : Rule} {x : Seen}
    (ne : k≠i) (h : Lower n f x k) :
    Fan n f x i j k=face x i k := by
  change Height _ _ _ < Height _ _ _ at h
  simp [Fan,pickView,sameN,ne,rise,Nat.not_lt.mpr (Nat.le_of_lt h)]

private theorem fan_pivot {n i j k : Nat} {x : Seen} {f : Rule} (ok : Allowed n f)
    (w : Ways n f x i j) (hk : k<n) (ne : k≠i) :
    Fan n f x i j k k ≠ x k ∧
      (∀ l, l≠k → l≠i → l≠j → Fan n f x i j k l=x l) ∧
      (Fan n f x i j k i ≠ x i ∨ Fan n f x i j k j ≠ x j) := by
  obtain ⟨⟨_,_⟩,up,down⟩ := w
  rcases polarity ok x k hk with h|h
  · have e : k ≠ j := by intro t;subst k;exact Nat.lt_asymm h down
    rw [fan_left ne h]
    unfold face
    exact ⟨by simp [Roof.flip,e], fun l a _ b => by simp [Roof.flip,a,b],
      .inr (by simp [Roof.flip,Ne.symm e])⟩
  · rw [fan_right ne h]
    unfold face
    exact ⟨by simp [Roof.flip,ne], fun l a b _ => by simp [Roof.flip,a,b],
      .inl (by simp [Roof.flip,Ne.symm ne])⟩

theorem fan_law : FanLaw := by
  intro n f x i j ok w
  have hi := w.1.1
  have hj := w.1.2
  have up := w.2.1
  have down := w.2.2
  constructor
  · intro k l hk hl e
    have atBit := exact_point.mp e
    by_cases eq : k=l
    · exact eq
    have ki : k≠i := by
      intro t
      subst k
      have u := atBit l hl
      rw [fan_root] at u
      exact (fan_pivot ok w hl (Ne.symm eq)).1 u.symm
    have li : l≠i := by
      intro t
      subst l
      have u := atBit k hk
      rw [fan_root] at u
      exact (fan_pivot ok w hk eq).1 u
    by_cases kj : k=j
    · have u := atBit l hl
      rw [(fan_pivot ok w hk ki).2.1 l (Ne.symm eq) li (by omega)] at u
      exact ((fan_pivot ok w hl li).1 u.symm).elim
    · have u := atBit k hk
      rw [(fan_pivot ok w hl li).2.1 k eq ki kj] at u
      exact ((fan_pivot ok w hk ki).1 u).elim
  · intro k hk
    by_cases eq : k=i
    · subst k
      rw [fan_root]
      exact ⟨i,j,w⟩
    rcases polarity ok x k hk with h|h
    · rw [fan_left eq h]
      exact (square_law n f ok x k j hk hj h down).2
    · rw [fan_right eq h]
      exact (square_law n f ok x i k hi hk up h).2

private theorem exhaust {n i j : Nat} {f : Rule} {x y : Seen} (r : Runner n f)
    (w : Ways n f x i j) (s : Spare n f y) :
    ∃k, k<n ∧ same n (Fan n f x i j k) y := by
  obtain ⟨dis,b⟩ := fan_law _ _ _ _ _ r.1 w
  let z := fun k => if k<n then Fan n f x i j k else y
  apply Classical.byContradiction
  intro no
  apply r.2.2
  refine ⟨z,?_,?_⟩
  · intro a c ha hc e
    unfold ltN successor at ha hc
    change sameView n (z a) (z c)=true at e
    unfold z at e
    split at e <;> split at e
    · exact dis _ _ (by assumption) (by assumption) e
    · exact (no ⟨a,by assumption,e⟩).elim
    · exact (no ⟨c,by assumption,exact_point.mpr (fun k hk => (exact_point.mp e k hk).symm)⟩).elim
    · unfold eqN; omega
  · intro k _
    unfold z
    split
    · exact bent r.1 (b _ (by assumption))
    · exact s

private theorem start {n : Nat} {f : Rule} (hn : 2≤n) (r : Runner n f) :
    ∃ x, Bend n f x := by
  obtain ⟨c,d,s⟩ := r.2.1
  have pos : 0<n := by omega
  have q : 1<n := hn
  by_cases h : different n (c 0) empty
  · exact ⟨_,(turn_law _ _ r.1 _ h).mp (s 0 pos)⟩
  · have u : different n (c 1) empty := by
      by_cases b : different n (c 1) empty
      · exact b
      exfalso
      apply Nat.zero_ne_one
      apply d 0 1 pos q
      apply exact_point.mpr
      have e : sameView n (c 0) empty=true := by unfold different at h;cases t : sameView n (c 0) empty <;> first | rfl | exact (h t).elim
      have g : sameView n (c 1) empty=true := by unfold different at b;cases t : sameView n (c 1) empty <;> first | rfl | exact (b t).elim
      exact fun k hk => (exact_point.mp e k hk).trans (exact_point.mp g k hk).symm
    exact ⟨_,(turn_law _ _ r.1 _ u).mp (s 1 q)⟩

theorem root_law : RootLaw := by
  intro n f hn r
  obtain ⟨x,i,j,w⟩ := start hn r
  obtain ⟨k,hk,e⟩ := exhaust r w (blank_law _ _ r.1)
  exact transfer_bend r.1 e ((fan_law n f x i j r.1 w).2 k hk)

private theorem signed {n : Nat} {f : Rule} (h : Allowed n f) (x : Seen)
    (i : Nat) (hi : i<n) : (rise n f x i=true ↔ Higher n f x i) ∧
    (rise n f x i=false ↔ Lower n f x i) := by
  unfold rise Higher Lower ltN
  have e := edge_law n f h x i hi
  unfold either eqN successor at e
  exact ⟨⟨of_decide_eq_true,decide_eq_true⟩,
    ⟨fun u => by have := of_decide_eq_false u;omega,fun v => decide_eq_false (by omega)⟩⟩

private theorem meets {n i j : Nat} {f : Rule} {y : Seen} (r : Runner n f)
    (w : Ways n f empty i j) (s : Spare n f y) (ne : different n y empty) :
    y i=true ∨ y j=true := by
  obtain ⟨k,b,h⟩ := exhaust r w s
  have a := exact_point.mp h
  have e : k≠i := by
    intro t
    subst k
    rw [fan_root] at h
    have u := exact_point.mp h
    exact diff.mp ne ((point _ _ _).mpr (fun l hl => (u l hl).symm))
  have u := a i w.1.1
  have v := a j w.1.2
  rcases (fan_pivot r.1 w b e).2.2 with g|g
  · left
    rw [←u]
    exact (show ∀ t : Bool, t ≠ false → t=true from fun t h => by cases t <;> simp_all) _ g
  · right
    rw [←v]
    exact (show ∀ t : Bool, t ≠ false → t=true from fun t h => by cases t <;> simp_all) _ g

private theorem crossed {n i j k l : Nat} {f : Rule} (r : Runner n f)
    (a : Ways n f empty i j) (b : Ways n f empty k l) : i=k ∨ j=l := by
  have c : k≠l := by intro t;subst k;exact Nat.lt_asymm b.2.1 b.2.2
  have h := (square_law _ _ r.1 empty k l b.1.1 b.1.2 b.2.1 b.2.2).2
  have t : different n (face empty k l) empty := by
    apply diff.mpr
    intro e
    have eq := (point _ _ _).mp e k b.1.1
    simp [face,Roof.flip,c,empty] at eq
  have ik : i≠l := by intro e;subst i;exact Nat.lt_asymm a.2.1 b.2.2
  have jl : j≠k := by intro e;subst j;exact Nat.lt_asymm b.2.1 a.2.2
  by_cases h1 : i=k
  · exact .inl h1
  by_cases h2 : j=l
  · exact .inr h2
  have both := meets r a (bent r.1 h) t
  simp [Roof.flip,h1,h2,ik,jl,empty] at both

theorem slope_law : SlopeLaw := by
  intro n f hn r
  obtain ⟨i,j,w⟩ := root_law n f hn r
  have a : Ways n f empty i j := w
  have si := (signed r.1 empty i a.1.1).1.mpr a.2.1
  have sj := (signed r.1 empty j a.1.2).2.mpr a.2.2
  by_cases u : ∀ k,k<n → Higher n f empty k → i=k
  · refine ⟨i,true,a.1.1,?_⟩
    intro k hk
    by_cases t : i=k
    · subst k
      simpa [eqB,pickBit,sameN] using si
    · have v := (polarity r.1 empty k hk).resolve_left (fun e => t (u _ hk e))
      simpa [eqB,pickBit,sameN,t,notB] using (signed r.1 empty k hk).2.mpr v
  · have counter : ∃ k, k<n ∧ Higher n f empty k ∧ i≠k := by
      apply Classical.byContradiction
      intro none
      apply u
      intro k hk e
      exact Classical.byContradiction (fun t => none ⟨k,hk,e,t⟩)
    obtain ⟨k,hk,h,g⟩ := counter
    refine ⟨j,false,a.1.2,?_⟩
    intro l hl
    by_cases t : j=l
    · subst l
      simpa [eqB,pickBit,sameN] using sj
    · have v := (polarity r.1 empty l hl).resolve_right (fun low =>
        t ((crossed r a (show Ways n f empty k l from ⟨⟨hk,hl⟩,h,low⟩)).resolve_left g))
      simpa [eqB,pickBit,sameN,t,notB] using (signed r.1 empty l hl).1.mpr v

private theorem unequal_slopes {n i u v : Nat} {f : Rule} {b : Bool} (r : Runner n f)
    (s : Slope n f i b) (p : Ways n f empty u v) : i=u ∨ i=v := by
  by_cases l : i=u
  · exact .inl l
  by_cases m : i=v
  · exact .inr m
  have hu : rise n f empty u=true := (signed r.1 _ _ p.1.1).1.mpr p.2.1
  have hv : rise n f empty v=false := (signed r.1 _ _ p.1.2).2.mpr p.2.2
  have h := s.2 u p.1.1
  have k := s.2 v p.1.2
  simp [eqB,pickBit,sameN,l,m,hu,hv,notB] at h k
  simp_all

private theorem outside {n i : Nat} {f : Rule} {b : Bool} (r : Runner n f)
    (s : Slope n f i b) (root : Bend n f empty) (x : Seen) (d : different n x empty)
    (p : x i=false) : ¬Bend n f x := by
  intro h
  obtain ⟨u,v,w⟩ := root
  have a : Ways n f empty u v := w
  obtain ⟨k,bk,e⟩ := exhaust r a (bent r.1 h)
  by_cases z : k=u
  · subst k
    rw [fan_root] at e
    have t := (point n x empty).mpr (fun j hj => (exact_point.mp e _ hj).symm)
    exact diff.mp d t
  have xi := (exact_point.mp e _ s.1).trans p
  have ban (u v : Nat) (c : Ways n f empty u v) (zero : face empty u v i=false) : False := by
    have ne : u≠v := by intro m;subst u;exact Nat.lt_asymm c.2.1 c.2.2
    rcases unequal_slopes r s c with l|l
    · subst i
      simp [face,Roof.flip,empty,ne] at zero
    · subst i
      simp [face,Roof.flip,empty,Ne.symm ne] at zero
  rcases polarity r.1 empty k bk with up|dn
  · rw [fan_left z up] at xi
    exact ban k v ⟨⟨bk,a.1.2⟩,up,a.2.2⟩ xi
  · rw [fan_right z dn] at xi
    exact ban u k ⟨⟨a.1.1,bk⟩,a.2.1,dn⟩ xi

private theorem flat {n : Nat} {f : Rule} (h : Allowed n f) (x : Seen) (p : ¬Bend n f x)
    (j k : Nat) (hj : j<n) (hk : k<n) :
    Height n f (Roof.flip x j) = Height n f (Roof.flip x k) := by
  have a := edge_law _ _ h x j hj
  have c := edge_law _ _ h x k hk
  unfold either eqN successor at a c
  rcases polarity h x j hj with u|u <;> rcases polarity h x k hk with v|v
  · unfold Higher ltN at u v
    omega
  · exact (p ⟨j,k,⟨hj,hk⟩,u,v⟩).elim
  · exact (p ⟨k,j,⟨hk,hj⟩,v,u⟩).elim
  · unfold Lower ltN at u v
    omega

private theorem removed (x : Seen) (n i : Nat) (hi : i<n) (v : x i=true) :
    count n x=count n (Roof.flip x i)+1 := by
  have h (m : Nat) (b : m≤i) : count m x=count m (Roof.flip x i) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [count,count,miss _ (by omega),ih (by omega)]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count,count]
    by_cases p : i=n
    · subst n
      rw [tick,v,h i (Nat.le_refl _)]
      simp
    · rw [miss _ (by omega),ih (by omega)]
      omega

private theorem without {n : Nat} {x : Seen} (d : different n x empty) :
    ∃i, i<n ∧ x i=true := by
  apply Classical.byContradiction
  intro no
  apply (diff.mp d)
  apply (point _ _ _).mpr
  intro i h
  cases u : x i <;> first | rfl | exact (no ⟨i,h,u⟩).elim

private theorem root_length (n : Nat) : count n empty=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,ih];rfl

private theorem unit_length {n i : Nat} (hi : i<n) : count n (atIndex i)=1 := by
  have h := removed (atIndex i) n i hi (by simp [atIndex,tick,empty])
  have s : Roof.flip (atIndex i) i=empty := by
    funext k
    by_cases g : k=i <;> simp [atIndex,Roof.flip,g,empty]
  rw [s,root_length] at h
  exact h

private theorem base_height {n : Nat} {f : Rule} (a : Allowed n f) : Height n f empty=n := by
  have e : f empty=0 := ((rule_law _ _).mp a).1
  simp [Height,addN,double,subN,e,root_length]

private theorem grant_bit {n : Nat} {f : Rule} (ok : Allowed n f) (j : Nat) (hj : j<n) :
    f (atIndex j) = mark (rise n f empty j) := by
  have h := edge_law _ _ ok empty j hj
  unfold either eqN successor at h
  rw [base_height ok] at h
  change f _ = mark (decide (Height n f empty < Height n f (atIndex j)))
  rw [base_height ok]
  change Height n f (atIndex j) = n+1 ∨ n=Height n f (atIndex j)+1 at h
  unfold Height addN double subN at h ⊢
  rw [unit_length hj] at h ⊢
  unfold mark
  split
  · next hi => have := of_decide_eq_true hi; omega
  · next hi => have a := Nat.le_of_not_gt (fun t => hi (decide_eq_true t));omega

private theorem single_iff {i j n : Nat} (hi : i<n) :
    same n (atIndex i) (atIndex j) ↔ i=j := by
  constructor
  · intro e
    by_cases t : i=j
    · exact t
    have := exact_point.mp e i hi
    simp [atIndex,Roof.flip,empty,t] at this
  · rintro rfl
    exact exact_point.mpr (fun _ _ => rfl)

private theorem leaf_value {n i j : Nat} (b : Bool) (hi : i<n) (hj : j<n) :
    Policy n i b (atIndex j)=mark (pickBit (sameN i j) b (notB b)) := by
  by_cases eq : i=j
  · have c := (single_iff hi).mpr eq
    unfold same at c
    unfold Policy edited
    rw [c]; simp [sameN,eq,pickBit]
  · have w : sameView n (atIndex i) (atIndex j)=false := by
      cases z : sameView n (atIndex i) (atIndex j)
      · rfl
      · exact (eq ((single_iff hi).mp z)).elim
    cases b <;>
      simp [Policy,edited,Alternating,sameN,notB,addN,half,pickBit,eq,w,unit_length hj,mark]

private theorem same_total {n : Nat} {x y : Seen} (q : same n x y) :
    count n x=count n y := by
  have e := exact_point.mp q
  clear q
  induction n with
  | zero => rfl
  | succ k ih => rw [count,count,e k (by omega),ih (fun j l => e j (by omega))]

private theorem nonunit {n i : Nat} {x : Seen} (hi : i<n) (e : x i=false) :
    sameView n (atIndex i) x=false := by
  cases m : sameView n (atIndex i) x
  · rfl
  · have := exact_point.mp m i hi
    simp [atIndex,Roof.flip,e,empty] at this

private theorem unit_changed {n i : Nat} {x : Seen} (hi : i<n) (hx : count n x≠1) :
    sameView n (atIndex i) x=false := by
  cases m : sameView n (atIndex i) x
  · rfl
  · exact (hx ((same_total m).symm.trans (unit_length hi))).elim

private theorem form {n i : Nat} {f : Rule} {b : Bool} (r : Runner n f)
    (s : Slope n f i b) (root : Bend n f empty) (m : Nat)
    (x : Seen) (bound : count n x<m) : f x=Policy n i b x := by
  have hi : i<n := s.1
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    cases e : sameView n x empty
    case true =>
      have u := level r.1 (exact_point.mp e)
      rw [base_height r.1] at u
      have a : count n x=0 := (same_total e).trans (root_length _)
      have w := unit_changed hi (show count n x≠1 by omega)
      unfold Height addN subN double at u
      unfold Policy edited
      rw [w]
      simp only [Bool.false_eq_true,ite_false,Alternating,addN,half,a]
      cases b <;> simp [mark,notB] <;> omega
    case false =>
      have choose : ∃ j,j<n ∧ x j=true ∧ Roof.flip x j i=false := by
        cases g : x i
        · obtain ⟨j,hj,v⟩ := without (show different n x empty from e)
          have t : i≠j := by intro t;subst j;rw [g] at v;cases v
          exact ⟨j,hj,v,by rw [miss _ t,g]⟩
        · exact ⟨i,hi,g,by rw [tick,g];rfl⟩
      obtain ⟨j,hj,on,remove⟩ := choose
      let y := Roof.flip x j
      have a : count n x=count n y+1 := removed x n j hj on
      cases v : sameView n y empty
      case true =>
        have sub : same n x (atIndex j) := by
          apply exact_point.mpr
          intro k hk
          have w := exact_point.mp v k hk
          by_cases t : k=j
          · subst k
            simp [atIndex,Roof.flip,empty,on]
          · unfold y at w
            rw [miss _ t] at w
            exact w.trans (miss _ t).symm
        have xj : f x=f (atIndex j) := by
          have h := level r.1 (exact_point.mp sub)
          have l := same_total sub
          unfold Height addN subN double at h
          omega
        have t : sameView n (atIndex i) x=sameView n (atIndex i) (atIndex j) := by
          have eq : ∀u, u<n → x u=atIndex j u := exact_point.mp sub
          cases z : sameView n (atIndex i) x <;> cases h : sameView n (atIndex i) (atIndex j)
          · rfl
          · have bad := exact_point.mpr (show ∀u,u<n → atIndex i u=x u from
              fun u l => (exact_point.mp h u l).trans (eq u l).symm)
            rw [bad] at z;cases z
          · have bad := exact_point.mpr (show ∀u,u<n → atIndex i u=atIndex j u from
              fun u l => (exact_point.mp z u l).trans (eq u l))
            rw [bad] at h;cases h
          · rfl
        have rule : Policy n i b x=Policy n i b (atIndex j) := by
          unfold Policy edited Alternating
          rw [t,same_total sub]
        rw [rule,xj,grant_bit r.1 j hj,leaf_value b hi hj,show rise n f empty j=_ from s.2 j hj]
      case false =>
        obtain ⟨k,hk,u⟩ := without (show different n y empty from v)
        let z := Roof.flip y k
        have step : count n y=count n z+1 := removed y n k hk u
        have w : ¬Bend n f y := outside r s root y v remove
        have c : Height n f x=Height n f z := by
          have l := flat r.1 y w j k hj hk
          have eq : Roof.flip y j=x := by
            funext t
            by_cases g : t=j <;> simp [y,Roof.flip,g]
          rw [eq] at l
          exact l
        have v1 : f z=Policy n i b z := ih z (by omega)
        have n1 := count_le n x
        have n2 := count_le n z
        have u1 : sameView n (atIndex i) x=false := unit_changed hi (by omega)
        have u2 : sameView n (atIndex i) z=false := by
          apply nonunit hi
          have t : i≠k := by intro t;subst k;change y i=false at remove;rw [remove] at u;cases u
          exact (miss y t).trans remove
        unfold Height addN subN double at c
        unfold Policy edited at v1 ⊢
        rw [u1];rw [u2] at v1
        simp only [Bool.false_eq_true,ite_false,Alternating,addN,half] at v1 ⊢
        omega

theorem form_law : FormLaw := by
  intro n f i b hn r s x
  exact form r s (root_law _ _ hn r) _ x (Nat.lt_succ_self _)

private theorem baseline (n : Nat) (b : Bool) : Allowed n (Alternating n b) := by
  apply (rule_law _ _).mpr
  constructor
  · cases b <;> simp [Alternating,addN,half,mark,notB,root_length,zero,eqN]
  · intro x y
    have := distance n x y
    unfold Alternating leN addN half
    omega

private theorem template_band (n : Nat) (b : Bool) (x : Seen) :
    Height n (Alternating n b) x ≤ n+mark (notB b) ∧
    n+mark (notB b) ≤ Height n (Alternating n b) x+1 := by
  have := count_le n x
  unfold Height subN double Alternating addN half
  omega

private theorem no_both {n : Nat} {x : Seen} {f : Rule} (v : Nat)
    (u : ∀ i,i<n → Height n f (Roof.flip x i) ≤ v ∧ v ≤ Height n f (Roof.flip x i)+1) :
    ¬Bend n f x := by
  rintro ⟨k,l,⟨hk,hl⟩,up,dn⟩
  have a := u k hk
  have b := u l hl
  unfold Higher ltN at up
  unfold Lower ltN at dn
  omega

theorem template_law : TemplateLaw := by
  intro n b
  refine ⟨baseline n b,?_⟩
  intro x e
  apply Classical.byContradiction
  intro h
  exact no_both _ (fun _ _ => template_band n b _) ((turn_law _ _ (baseline n b) x e).mp h)

private theorem ready {n i : Nat} (b : Bool) (hi : i<n) : Allowed n (Policy n i b) := by
  apply (rule_law _ _).mpr
  constructor
  · unfold Policy edited
    rw [nonunit hi rfl]
    exact ((rule_law _ _).mp (baseline n b)).1
  · intro x y
    have d := distance n x y
    have bx : mark b ≤ 1 := by cases b <;> decide
    have by' : mark (notB b) ≤ 1 := by cases b <;> decide
    have eq : gap n x y=0 → count n x=count n y →
        sameView n (atIndex i) x=sameView n (atIndex i) y := by
      intro k l
      have p : same n x y := by
        unfold same
        exact decide_eq_true (show gap n x y+gap n y x=0 by omega)
      have q := exact_point.mp p
      cases t : sameView n (atIndex i) x <;> cases s : sameView n (atIndex i) y
      · rfl
      · have z := exact_point.mpr (show ∀j,j<n → atIndex i j=x j from
          fun j h => (exact_point.mp s _ h).trans (q j h).symm)
        rw [z] at t
        cases t
      · have z := exact_point.mpr (show ∀j,j<n → atIndex i j=y j from
          fun j h => (exact_point.mp t _ h).trans (q j h))
        rw [z] at s
        cases s
      · rfl
    unfold Policy edited leN addN
    cases e : sameView n (atIndex i) x <;> cases g : sameView n (atIndex i) y
    · exact ((rule_law _ _).mp (baseline n b)).2 x y
    · have hy := (same_total g).symm.trans (unit_length hi)
      change Alternating n b x ≤ mark b + gap n x y
      unfold Alternating addN half
      have z : gap n x y ≠ 0 ∨ count n x ≠ count n y := by
        by_cases l : gap n x y=0
        · exact .inr (fun h => by have m := eq l h;rw [e,g] at m;cases m)
        · exact .inl l
      omega
    · have hx := (same_total e).symm.trans (unit_length hi)
      change mark b ≤ Alternating n b y + gap n x y
      unfold Alternating addN half
      have z : gap n x y ≠ 0 ∨ count n x ≠ count n y := by
        by_cases l : gap n x y=0
        · exact .inr (fun h => by have m := eq l h;rw [e,g] at m;cases m)
        · exact .inl l
      omega
    · exact Nat.le_add_right _ _

private theorem sloped {n i : Nat} (b : Bool) (hi : i<n) :
    Slope n (Policy n i b) i b := by
  refine ⟨hi,?_⟩
  intro j hj
  have e := (grant_bit (ready b hi) j hj).symm.trans (leaf_value b hi hj)
  apply (show ∀c d, mark c=mark d → c=d from by
    intros c d;cases c <;> cases d <;> first | (intro;rfl) | (intro h;cases h))
  exact e

private theorem root_bends {n i : Nat} {b : Bool} {a : Rule} (hn : 2≤n)
    (ok : Allowed n a) (s : Slope n a i b) : Bend n a empty := by
  have hi : i<n := s.1
  obtain ⟨j,hj,ne⟩ : ∃ j,j<n ∧ i≠j := by
    by_cases p : i=0
    · exact ⟨1,hn,by omega⟩
    · exact ⟨0,by omega,p⟩
  have p := s.2 i hi
  have q := s.2 j hj
  simp only [eqB,pickBit,sameN,ne,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false] at p q
  cases b
  · exact ⟨j,i,⟨hj,hi⟩,(signed ok _ _ hj).1.mp q,(signed ok _ _ hi).2.mp p⟩
  · exact ⟨i,j,⟨hi,hj⟩,(signed ok _ _ hi).1.mp p,(signed ok _ _ hj).2.mp q⟩

private theorem one_step (n : Nat) (x y : Seen) (i : Nat) (h : i<n) (d : x i≠y i) :
    Dist n x y = Dist n (Roof.flip x i) y + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dist_step,dist_step]
    by_cases e : i=n
    · subst i
      have same : Dist n (Roof.flip x n) y=Dist n x y := by
        clear h d ih
        have aux (m : Nat) (l : m≤n) : Dist m (Roof.flip x n) y=Dist m x y := by
          induction m with
          | zero => rfl
          | succ m t => rw [dist_step,dist_step,miss _ (by omega),t (by omega)]
        exact aux n (Nat.le_refl _)
      have t : Roof.flip x n n=y n := by rw [tick];cases a : x n <;> cases b : y n <;> first | rfl | (rw [a,b] at d;contradiction)
      simp [t,same,d]
    · rw [miss _ (show n≠i by omega),ih (by omega)]
      omega

private theorem along (n : Nat) (x : Seen) (i : Nat) (h : i<n) :
    Dist n (Roof.flip x i) x = 1 := by
  have e := one_step n (Roof.flip x i) x i h (by rw [tick];cases x i <;> decide)
  have w : Roof.flip (Roof.flip x i) i=x := by funext k;by_cases t : k=i <;> simp [Roof.flip,t]
  rw [w,show Dist n x x=0 from (point _ _ _).mpr (fun _ _ => rfl)] at e
  exact e


private theorem lower_star {n i : Nat} (hn : 2≤n) (hi : i<n) (b : Bool) (j : Nat) (hj : j<n) :
    Bend n (Policy n i b) (Roof.flip (atIndex i) j) := by
  have ok := ready b hi
  have s := sloped b hi
  by_cases p : i=j
  · subst j
    have u : Roof.flip (atIndex i) i=empty := by
      funext k
      by_cases t : k=i <;> simp [atIndex,Roof.flip,t,empty]
    rw [u]
    exact root_bends hn ok s
  have a := s.2 i hi
  have d := s.2 j hj
  simp [eqB,pickBit,sameN,p] at a d
  cases b
  · have u := (square_law _ _ ok empty j i hj hi ((signed ok _ _ hj).1.mp d)
        ((signed ok _ _ hi).2.mp a)).2
    have e : Roof.flip (Roof.flip empty j) i = Roof.flip (atIndex i) j := by
      funext k
      unfold atIndex Roof.flip
      split <;> split <;> rfl
    rw [e] at u
    exact u
  · exact (square_law _ _ ok empty i j hi hj ((signed ok _ _ hi).1.mp a)
        ((signed ok _ _ hj).2.mp d)).2

private theorem star_cover {n i : Nat} (hi : i<n) (b : Bool) (x : Seen)
    (e : Spare n (Policy n i b) x) : ∃j, j<n ∧ same n x (Roof.flip (atIndex i) j) := by
  cases u : sameView n x empty
  case true =>
    refine ⟨i,hi,exact_point.mpr ?_⟩
    intro k hk
    rw [exact_point.mp u k hk]
    by_cases p : k=i <;> simp [atIndex,Roof.flip,p,empty]
  case false =>
    have bend := (turn_law _ _ (ready b hi) _ u).mp e
    apply Classical.byContradiction
    intro no
    apply no_both (n+mark (notB b)) _ bend
    intro j hj
    have wrong : sameView n (atIndex i) (Roof.flip x j)=false := by
      cases p : sameView n (atIndex i) (Roof.flip x j)
      · rfl
      · apply False.elim
        apply no
        refine ⟨j,hj,exact_point.mpr ?_⟩
        intro k hk
        have c := exact_point.mp p k hk
        by_cases t : k=j
        · subst k
          rw [tick,c,tick,Bool.not_not]
        · rw [miss _ t,c,miss _ t]
    have h : Height n (Policy n i b) (Roof.flip x j) =
        Height n (Alternating n b) (Roof.flip x j) := by simp [Height,Policy,edited,wrong]
    rw [h]
    exact template_band _ _ _

theorem build_law : BuildLaw := by
  intro n i b hn hi
  have ok := ready b hi
  have s := sloped b hi
  obtain ⟨u,v,d⟩ := root_bends hn ok s
  obtain ⟨apart,turn⟩ := fan_law _ _ empty u v ok d
  refine ⟨⟨ok,⟨_,apart,fun k hk => bent ok (turn k hk)⟩,?_⟩,s⟩
  rintro ⟨w,dis,omitted⟩
  let r := fun k => if h : k<successor n then
    Classical.choose (star_cover hi b _ (omitted k h)) else 0
  have spec (k : Nat) (h : k<successor n) :
      r k<n ∧ same n (w k) (Roof.flip (atIndex i) (r k)) := by
    unfold r
    rw [dite_eq_left h]
    exact Classical.choose_spec (star_cover hi b _ (omitted k h))
  have inj : Separate (successor n) r := by
    intro j k a v e
    apply dis j k a v
    apply exact_point.mpr
    intro l y
    have eq := (spec j a).2
    rw [show r j=r k from e] at eq
    exact (exact_point.mp eq _ y).trans (exact_point.mp (spec k v).2 _ y).symm
  exact Nat.not_succ_le_self n ((capacity_law _ _).mp
    ⟨r,fun k h => (spec k h).1,(label_law _ _).mpr inj⟩)

private theorem span {n : Nat} {x y : Seen} (d : Dist n x y=1) :
    ∃ j, j<n ∧ same n x (Roof.flip y j) := by
  have e : ∃ j, j<n ∧ x j≠y j := by
    apply Classical.byContradiction
    intro no
    have q := (point n x y).mpr (fun j h =>
      Classical.byContradiction (fun m => no ⟨j,h,m⟩))
    omega
  obtain ⟨j,h,k⟩ := e
  have a := one_step _ _ _ _ h k
  have t := same_corner (show same n (Roof.flip x j) y from
    exact_point.mpr ((point _ _ _).mp (by omega))) j
  have u : Roof.flip (Roof.flip x j) j=x := by funext l;by_cases m : l=j <;> simp [Roof.flip,m]
  rw [u] at t
  exact ⟨j,h,t⟩

theorem star_law : StarLaw := by
  intro n i b hn hi x
  constructor
  · intro p
    obtain ⟨j,h,e⟩ := star_cover hi b x p
    have t := exact_point.mp e
    have q : Dist n x (atIndex i)=Dist n (Roof.flip (atIndex i) j) (atIndex i) := by
      clear p e
      have aux (k : Nat) (l : k≤n) :
          Dist k x (atIndex i)=Dist k (Roof.flip (atIndex i) j) (atIndex i) := by
        induction k with
        | zero => rfl
        | succ k ih => rw [dist_step,dist_step,ih (by omega),t _ (by omega)]
      exact aux n (Nat.le_refl _)
    exact q.trans (along _ _ j h)
  · intro d
    obtain ⟨j,h,e⟩ := span d
    have u : same n (Roof.flip (atIndex i) j) x :=
      exact_point.mpr (fun t w => (exact_point.mp e t w).symm)
    exact bent (ready b hi) (transfer_bend (ready b hi) u (lower_star hn hi b j h))

theorem index_law : IndexLaw := by
  intro n i j b c hn hi hj
  constructor
  · intro e
    by_cases neq : i=j
    · exact neq
    obtain ⟨k,hk,ki,kj⟩ : ∃k,k<n ∧ k≠i ∧ k≠j := by
      change 3≤n at hn
      by_cases p : 0≠i ∧ 0≠j
      · exact ⟨0,by omega,p⟩
      by_cases q : 1≠i ∧ 1≠j
      · exact ⟨1,by omega,q⟩
      exact ⟨2,by omega,by omega,by omega⟩
    have w : 2≤n := Nat.le_trans (show 2≤3 by decide) hn
    let x := Roof.flip (atIndex i) k
    have s : Spare n (Policy n i b) x := bent (ready b hi) (lower_star w hi b k hk)
    obtain ⟨l,_,m⟩ := star_cover hj c x ((e _).mp s)
    have qi := exact_point.mp m i hi
    have qk := exact_point.mp m k hk
    by_cases p : l=i
    · subst l
      simp [x,atIndex,Roof.flip,kj,ki,empty] at qk
    · simp [x,atIndex,Roof.flip,Ne.symm ki,Ne.symm p,neq,empty] at qi
  · intro e
    unfold eqN at e
    subst j
    intro x
    have w : 2≤n := Nat.le_trans (show 2≤3 by decide) hn
    exact Iff.trans (star_law n i b w hi x) (star_law n i c w hi x).symm

theorem read_law : ReadLaw := by
  intro n i b c j hi hj
  unfold iffP eqN eqB
  rw [leaf_value b hi hj,leaf_value c hi hj]
  cases b <;> cases c <;> cases sameN i j <;> decide

theorem two_law : TwoLaw := by
  constructor <;> intro x <;>
    cases u : x 0 <;> cases v : x 1 <;>
    unfold eqN Policy edited sameView gap Alternating addN half <;>
    simp only [RunNames.two,RunNames.zero,RunNames.one,RunNames.lit,RunNames.off,
      count,atIndex,Roof.flip,empty,mark,notB,u,v] <;> rfl

theorem exact_law : ExactLaw := by
  intro n f hn
  constructor
  · intro r
    obtain ⟨i,b,s⟩ := slope_law _ _ hn r
    exact ⟨i,b,s.1,form_law n f i b hn r s⟩
  · rintro ⟨i,b,hi,m⟩
    have e : f=Policy n i b := funext (fun x => m x)
    rw [e]
    exact (build_law n i b hn hi).1

theorem reveal_law : RevealLaw := by
  intro n f g j hn hj r t signs one
  have w : 2≤n := Nat.le_trans (show 2≤3 by decide) hn
  obtain ⟨i,b,hi,e⟩ := (exact_law _ _ w).mp r
  obtain ⟨k,c,hk,u⟩ := (exact_law _ _ w).mp t
  have ef : f=Policy n i b := funext (fun x => e x)
  have eg : g=Policy n k c := funext (fun x => u x)
  subst f;subst g
  have ik : i=k := (index_law n i k b c hn hi hk).mp signs
  subst k
  have bc : b=c := (read_law n i b c j hi hj).mp one
  subst c
  exact fun _ => rfl

end Fingerprint
