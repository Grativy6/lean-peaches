import LineItems

/-! One prefix per group. All suffixes are read most significant bit first. -/
namespace TotalFirst
open RunNames LineItems

def addUp (v : View) : Nat → Nat
  | 0 => 0
  | i+1 => addUp v i + v i

def bits : Nat → Nat
  | 0 => 0
  | n+1 => let k := bits n
           if n+1 ≤ power k then k else k+1

def minus (a b : Nat) := a-b
def times (a b : Nat) := a*b
def larger (a b : Nat) := max a b
def quotient (a b : Nat) := a/b
def residue (a b : Nat) := a%b
def under (a b : Nat) := decide (a<b)

def high (v : View) : Nat → Nat
  | 0 => 0
  | i+1 => max (high v i) (v i)

def Positive : Nat → View → Prop :=
fun n c => allN (fun i => implies (ltN i n) (ltN zero (c i)))

def Flat : Nat → View → Nat :=
fun n c => addUp c n

def Least : Nat → View → View → View :=
fun b c t i => larger (bits (c i)) (minus b (t i))

def Space : Nat → View → Nat :=
fun n w => addUp (fun i => power (w i)) n

def Bill : Nat → Nat → View → View → Nat :=
fun n b c t => Space n (Least b c t)

def First : View → Nat → Nat → Bool :=
fun w j i => orB (under (w i) (w j)) (andB (sameN (w i) (w j)) (under j i))

def Place : Nat → View → View :=
fun n w i => addUp (fun j => choose (First w j i) (power (minus (w j) (w i))) zero) n

def Start : View → View → View :=
fun w p i => times (p i) (power (w i))

def Word : View → View → Nat → Nat → Nat :=
fun w p i x => addN (Start w p i) x

def Head : View → Nat → Nat → Nat :=
fun w i x => quotient x (power (w i))

def Tail : View → Nat → Nat → Nat :=
fun w i x => residue x (power (w i))

def Free : Nat → Nat → View → View → Prop :=
fun n x w a => both
  (allN (fun i => implies (ltN i n) (leN (addN (a i) (power (w i))) x)))
  (allN (fun i => allN (fun j => implies (ltN i n) (implies (ltN j n)
    (implies (neN i j) (either (leN (addN (a i) (power (w i))) (a j))
      (leN (addN (a j) (power (w j))) (a i))))))))

def Stops : Nat → Nat → View → View → Prop :=
fun n b w p => allN (fun x => allN (fun i => allN (fun j =>
  implies (ltN x (power b)) (implies (ltN i n) (implies (ltN j n)
  (implies (eqN (Head w i x) (p i)) (implies (eqN (Head w j x) (p j))
    (eqN i j))))))))

def Code : Nat → Nat → View → View → View → View → Prop :=
fun n b c t w p => both (Positive n c) (both
  (allN (fun i => implies (ltN i n)
    (both (leN (w i) b) (both (leN (minus b (w i)) (t i))
      (both (ltN (p i) (power (minus b (w i)))) (CanLabel (c i) (power (w i))))))))
  (Stops n b w p))

def Possible : Nat → Nat → View → View → Prop :=
fun n b c t => someMap (fun w => someMap (fun p => Code n b c t w p))

def Plan : Nat → Nat → View → View → Prop :=
fun n b c t => Code n b c t (Least b c t) (Place n (Least b c t))

def Late : Nat → View :=
fun b _ => b

def Rounded : Nat → View → Nat :=
fun n c => Space n (fun i => bits (c i))

def Pay : Nat → Nat → View → View → Prop :=
fun n b c t => both (Possible n b c t)
  (allN (fun j => implies (ltN j b) (deny (Possible n j c t))))

def Cutoff : Nat → View → View → Nat :=
fun n c t => high (fun i => addN (bits (c i)) (t i)) n

def Ever : Nat → View → View → Prop :=
fun n c t => someN (fun b => Possible n b c t)

def BitsLaw : Prop :=
allN (fun m => allN (fun k =>
  iffP (leN (bits m) k) (leN m (power k))))

def HeadLaw : Prop :=
allMap (fun w => allMap (fun p => allN (fun i => allN (fun x =>
  iffP (eqN (Head w i x) (p i))
    (both (leN (Start w p i) x) (ltN x (addN (Start w p i) (power (w i)))))))))

def VolumeLaw : Prop :=
allN (fun n => allN (fun x => allMap (fun w => allMap (fun a =>
  implies (Free n x w a) (leN (Space n w) x)))))

def PlaceLaw : Prop :=
allN (fun n => allMap (fun w =>
  Free n (Space n w) w (Start w (Place n w))))

def BlockLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p =>
  iffP (Code n b c t w p)
    (both (Positive n c) (both (allN (fun i => implies (ltN i n) (leN (Least b c t i) (w i))))
      (Free n (power b) w (Start w p))))))))))

def NecessaryLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p =>
  implies (Code n b c t w p) (leN (Bill n b c t) (power b))))))))

def ConstructionLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  iffP (Plan n b c t)
    (both (Positive n c) (leN (Bill n b c t) (power b)))))))

def ExactLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  iffP (Possible n b c t)
    (both (Positive n c) (leN (Bill n b c t) (power b)))))))

def WordLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p => allN (fun i => allN (fun x =>
  implies (Code n b c t w p) (implies (ltN i n) (implies (ltN x (c i))
    (both (ltN (Word w p i x) (power b)) (both
      (eqN (Head w i (Word w p i x)) (p i))
      (eqN (Tail w i (Word w p i x)) x)))))))))))))

def StopLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p => allN (fun i => allN (fun j => allN (fun x =>
  implies (Code n b c t w p) (implies (ltN i n) (implies (ltN j n)
    (implies (ltN x (c i)) (iffP (eqN (Head w j (Word w p i x)) (p j)) (eqN i j))))))))))))))

def SameLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p => allN (fun i => allN (fun x => allN (fun y =>
  implies (Code n b c t w p) (implies (ltN i n) (implies (ltN x (c i)) (implies (ltN y (c i))
    (eqN (Head w i (Word w p i x)) (Head w i (Word w p i y)))))))))))))))

def ReadLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun w => allMap (fun p => allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
  implies (Code n b c t w p) (implies (ltN i n) (implies (ltN j n)
    (implies (ltN x (c i)) (implies (ltN y (c j)) (implies
      (eqN (Word w p i x) (Word w p j y)) (both (eqN i j) (eqN x y)))))))))))))))))

def LaterLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t => allMap (fun r =>
  implies (Possible n b c t)
    (implies (allN (fun i => implies (ltN i n) (leN (t i) (r i)))) (Possible n b c r)))))))

def LongerLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  implies (Possible n b c t) (Possible n (successor b) c t)))))

def MinimumLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  iffP (Pay n (successor b) c t)
    (both (Possible n (successor b) c t) (ltN (power b) (Bill n b c t)))))))

def LateLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c =>
  iffP (Possible n b c (Late b))
    (both (Positive n c) (leN (Rounded n c) (power b))))))

def SlackLaw : Prop :=
allN (fun n => allMap (fun c =>
  implies (Positive n c) (both (leN (Flat n c) (Rounded n c))
    (leN (Rounded n c) (addN (Flat n c) (Flat n c))))))

def OneMoreLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c =>
  implies (Positive n c) (implies (leN (Flat n c) (power b))
    (Possible n (successor b) c (Late (successor b)))))))

def DoubleLaw : Prop :=
allN (fun n => allN (fun b => allMap (fun c => allMap (fun t =>
  implies (leN (Cutoff n c t) b)
    (eqN (Bill n (successor b) c t) (addN (Bill n b c t) (Bill n b c t)))))))

def StopSearchLaw : Prop :=
allN (fun n => allMap (fun c => allMap (fun t =>
  iffP (Ever n c t) (Possible n (Cutoff n c t) c t))))

def NeverLaw : Prop :=
allN (fun n => allMap (fun c => allMap (fun t =>
  implies (Positive n c) (iffP (deny (Ever n c t))
    (ltN (power (Cutoff n c t)) (Bill n (Cutoff n c t) c t))))))

def EarlyLaw : Prop :=
allN (fun n => allMap (fun c => allMap (fun t =>
  implies (Positive n c) (iffP (Ever n c t) (Ever n (fun _ => one) t)))))



private theorem power_pos (x : Nat) : 0<power x := Nat.pow_pos (by decide)
private theorem power_step (x : Nat) : power (x+1)=power x+power x := by
  unfold power
  rw [Nat.pow_succ,Nat.mul_two]
private theorem power_le (x y : Nat) : power x≤power y ↔ x≤y :=
  Nat.pow_le_pow_iff_right (by decide)
private theorem power_block {x b : Nat} (h : x≤b) :
    power (b-x)*power x=power b := by
  unfold power
  rw [← Nat.pow_add,Nat.sub_add_cancel h]

theorem bits_law : BitsLaw := by
  intro m k
  unfold iffP leN
  induction m generalizing k with
  | zero => simp [bits]
  | succ m ih =>
    have w : m≤power (bits m) := (ih _).mp (Nat.le_refl _)
    have t := power_step (bits m)
    rw [bits]
    simp only
    split
    · rename_i small
      exact ⟨fun h => Nat.le_trans small ((power_le _ _).mpr h),fun h => (ih _).mpr (by omega)⟩
    · rename_i no
      constructor
      · intro h
        have lo := (power_le _ _).mpr h
        have p := power_pos (bits m)
        omega
      · intro h
        by_cases q : bits m+1≤k
        · exact q
        · have l := (power_le k (bits m)).mpr (by omega)
          omega

theorem head_law : HeadLaw := by
  intro w p i x
  unfold iffP Head quotient Start times both leN ltN eqN addN
  constructor
  · intro h
    have a := Nat.div_add_mod x (power (w i))
    have r := Nat.mod_lt x (power_pos (w i))
    rw [h,Nat.mul_comm] at a
    omega
  · rintro ⟨l,u⟩
    apply Nat.div_eq_of_lt_le l
    rw [Nat.add_mul,Nat.one_mul]
    exact u

private theorem sum_step (f : View) (n : Nat) : addUp f (n+1)=addUp f n+f n := rfl

private theorem space_step (w : View) (n : Nat) : Space (n+1) w=Space n w+power (w n) := rfl

private theorem gap_remove {n x : Nat} {w a : View} (p : Free (n+1) x w a) :
    ∃ v,Free n (x-power (w n)) w v := by
  let v : View := fun i => if a i < a n then a i else a i-power (w n)
  unfold Free both allN implies ltN leN neN either addN at p
  have endN := p.1 n (by omega)
  have h (i : Nat) (hi : i<n) :
      (a i+power (w i)≤a n ∧ v i=a i) ∨
      (a n+power (w n)≤a i ∧ v i+power (w n)=a i) := by
    have r := p.2 i n (by omega) (by omega) (by omega)
    have pos := power_pos (w i)
    unfold v
    split <;> omega
  refine ⟨v,?_⟩
  unfold Free both allN implies ltN leN neN either addN
  constructor
  · intro i hi
    have r := p.1 i (by omega)
    have step := h i hi
    omega
  · intro i j hi hj ne
    have r := p.2 i j (by omega) (by omega) ne
    have u := h i hi
    have s := h j hj
    omega

theorem volume_law : VolumeLaw := by
  intro n x w a p
  unfold leN
  induction n generalizing x a with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨v,g⟩ := gap_remove p
    have h := ih _ _ g
    have bound : a n+power (w n)≤x := p.1 n (Nat.lt_succ_self n)
    rw [space_step]
    omega

private theorem sum_le {v u : View} {n : Nat} (h : ∀ j,j<n → v j≤u j) :
    addUp v n≤addUp u n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sum_step,sum_step u]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h n (by omega))

private theorem sum_gain {v u : View} {n i k : Nat}
    (hi : i<n) (h : ∀ j,j<n → v j≤u j) (extra : v i+k≤u i) :
    addUp v n + k ≤ addUp u n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_step,sum_step u]
    have z (j : Nat) (hj : j<n) := h j (by omega)
    by_cases l : i=n
    · subst i
      have q := sum_le z
      omega
    · have q := ih (by omega) z
      have r := h n (by omega)
      omega

private theorem before_iff (w : View) (j i : Nat) :
    First w j i=true ↔ w i<w j ∨ w i=w j ∧ j<i := by
  simp [First,under,orB,andB,sameN]

private theorem start_sum (n : Nat) (w : View) (i : Nat) :
    Start w (Place n w) i = addUp (fun j => choose (First w j i) (power (w j)) zero) n := by
  unfold Start Place times
  induction n with
  | zero => exact Nat.zero_mul _
  | succ n ih =>
    rw [sum_step,sum_step (fun j => choose (First w j i) (power (w j)) zero),Nat.add_mul,ih]
    cases e : First w n i with
    | false => simp [choose,zero]
    | true =>
      have q : w i≤w n := by have t := (before_iff _ _ _).mp e;omega
      simp [choose,minus,power_block q]

theorem place_law : PlaceLaw := by
  intro n w
  have between (i j : Nat) (hi : i<n) (h : First w i j=true) :
      Start w (Place n w) i+power (w i)≤Start w (Place n w) j := by
    rw [start_sum,start_sum]
    apply sum_gain hi
    · intro k _
      have ord := (before_iff _ _ _).mp h
      cases test : First w k i with
      | false => exact Nat.zero_le _
      | true =>
        have x := (before_iff _ _ _).mp test
        have z : First w k j=true := (before_iff _ _ _).mpr (by omega)
        rw [z];exact Nat.le_refl _
    · have no : First w i i=false := by simp [First,orB,andB,under,sameN]
      simp [no,h,choose,zero]
  unfold Free both allN implies ltN leN addN neN either
  constructor
  · intro i hi
    rw [start_sum]
    apply sum_gain hi
    · intro k _
      unfold choose zero
      split <;> omega
    · simp [First,orB,andB,under,sameN,choose,zero]
  · intro i j hi hj ne
    by_cases h : First w i j=true
    · exact .inl (between i j hi h)
    · rw [before_iff] at h
      exact .inr (between j i hj ((before_iff _ _ _).mpr (by omega)))

private theorem prefix_bound {p w b : Nat} :
    p*power w+power w≤power b ↔ w≤b ∧ p<power (b-w) := by
  have pos := power_pos w
  have m : (p+1)*power w=p*power w+power w := by rw [Nat.add_mul,Nat.one_mul]
  constructor
  · intro h
    have l : w≤b := (power_le w b).mp (by omega)
    refine ⟨l,?_⟩
    by_cases q : p<power (b-w)
    · exact q
    · have z := Nat.mul_le_mul_right (power w) (Nat.le_of_not_lt q)
      rw [power_block l] at z
      omega
  · rintro ⟨l,u⟩
    have t := Nat.mul_le_mul_right (power w) (show p+1≤power (b-w) from u)
    rw [power_block l,m] at t
    exact t

private theorem disjoint {n b : Nat} {w p : View}
    (lim : ∀ i,i<n → Start w p i+power (w i)≤power b) :
    Stops n b w p ↔ Free n (power b) w (Start w p) := by
  unfold Stops Free both allN implies ltN leN eqN neN addN either
  constructor
  · intro h
    refine ⟨lim,?_⟩
    intro i j hi hj ne
    have u := lim i hi
    have v := lim j hj
    have pi := power_pos (w i)
    have pj := power_pos (w j)
    by_cases q : Start w p i+power (w i)≤Start w p j
    · exact .inl q
    right
    by_cases z : Start w p j+power (w j)≤Start w p i
    · exact z
    let x := max (Start w p i) (Start w p j)
    have ti : Head w i x=p i := (head_law w p i x).mpr (by
      unfold both leN ltN addN x;omega)
    have tj : Head w j x=p j := (head_law w p j x).mpr (by
      unfold both leN ltN addN x;omega)
    exact False.elim (ne (h x i j (by unfold x;omega) hi hj ti tj))
  · rintro ⟨_,s⟩ x i j _ hi hj e f
    by_cases z : i=j
    · exact z
    have ij := s i j hi hj z
    have t := (head_law w p i x).mp e
    have u := (head_law w p j x).mp f
    unfold both leN ltN addN at t u
    omega

theorem block_law : BlockLaw := by
  intro n b c t w p
  have bounds (i : Nat) :
      Start w p i + power (w i) ≤ power b ↔ w i≤b ∧ p i<power (b-w i) := prefix_bound
  constructor
  · rintro ⟨pos,y,s⟩
    have lim (i) (hi : i<n) := (bounds i).mpr ⟨(y i hi).1,(y i hi).2.2.1⟩
    refine ⟨pos,?_,(disjoint lim).mp s⟩
    intro i hi
    obtain ⟨_,time,_,tag⟩ := y i hi
    have k := (bits_law (c i) (w i)).mpr ((RunNames.bits_law _ _).mp tag)
    unfold Least leN minus larger
    unfold leN at k
    unfold leN minus at time
    omega
  · rintro ⟨pos,u,s⟩
    have lim (i) (hi : i<n) : Start w p i+power (w i)≤power b := s.1 i hi
    refine ⟨pos,?_,(disjoint lim).mpr s⟩
    intro i hi
    obtain ⟨r,z⟩ := (bounds i).mp (lim i hi)
    have h := u i hi
    unfold leN Least minus larger at h
    refine ⟨r,?_,z,(RunNames.bits_law _ _).mpr ((bits_law _ _).mp ?_)⟩
    · unfold leN minus;omega
    · unfold leN;omega

theorem necessary_law : NecessaryLaw := by
  intro n b c t w p h
  obtain ⟨_,l,s⟩ := (block_law _ _ _ _ _ _).mp h
  have upper : Space n w≤power b := volume_law _ _ _ _ s
  refine Nat.le_trans ?_ upper
  unfold Bill Space
  apply sum_le
  exact fun i hi => (power_le _ _).mpr (l i hi)

theorem construction_law : ConstructionLaw := by
  intro n b c t
  constructor
  · exact fun h => ⟨h.1,necessary_law _ _ _ _ _ _ h⟩
  · rintro ⟨pos,r⟩
    have f := place_law n (Least b c t)
    apply (block_law _ _ _ _ _ _).mpr
    exact ⟨pos,fun _ _ => Nat.le_refl _,⟨fun i hi => Nat.le_trans (f.1 i hi) r,f.2⟩⟩

theorem exact_law : ExactLaw := by
  intro n b c t
  constructor
  · rintro ⟨w,p,h⟩
    exact ⟨h.1,necessary_law _ _ _ _ _ _ h⟩
  · exact fun h => ⟨_,_,(construction_law n b c t).mpr h⟩

theorem word_law : WordLaw := by
  intro n b c t w p i x h hi hx
  have fit : c i≤power (w i) := (RunNames.bits_law _ _).mp (h.2.1 i hi).2.2.2
  have room : Start w p i+power (w i)≤power b :=
    ((block_law _ _ _ _ _ _).mp h).2.2.1 i hi
  have e : Head w i (Word w p i x)=p i := by
    apply (head_law _ _ _ _).mpr
    unfold both Word leN addN ltN
    unfold ltN at hx
    omega
  refine ⟨?_,e,?_⟩
  · unfold Word ltN addN
    unfold ltN at hx
    omega
  · have q := Nat.div_add_mod (Word w p i x) (power (w i))
    unfold Head quotient at e
    rw [e,Nat.mul_comm] at q
    unfold Tail residue eqN
    change Start w p i + Word w p i x % power (w i)=Start w p i+x at q
    exact Nat.add_left_cancel q

theorem stop_law : StopLaw := by
  intro n b c t w p i j x h hi hj hx
  obtain ⟨l,u,_⟩ := word_law _ _ _ _ _ _ i x h hi hx
  constructor
  · exact fun v => h.2.2 _ i j l hi hj u v
  · intro e
    change i=j at e
    subst j;exact u

theorem same_law : SameLaw := by
  intro n b c t w p i x y h hi hx hy
  exact Eq.trans (word_law _ _ _ _ _ _ i x h hi hx).2.1
    (Eq.symm (word_law _ _ _ _ _ _ i y h hi hy).2.1)

theorem read_law : ReadLaw := by
  intro n b c t w p i j x y h hi hj hx hy e
  unfold eqN at e
  have ij : i=j := (stop_law _ _ _ _ _ _ i j x h hi hj hx).mp (by
    rw [e];exact (word_law _ _ _ _ _ _ j y h hj hy).2.1)
  subst j
  unfold Word addN at e
  exact ⟨rfl,Nat.add_left_cancel e⟩

theorem later_law : LaterLaw := by
  intro n b c t r h l
  obtain ⟨p,u⟩ := (exact_law n b c t).mp h
  apply (exact_law n b c r).mpr
  refine ⟨p,Nat.le_trans ?_ u⟩
  unfold Bill Space
  apply sum_le
  intro j hj
  apply (power_le _ _).mpr
  have t' : t j≤r j := l j hj
  unfold Least larger minus
  omega

private theorem sum_twice {n : Nat} {a c : View}
    (h : ∀ i,i<n → a i≤c i+c i) : addUp a n≤addUp c n+addUp c n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have s := ih (fun i hi => h i (by omega))
    have w := h n (by omega)
    rw [sum_step a n,sum_step c n]
    omega

theorem longer_law : LongerLaw := by
  intro n b c t h
  obtain ⟨p,u⟩ := (exact_law n b c t).mp h
  apply (exact_law n (b+1) c t).mpr
  refine ⟨p,?_⟩
  change Bill n (b+1) c t≤power (b+1)
  rw [power_step]
  refine Nat.le_trans ?_ (Nat.add_le_add (show Bill n b c t≤power b from u) u)
  unfold Bill Space
  apply sum_twice
  intro i _
  rw [← power_step]
  apply (power_le _ _).mpr
  unfold Least larger minus
  omega

private theorem enlarge {n b k c t} (h : Possible n b c t) (p : b≤k) :
    Possible n k c t := by
  induction p with
  | refl => exact h
  | step _ ih => exact longer_law _ _ _ _ ih

theorem minimum_law : MinimumLaw := by
  intro n b c t
  constructor
  · rintro ⟨p,h⟩
    have pos := ((exact_law _ _ _ _).mp p).1
    refine ⟨p,?_⟩
    by_cases l : Bill n b c t≤power b
    · exact False.elim (h b (Nat.lt_succ_self _) ((exact_law _ _ _ _).mpr ⟨pos,l⟩))
    · exact Nat.lt_of_not_le l
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro j hj q
    have low := enlarge q (show j≤b from Nat.le_of_lt_succ hj)
    exact Nat.not_le_of_lt h ((exact_law _ _ _ _).mp low).2

theorem late_law : LateLaw := by
  intro n b c
  have w : Least b c (Late b) = (fun i => bits (c i)) := by
    funext i
    simp [Least,Late,larger,minus]
  have t := exact_law n b c (Late b)
  unfold Bill at t
  dsimp only at t
  rw [w] at t
  exact t

private theorem round_ok {m : Nat} (p : 0<m) : power (bits m)≤m+m := by
  cases e : bits m with
  | zero => change 1≤m+m;omega
  | succ k =>
    have u : ¬ m≤power k := by
      intro v
      have w : bits m≤k := (bits_law _ _).mpr v
      omega
    rw [power_step]
    omega

theorem slack_law : SlackLaw := by
  intro n c p
  unfold leN both Flat Rounded Space
  refine ⟨sum_le ?_,sum_twice ?_⟩
  · intro i _
    exact (bits_law _ _).mp (Nat.le_refl _)
  · intro i hi
    exact round_ok (p i hi)

theorem one_more_law : OneMoreLaw := by
  intro n b c p h
  apply (late_law _ _ _).mpr
  refine ⟨p,?_⟩
  have w : Rounded n c≤Flat n c+Flat n c := (slack_law n c p).2
  unfold leN at h ⊢
  unfold successor
  rw [power_step]
  omega

private theorem high_le (n : Nat) (v : View) (i : Nat) (hi : i<n) :
    v i≤high v n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [high]
    by_cases e : i=m
    · subst i;omega
    · have h := ih (by omega);omega

private theorem cutoff_bound {n b : Nat} {c t : View} (h : Cutoff n c t≤b)
    (i : Nat) (hi : i<n) : bits (c i)+t i≤b :=
  Nat.le_trans (high_le n (fun j => bits (c j)+t j) i hi) h

private theorem double_sum {n : Nat} {a c : View}
    (h : ∀ i,i<n → a i=c i+c i) : addUp a n=addUp c n+addUp c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_step a n,sum_step c n,ih (fun i l => h i (by omega)),h n (by omega)]
    omega

theorem double_law : DoubleLaw := by
  intro n b c t h
  unfold eqN Bill Space addN successor
  apply double_sum
  intro i hi
  have l := cutoff_bound (n:=n) (b:=b) (c:=c) (t:=t) h i hi
  have e : Least (b+1) c t i=Least b c t i+1 := by
    unfold Least larger minus;omega
  rw [e,power_step]

private theorem trim {n m k c t} (h : Possible n k c t)
    (l : Cutoff n c t≤m) (u : m≤k) : Possible n m c t := by
  induction u with
  | refl => exact h
  | @step k u ih =>
    apply ih
    obtain ⟨p,x⟩ := (exact_law _ _ _ _).mp h
    refine (exact_law _ _ _ _).mpr ⟨p,?_⟩
    have e := double_law n k c t (Nat.le_trans l u)
    change Bill n (k+1) c t=Bill n k c t+Bill n k c t at e
    unfold leN at x ⊢
    rw [e,power_step] at x
    omega

private theorem at_budget {n b c t} (h : Ever n c t) (l : Cutoff n c t≤b) :
    Possible n b c t := by
  obtain ⟨k,f⟩ := h
  by_cases e : k≤b
  · exact enlarge f e
  · exact trim f l (by omega)

theorem stop_search_law : StopSearchLaw := by
  intro n c t
  exact ⟨fun h => at_budget h (Nat.le_refl _),fun h => ⟨_,h⟩⟩

theorem never_law : NeverLaw := by
  intro n c t pos
  unfold iffP deny ltN
  have u : Ever n c t ↔ Possible n (Cutoff n c t) c t := stop_search_law n c t
  rw [u]
  have v : Possible n (Cutoff n c t) c t ↔ Positive n c ∧
      Bill n (Cutoff n c t) c t≤power (Cutoff n c t) := exact_law _ _ _ _
  rw [v,and_iff_right pos]
  omega

theorem early_law : EarlyLaw := by
  intro n c t pos
  let s : View := fun _ => 1
  let b := max (Cutoff n c t) (Cutoff n s t)
  have h : Cutoff n c t≤b := by unfold b;omega
  have k : Cutoff n s t≤b := by unfold b;omega
  have e : Bill n b c t=Bill n b s t := by
    have w (i : Nat) (l : i<n) : Least b c t i=Least b s t i := by
      have w1 := cutoff_bound h i l
      have w2 := cutoff_bound k i l
      unfold Least minus larger;omega
    unfold Bill Space
    exact Nat.le_antisymm (sum_le (fun i l => Nat.le_of_eq (congrArg power (w i l))))
      (sum_le (fun i l => Nat.le_of_eq (congrArg power (w i l).symm)))
  change Ever n c t ↔ Ever n s t
  constructor
  · intro f
    have u := ((exact_law _ _ _ _).mp (at_budget f h)).2
    rw [e] at u
    exact ⟨b,(exact_law _ _ _ _).mpr ⟨fun _ _ => Nat.zero_lt_one,u⟩⟩
  · intro f
    have u := ((exact_law _ _ _ _).mp (at_budget f k)).2
    rw [← e] at u
    exact ⟨b,(exact_law _ _ _ _).mpr ⟨pos,u⟩⟩

end TotalFirst
