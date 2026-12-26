import OmissionClock

/-! One removal log, two complementary sets of factors. -/
namespace MissingFactors
open RunNames LineItems EveryQuote DecisionTime OmissionClock

def Above : Nat → View → Nat → Nat :=
fun n h q => size n (fun i => ltBit q (h i))

def Choices : Nat → Nat → View → View :=
fun b n h q => addN (minus b q) (Above n h q)

def At : Nat → Nat → View → View :=
fun b n h x => choose (ltBit x n)
  (Width b h x) (Choices b n h (minus x n))

def Factorial : Nat → Nat :=
fun m => productTo successor m

def Free : Nat → Nat → Nat → Menu → Mark → Mark :=
fun t k m d s i => andB (s i) (notB (Lock t k m d s i))

def Mobile : Nat → Nat → Nat → Menu → View :=
fun t k m d q => size m (Free t k m d (Remaining q))

def Certified : Nat → Nat → Nat → Nat → Menu → View → Prop :=
fun t k b n d h => both (Covers t k (addN b n) d (Remaining b))
  (both (Release t k b n d h) (Sorted b n h))

def Interchange : Nat → View :=
fun p i => choose (sameN i p) (successor p)
  (choose (sameN i (successor p)) p i)

def Adjacent : Nat → Nat → Nat → Menu → Menu → View → Prop :=
fun b n p d e f => both (ltN (successor p) b)
  (both (Order (addN b n) f)
    (both (allN (fun i => implies (ltN i b) (eqN (f i) (Interchange p i))))
      (allN (fun i => implies (ltN i (addN b n))
        (allN (fun x => eqB (e i x) (d (f i) x)))))))

def Rest : Nat → View → Nat → Nat :=
fun m u p => productTo (fun i => choose (sameN i p) one (u i)) m

def RenameExample : View :=
fun i => choose (sameN i zero) one (choose (sameN i one) zero
  (choose (sameN i two) four (choose (sameN i four) two i)))

def Outside : Menu :=
fun i _ => notB (sameN i two)

def Moved : Menu :=
fun i x => Outside (RenameExample i) x

def Example : Nat → Menu :=
fun a i x => bitIf (sameN i a) off
  (orB (ltBit i two) (notB (sameN i (addN x two))))

def BoundLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allN (fun q =>
  implies (leN q b) (both (leN (minus b q) (Choices b n h q))
    (leN (Choices b n h q) (addN (minus b q) n)))))))

def CrossLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allN (fun i => allN (fun q =>
  implies (Sorted b n h) (implies (ltN i n) (implies (ltN q b)
    (both (iffP (ltN (Width b h i) (Choices b n h q)) (ltN q (h i)))
      (iffP (ltN (Choices b n h q) (Width b h i)) (leN (h i) q))))))))))

def PartitionLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  implies (Sorted b n h)
    (Order (addN n b) (fun i => minus (At b n h i) one)))))

def CompleteLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h => allN (fun z =>
  implies (Sorted b n h) (implies (ltN zero z)
    (implies (leN z (addN n b)) (someN (fun i =>
       both (ltN i (addN n b)) (eqN (At b n h i) z)))))))))

def ProductLaw : Prop :=
allN (fun b => allN (fun n => allMap (fun h =>
  implies (Sorted b n h)
    (eqN (times (Count b n h) (productTo (Choices b n h) b)) (Factorial (addN b n))))))

def AvailableLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h => allN (fun q =>
  implies (Certified t k b n d h) (implies (leN q b)
    (eqN (Mobile t k (addN b n) d q) (Choices b n h q))))))))))

def BalanceLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allMenu (fun d =>
  allMap (fun h =>
  implies (Certified t k b n d h)
    (eqN (times (Count b n h) (productTo (Mobile t k (addN b n) d) b)) (Factorial (addN b n)))))))))

def RenameLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMenu (fun e =>
  allMap (fun f => eachMark (fun s => eachMark (fun a =>
  implies (Order m f)
    (implies (allN (fun i => implies (ltN i m)
        (both (eqB (a i) (s (f i))) (allN (fun x => eqB (e i x) (d (f i) x))))))
      (eqN (size m (Free t k m e a)) (size m (Free t k m d s))))))))))))

def LocalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allN (fun q =>
  implies (Adjacent b n p d e f) (implies (leN q b) (implies (neN q (successor p))
    (eqN (Mobile t k (addN b n) d q) (Mobile t k (addN b n) e q)))))))))))))

def SwapLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allMap (fun h => allMap (fun g =>
  implies (Adjacent b n p d e f)
    (implies (Certified t k b n d h) (implies (Certified t k b n e g)
      (eqN (times (Count b n h) (Mobile t k (addN b n) d (successor p)))
        (times (Count b n g) (Mobile t k (addN b n) e (successor p))))))))))))))))

def EqualLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allMap (fun h => allMap (fun g =>
  implies (Adjacent b n p d e f)
    (implies (Certified t k b n d h) (implies (Certified t k b n e g)
      (iffP (eqN (Count b n h) (Count b n g))
        (eqN (Mobile t k (addN b n) d (successor p)) (Mobile t k (addN b n) e (successor p))))))))))))))))

def MoreLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allMap (fun h => allMap (fun g =>
  implies (Adjacent b n p d e f)
    (implies (Certified t k b n d h) (implies (Certified t k b n e g)
      (iffP (ltN (Count b n g) (Count b n h))
        (ltN (Mobile t k (addN b n) d (successor p)) (Mobile t k (addN b n) e (successor p))))))))))))))))

def RatioLaw : Prop :=
allN (fun t => allN (fun k => allN (fun b => allN (fun n => allN (fun p =>
  allMenu (fun d => allMenu (fun e => allMap (fun f => allMap (fun h => allMap (fun g =>
  implies (Adjacent b n p d e f)
    (implies (Certified t k b n d h) (implies (Certified t k b n e g)
      (leN (Count b n h) (times (successor n) (Count b n g)))))))))))))))

def ThirtyLaw : Prop :=
both (eqN (times (Count two three ThreeWaits) (Choices two three ThreeWaits one))
    (times (Count two three BothWait) (Choices two three BothWait one)))
  (eqN (times (Count two three ThreeWaits) (Choices two three ThreeWaits one))
    (times five six))

def OutsideLaw : Prop :=
both (Adjacent two three zero Outside Moved RenameExample)
  (both (eqN (Mobile one one five Outside three) two)
    (eqN (Mobile one one five Moved three) one))

def WitnessLaw : Prop :=
allN (fun n => allN (fun p =>
  implies (ltN zero n) (implies (ltN p two)
    (Certified n one two n (Example p) (fun _ => successor p)))))

def SharpLaw : Prop :=
allN (fun n =>
  implies (ltN zero n)
    (both (Adjacent two n zero (Example zero) (Example one) (Interchange zero))
      (eqN (Count two n (fun _ => one)) (times (successor n) (Count two n (fun _ => two))))))

private def flip (n x y : Nat) : Nat := if y=x then n else if y=n then x else y

private theorem twice (n x y : Nat) : flip n x (flip n x y)=y := by
  unfold flip
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem cut_order {n : Nat} {f : View} (o : Order (n+1) f) :
    Order n (fun i => flip n (f n) (f i)) := by
  constructor
  · intro i hi
    change i<n at hi
    have lt : f i<n+1 := o.1 i (show i<n+1 by omega)
    have last : f n<n+1 := o.1 n (Nat.lt_succ_self n)
    have diff : f i≠f n := fun q => Nat.ne_of_lt hi (o.2 _ _ (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) q)
    change flip n (f n) (f i)<n
    unfold flip
    split <;> (try split) <;> omega
  · intro i j hi hj eq
    change flip n (f n) (f i)=flip n (f n) (f j) at eq
    have back := congrArg (flip n (f n)) eq
    rw [twice,twice] at back
    exact o.2 _ _ (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) back

private def fold (join : Nat → Nat → Nat) (start : Nat) (g : View) : Nat → Nat
  | 0 => start
  | n+1 => join (fold join start g n) (g n)

private theorem fold_same {n : Nat} {g h : View} (join : Nat → Nat → Nat) (start : Nat)
    (eq : ∀ i,i<n → g i=h i) : fold join start g n=fold join start h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fold,fold,eq n (Nat.lt_succ_self _),ih (fun i hi => eq i (Nat.lt_succ_of_lt hi))]

private theorem exchange {n x : Nat} (join : Nat → Nat → Nat) (start : Nat)
    (comm : ∀ a b c,join (join a b) c=join (join a c) b) (g : View) (y : Nat) (le : x≤n) :
    join (fold join start (fun i => if i=x then y else g i) n) (g x)=
    join (fold join start g n) (if x=n then g x else y) := by
  induction n with
  | zero => have : x=0 := by omega
            subst x;simp [fold]
  | succ n ih =>
    by_cases e : x=n+1
    · subst x
      have eq : ∀i,i<n+1 → (if i=n+1 then y else g i)=g i :=
        fun i l => by simp [Nat.ne_of_lt l]
      rw [fold_same (h:=g) join start eq]; simp
    · by_cases v : x=n
      · subst x
        rw [fold,fold]
        have eq : ∀i,i<n → (if i=n then y else g i)=g i :=
          fun i l => by simp [Nat.ne_of_lt l]
        rw [fold_same (h:=g) join start eq]
        simpa using comm (fold join start g n) y (g n)
      · have old := ih (show x≤n by omega)
        simp only [ite_eq_right v] at old
        rw [fold,fold]
        simp only [ite_eq_right (Ne.symm v),ite_eq_right e]
        rw [comm _ (g n) (g x),old,comm _ y (g n)]

private theorem rearrange {n : Nat} (join : Nat → Nat → Nat) (start : Nat)
    (comm : ∀ a b c,join (join a b) c=join (join a c) b)
    (f g : View) (o : Order n f) :
    fold join start (fun i => g (f i)) n=fold join start g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have l : f n<n+1 := o.1 n (Nat.lt_succ_self _)
    have perm := ih _ (fun i => g (flip n (f n) i)) (cut_order o)
    simp only [twice] at perm
    have e : ∀i,i<n → g (flip n (f n) i)=(if i=f n then g n else g i) := by
      intro i hi
      unfold flip
      by_cases eq : i=f n <;> simp [eq,Nat.ne_of_lt hi]
    rw [fold,fold,perm,fold_same (h:=fun i => if i=f n then g n else g i) join start e,
      exchange join start comm g (g n) (Nat.le_of_lt_succ l)]
    split
    next u => rw [u]
    next => rfl

private theorem fold_size (f : Mark) (n : Nat) :
    fold Nat.add 0 (fun i => if f i then 1 else 0) n = size n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fold,size,ih];rfl

private theorem change_size {n : Nat} {p : View} (o : Order n p) (g : Mark) :
    size n (fun i => g (p i)) = size n g := by
  rw [← fold_size,← fold_size]
  exact rearrange Nat.add 0 Nat.add_right_comm p (fun i => if g i then 1 else 0) o

private theorem size_zero {n : Nat} {g : Mark} (z : ∀i,i<n → g i=false) :
    size n g=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [size,z n (Nat.lt_succ_self _),ih (fun i l => z i (Nat.lt_succ_of_lt l))]
    rfl

private theorem nonempty {n : Nat} {g : Mark} {i : Nat} (l : i<n) (u : g i=true) :
    0<size n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [size]
    by_cases e : i=n
    · subst i;simp [u]
    · have y := ih (by omega);omega

private theorem onto {n : Nat} {p : View} (o : Order n p) (x : Nat) (l : x<n) :
    ∃i,i<n ∧ p i=x := by
  apply Classical.byContradiction
  intro no
  have empty : size n (fun i => sameN (p i) x)=0 := by
    apply size_zero
    intro i hi
    have ne : p i≠x := fun e => no ⟨i,hi,e⟩
    simp [sameN,ne]
  have h := change_size o (fun i => sameN i x)
  have pos := nonempty (g:=fun i => sameN i x) l (by simp [sameN])
  rw [← h,empty] at pos
  exact Nat.lt_irrefl _ pos

private theorem fold_prod (g : View) (n : Nat) :
    fold Nat.mul 1 g n=productTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fold,productTo,ih];rfl

private theorem change_prod {n : Nat} {p : View} (o : Order n p) (g : View) :
    productTo (fun i => g (p i)) n = productTo g n := by
  rw [← fold_prod,← fold_prod]
  exact rearrange Nat.mul 1 Nat.mul_right_comm p g o

private theorem prod_ext {n : Nat} {f g : View}
    (h : ∀i,i<n → f i=g i) : productTo f n=productTo g n := by
  rw [← fold_prod,← fold_prod]
  exact fold_same _ _ h

private theorem size_ext {n : Nat} {f g : Mark}
    (h : ∀i,i<n → f i=g i) : size n f=size n g := by
  rw [← fold_size,← fold_size]
  apply fold_same
  intro i hi
  rw [h _ hi]

private theorem up {n : Nat} {a b : Mark}
    (sub : ∀i,i<n → a i=true → b i=true) : size n a≤size n b := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have smaller := ih (fun i hi => sub i (Nat.lt_succ_of_lt hi))
    have tail := sub n (Nat.lt_succ_self _)
    rw [size,size]
    cases h : a n <;> cases l : b n <;> simp [h,l] at tail ⊢ <;> omega

private theorem limit (a : Mark) (n : Nat) : size n a≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [size];split <;> omega

private theorem lower_bound {a : Mark} {n i : Nat} (l : i≤n)
    (front : ∀j,j<i → a j=true) : i≤size n a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [size]
    by_cases u : i≤n
    · have := ih u front;omega
    · have p := ih (Nat.le_refl _) (fun j hj => front j (by omega))
      rw [front _ (by omega)];simp;omega

private theorem upper_bound {a : Mark} {n i : Nat}
    (back : ∀j,i≤j → j<n → a j=false) : size n a≤i := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases l : i≤n
    · have p := ih (fun j lo hi => back j lo (Nat.lt_succ_of_lt hi))
      rw [size,back n l (Nat.lt_succ_self _)];exact p
    · exact Nat.le_trans (limit _ _) (by omega)

theorem bound_law : BoundLaw := by
  intro b n h q _
  have l : Above n h q≤n := limit _ _
  unfold Choices addN minus both leN
  omega

private theorem below {b n : Nat} {h : View} (s : Sorted b n h) {i : Nat} (hi : i<n)
    {q : Nat} (u : q<h i) : i+1≤Above n h q := by
  apply lower_bound hi
  intro j hj
  have l : q<h j := by
    by_cases e : i=j
    · subst j;exact u
    · exact Nat.lt_of_lt_of_le u (s.2 _ _ (show j<i by omega) hi)
  simp [ltBit,l]

private theorem above {b n : Nat} {h : View} (s : Sorted b n h) {i : Nat}
    {q : Nat} (u : h i≤q) : Above n h q≤i := by
  apply upper_bound
  intro j l hj
  have low : h j≤q := by
    by_cases e : i=j
    · subst j;exact u
    · exact Nat.le_trans (s.2 _ _ (show i<j by omega) hj) u
  simp [ltBit,low]

theorem cross_law : CrossLaw := by
  intro b n h i q s hi hq
  change i<n at hi
  change q<b at hq
  have l : h i≤b := s.1 i hi
  unfold both iffP Width Choices successor minus addN leN ltN
  by_cases u : q<h i
  · have p := below s hi u;omega
  · have p := above s (Nat.le_of_not_gt u);omega

private theorem rising {b n : Nat} {h : View} (s : Sorted b n h) {i j : Nat}
    (l : i<j) (u : j<n) : Width b h i<Width b h j := by
  have p : h i≤b := s.1 _ (Nat.lt_trans l u)
  have a : h j≤h i := s.2 _ _ l u
  unfold Width successor minus addN;omega

private theorem falling {b : Nat} (n : Nat) (h : View) {q r : Nat}
    (l : q<r) (u : r<b) : Choices b n h r<Choices b n h q := by
  have a : Above n h r ≤ Above n h q := by
    apply up
    intro i _ y
    have v : r<h i := of_decide_eq_true y
    exact decide_eq_true (Nat.lt_trans l v)
  unfold Choices addN minus;omega

private theorem slots {b n : Nat} {h : View} {i : Nat} (l : i<n+b) :
    0<At b n h i ∧ At b n h i≤n+b := by
  by_cases a : i<n
  · simp only [At,ltBit,choose,a,decide_true,↓reduceIte,Width,minus,successor,addN]
    omega
  · have q : i-n<b := by omega
    obtain ⟨low,hi⟩ := bound_law b n h (i-n) (Nat.le_of_lt q)
    simp [At,ltBit,choose,a,minus]
    unfold minus leN at low hi
    unfold addN at hi
    omega

private theorem separate {b n : Nat} {h : View} (s : Sorted b n h) {i j : Nat}
    (l : i<j) (u : j<n+b) : At b n h i ≠ At b n h j := by
  by_cases lo : i<n
  · by_cases hi : j<n
    · simpa [At,ltBit,choose,lo,hi] using (Nat.ne_of_lt (rising s l hi))
    · have v : j-n<b := by omega
      obtain ⟨a,c⟩ := cross_law b n h i (j-n) s lo v
      simp [At,ltBit,choose,lo,hi,minus]
      change (Width b h i<Choices b n h (j-n) ↔ j-n<h i) at a
      change (Choices b n h (j-n)<Width b h i ↔ h i≤j-n) at c
      omega
  · have x := falling n h (show i-n<j-n by omega) (show j-n<b by omega)
    simpa [At,ltBit,choose,lo,show ¬j<n by omega,minus] using (Nat.ne_of_gt x)

theorem partition_law : PartitionLaw := by
  intro b n h s
  constructor
  · intro i hi
    have l := slots (h:=h) (show i<n+b from hi)
    change At b n h i-1<n+b
    omega
  · intro i j hi hj e
    change i<n+b at hi
    change j<n+b at hj
    have p := slots (h:=h) hi
    have q := slots (h:=h) hj
    change At b n h i-1=At b n h j-1 at e
    change i=j
    rcases Nat.lt_trichotomy i j with x|x|x
    · have := separate s x hj;omega
    · exact x
    · have := separate s x hi;omega

theorem complete_law : CompleteLaw := by
  intro b n h z s pos high
  change 0<z at pos
  change z≤n+b at high
  obtain ⟨i,hi,v⟩ := onto (partition_law b n h s) (z-1) (show z-1<n+b by omega)
  have x := slots (h:=h) (show i<n+b from hi)
  change At b n h i-1=z-1 at v
  exact ⟨i,hi,show At b n h i=z by omega⟩

private theorem prod_sum (f : View) (n b : Nat) :
    productTo f (n+b)=productTo f n * productTo (fun i => f (n+i)) b := by
  induction b with
  | zero => simp [productTo]
  | succ b ih => rw [Nat.add_succ,productTo,productTo,ih,Nat.mul_assoc]

theorem product_law : ProductLaw := by
  intro b n h s
  have eq : productTo (At b n h) (n+b) = productTo successor (n+b) := by
    refine Eq.trans ?_ (change_prod (partition_law b n h s) successor)
    apply prod_ext
    intro i hi
    have x := slots (h:=h) hi
    change At b n h i=At b n h i-1+1
    omega
  rw [prod_sum (At b n h)] at eq
  have a : productTo (At b n h) n=Count b n h := by
    apply prod_ext
    intro i hi
    simp [At,choose,ltBit,hi]
  have c : productTo (fun i => At b n h (n+i)) b=productTo (Choices b n h) b := by
    apply prod_ext
    intro i _
    simp [At,choose,ltBit,minus,show ¬ n+i<n by omega]
  rw [a,c,Nat.add_comm n b] at eq
  exact eq

private theorem present (q j : Nat) : Remaining q j=true ↔ q≤j := by
  simp [Remaining,ltBit,notB]
private theorem absent (q j : Nat) : Remaining q j=false ↔ j<q := by
  simp [Remaining,ltBit,notB]

private theorem pending_drop {t k b n : Nat} {d : Menu} {h : View}
    (cert : Certified t k b n d h) {q j : Nat} (l : j<b) :
    Free t k (b+n) d (Remaining q) j = Remaining q j := by
  by_cases left : j<q
  · simp [Free,andB,(absent q j).mpr left]
  · have on := (present q j).mpr (Nat.le_of_not_gt left)
    have free : Lock t k (b+n) d (Remaining q) j=false := by
      cases e : Lock t k (b+n) d (Remaining q) j with
      | false => rfl
      | true =>
        obtain ⟨a,v,y,s⟩ := (lock_law t k (b+n) d _ j).mp e
        obtain ⟨i,hi,u,p⟩ := cert.1 a v ⟨j,show j<b+n by omega,y⟩
        have ix := (present b i).mp u
        have less := (absent q i).mp (s i hi (show j≠i by omega) p)
        omega
    simp [Free,andB,on,free,notB]

private theorem pending_keep {t k b n : Nat} {d : Menu} {h : View}
    (cert : Certified t k b n d h) {q i : Nat} (l : i<n) (u : q≤b) :
    Free t k (b+n) d (Remaining q) (b+i)=ltBit q (h i) := by
  obtain ⟨hb,ok,first⟩ := cert.2.1 _ l
  have pass := (present q (b+i)).mpr (by omega)
  by_cases e : h i ≤ q
  · have active : Lock t k (b+n) d (Remaining q) (b+i)=true :=
      (lock_law _ _ _ _ _ _).mpr (ready_law t k b n d i (h i) q e ok)
    simp [Free,andB,pass,active,notB,ltBit,e]
  · have inactive : Lock t k (b+n) d (Remaining q) (b+i)=false := by
      cases v : Lock t k (b+n) d (Remaining q) (b+i) with
      | false => rfl
      | true => exact False.elim (e (first q ((lock_law _ _ _ _ _ _).mp v)))
    simp [Free,andB,pass,inactive,notB,ltBit,show q<h i by omega]

private theorem size_add (s : Mark) (m n : Nat) :
    size (m+n) s=size m s + size n (fun i => s (m+i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,size,size,ih,Nat.add_assoc]

private theorem remaining_size (b q : Nat) : size b (Remaining q)=b-q := by
  induction b with
  | zero => simp [size]
  | succ b ih =>
    rw [size,ih]
    by_cases h : q≤b
    · rw [(present q b).mpr h];simp;omega
    · rw [(absent q b).mpr (by omega)];simp;omega

theorem available_law : AvailableLaw := by
  intro t k b n d h q cert qb
  change size (b+n) (Free t k (b+n) d (Remaining q))=b-q+Above n h q
  rw [size_add]
  congr 1
  · exact Eq.trans (size_ext fun _ l => pending_drop cert l) (remaining_size _ _)
  · exact size_ext (fun _ l => pending_keep cert l qb)

theorem balance_law : BalanceLaw := by
  intro t k b n d h cert
  have eq : productTo (Mobile t k (b+n) d) b = productTo (Choices b n h) b :=
    prod_ext fun i hi => available_law _ _ _ _ _ _ _ cert (Nat.le_of_lt hi)
  unfold addN;rw [eq]
  exact product_law _ _ _ cert.2.2

private theorem pull_test {t : Nat} {d e : Menu} {i j : Nat} (eq : ∀x,e i x=d j x) (a : Mark) :
    Accept t e i a ↔ Accept t d j a := by
  unfold Accept EveryQuote.Sub Support
  simp only [eq]

theorem rename_law : RenameLaw := by
  intro t k m d e f s a ord same
  have test : ∀i,i<m → ∀v,Accept t e i v ↔ Accept t d (f i) v :=
    fun i hi => pull_test (fun x => (same i hi).2 x)
  have lock : ∀i,i<m → (Lock t k m e a i=true ↔ Lock t k m d s (f i)=true) := by
    intro i hi
    constructor
    · intro yes
      obtain ⟨v,l,u,unique⟩ := (lock_law _ _ _ _ _ _).mp yes
      apply (lock_law _ _ _ _ _ _).mpr
      refine ⟨v,l,(test i hi v).mp u,?_⟩
      intro j hj ne pass
      obtain ⟨p,hp,ep⟩ := onto ord _ hj
      subst j
      exact Eq.trans (Eq.symm (same p hp).1) (unique p hp
        (fun y => ne (congrArg f y)) ((test p hp v).mpr pass))
    · intro yes
      obtain ⟨v,l,u,unique⟩ := (lock_law _ _ _ _ _ _).mp yes
      apply (lock_law _ _ _ _ _ _).mpr
      refine ⟨v,l,(test i hi v).mpr u,?_⟩
      intro j hj ne pass
      exact Eq.trans (same j hj).1 (unique (f j) (ord.1 j hj)
        (fun x => ne (ord.2 _ _ hi hj x)) ((test j hj v).mp pass))
  refine Eq.trans ?_ (change_size ord (Free t k m d s))
  apply size_ext
  intro i hi
  have x : a i=s (f i) := (same i hi).1
  have y := lock i hi
  have z : Lock t k m e a i=Lock t k m d s (f i) := by
    cases p : Lock t k m e a i <;> cases q : Lock t k m d s (f i) <;> simp [p,q] at y ⊢
  simp [Free,x,z]

private theorem switch (p i : Nat) :
    Interchange p i = (if i=p then p+1 else if i=p+1 then p else i) := by
  by_cases a : i=p <;> by_cases b : i=p+1 <;> simp [Interchange,choose,sameN,successor,a,b] <;> omega

private theorem inside {b p i : Nat} (hp : p+1<b) (hi : i<b) : Interchange p i<b := by
  rw [switch]
  split <;> (try split) <;> omega

private theorem invol (p i : Nat) : Interchange p (Interchange p i)=i := by
  rw [switch,switch]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem change_preserves {b n p : Nat} {d e : Menu} {f : View}
    (a : Adjacent b n p d e f) {q : Nat} (qb : q≤b) (away : q≠p+1)
    {i : Nat} (hi : i<b+n) : Remaining q i = Remaining q (f i) := by
  obtain ⟨l,ord,flip',_⟩ := a
  change p+1<b at l
  by_cases old : i<b
  · have eq : f i=Interchange p i := flip' i old
    rw [eq]
    rw [switch]
    split
    next x =>
      subst i
      by_cases z : q≤p
      · exact Eq.trans ((present _ _).mpr z) (Eq.symm ((present _ _).mpr (by omega)))
      · exact Eq.trans ((absent _ _).mpr (by omega)) (Eq.symm ((absent _ _).mpr (by omega)))
    next =>
      split
      next x =>
        subst i
        by_cases z : q≤p
        · exact Eq.trans ((present _ _).mpr (by omega)) (Eq.symm ((present _ _).mpr z))
        · exact Eq.trans ((absent _ _).mpr (by omega)) (Eq.symm ((absent _ _).mpr (by omega)))
      next => rfl
  · have target : b≤f i := by
      apply Nat.le_of_not_gt
      intro v
      have lt := inside l v
      have hit : f (Interchange p (f i))=f i := Eq.trans (flip' _ lt) (invol _ _)
      have clash : Interchange p (f i)=i := ord.2 _ _ (show Interchange p (f i)<b+n by omega) hi hit
      omega
    exact Eq.trans ((present _ _).mpr (by omega)) (Eq.symm ((present _ _).mpr (by omega)))

theorem local_law : LocalLaw := by
  intro t k b n p d e f q a qb ne
  exact Eq.symm (rename_law t k _ d e f (Remaining q) (Remaining q) a.2.1
    (fun i hi => ⟨change_preserves a qb ne hi,a.2.2.2 i hi⟩))

private theorem without_one {n p : Nat} (u : View) (l : p<n) :
    productTo u n=u p*Rest n u p := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : p=n
    · subst p
      have prev : productTo (fun i => choose (sameN i n) one (u i)) n=productTo u n := by
        apply prod_ext;intro i hi
        simp [sameN,choose,Nat.ne_of_lt hi]
      unfold Rest
      rw [productTo,productTo,prev]
      simp [choose,sameN,one,Nat.mul_comm]
    · have z := ih (by omega)
      unfold Rest at *
      rw [productTo,productTo,z]
      simp [sameN,choose,Ne.symm e,Nat.mul_assoc]

private theorem positive_product {n : Nat} {u : View} (pos : ∀i,i<n → 0<u i) : 0<productTo u n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact Nat.mul_pos (ih fun i l => pos i (Nat.lt_succ_of_lt l)) (pos n (Nat.lt_succ_self _))

private theorem bounds {t k b n : Nat} {d : Menu} {h : View} (cert : Certified t k b n d h)
    {q : Nat} (l : q<b) : 0<Mobile t k (b+n) d q ∧
      b-q≤Mobile t k (b+n) d q ∧ Mobile t k (b+n) d q ≤ b-q+n := by
  have value : Mobile t k (b+n) d q = Choices b n h q :=
    available_law t k b n d h q cert (Nat.le_of_lt l)
  have bound : Above n h q ≤ n := limit _ _
  rw [value];unfold Choices addN minus; omega

theorem swap_law : SwapLaw := by
  intro t k b n p d e f h g swap left right
  have l : p+1<b := swap.1
  let U := Mobile t k (b+n) d
  let V := Mobile t k (b+n) e
  have pos : 0<Rest b U (p+1) := by
    apply positive_product
    intro i hi
    have x : 0<U i := (bounds left hi).1
    by_cases z : i=p+1 <;> simp [choose,sameN,z,one,x]
  have same : Rest b U (p+1)=Rest b V (p+1) := by
    apply prod_ext
    intro i hi
    by_cases eq : i=p+1
    · simp [choose,sameN,eq]
    · have v : U i=V i := local_law t k b n p d e f i swap (Nat.le_of_lt hi) eq
      simp [choose,sameN,eq,v]
  have both' : Count b n h * productTo U b=Count b n g * productTo V b :=
    Eq.trans (balance_law _ _ _ _ _ _ left) (Eq.symm (balance_law _ _ _ _ _ _ right))
  rw [without_one U l,without_one V l,← same,← Nat.mul_assoc,← Nat.mul_assoc] at both'
  exact Nat.mul_right_cancel pos both'

theorem equal_law : EqualLaw := by
  intro t k b n p d e f h g a s u
  let x := Mobile t k (b+n) d (p+1)
  let y := Mobile t k (b+n) e (p+1)
  have eq : Count b n h*x=Count b n g*y := swap_law _ _ _ _ _ _ _ _ _ _ a s u
  change Count b n h=Count b n g ↔ x=y
  constructor
  · intro r;rw [r] at eq
    exact Nat.mul_left_cancel (positive_law _ _ _) eq
  · intro r;rw [r] at eq
    exact Nat.mul_right_cancel (bounds u a.1).1 eq

theorem more_law : MoreLaw := by
  intro t k b n p d e f h g a s u
  let x := Mobile t k (b+n) d (p+1)
  let y := Mobile t k (b+n) e (p+1)
  have eq : Count b n h*x=Count b n g*y := swap_law _ _ _ _ _ _ _ _ _ _ a s u
  change Count b n g<Count b n h ↔ x<y
  constructor
  · intro l
    have smaller : Count b n g*x<Count b n h*x := Nat.mul_lt_mul_of_pos_right l (bounds s a.1).1
    rw [eq] at smaller
    exact Nat.lt_of_mul_lt_mul_left smaller
  · intro l
    have smaller := Nat.mul_lt_mul_of_pos_left l (show 0<Count b n g from positive_law _ _ _)
    rw [← eq] at smaller
    exact Nat.lt_of_mul_lt_mul_right smaller

theorem ratio_law : RatioLaw := by
  intro t k b n p d e f h g a s u
  let x := Mobile t k (b+n) d (p+1)
  let y := Mobile t k (b+n) e (p+1)
  have eq : Count b n h*x=Count b n g*y := swap_law _ _ _ _ _ _ _ _ _ _ a s u
  have lo : b-(p+1) ≤ x := (bounds s a.1).2.1
  have hi : y ≤ b-(p+1)+n := (bounds u a.1).2.2
  have pos : 1≤x := (bounds s a.1).1
  have nx : n*1≤n*x := Nat.mul_le_mul_left n pos
  have max' : y≤(n+1)*x := by rw [Nat.succ_mul];rw [Nat.mul_one] at nx;omega
  have reach := Nat.mul_le_mul_left (Count b n g) max'
  rw [← eq,← Nat.mul_assoc,Nat.mul_comm (Count b n g)] at reach
  exact Nat.le_of_mul_le_mul_right reach pos

theorem thirty_law : ThirtyLaw := by
  exact ⟨rfl,rfl⟩

theorem outside_law : OutsideLaw := by
  refine ⟨⟨show 1<2 from Nat.lt_succ_self _,⟨?_,?_⟩,?_,fun _ _ _ => rfl⟩,rfl,rfl⟩
  · intro i hi;change i<5 at hi
    iterate 5
      cases i
      case zero => unfold ltN addN two three;decide
      rename_i i
    omega
  · intro i j hi hj eq
    change i<5 at hi
    change j<5 at hj
    have twice' : ∀x,x<5 → RenameExample (RenameExample x) = x := by
      intro x l
      iterate 5
        cases x
        case zero => rfl
        rename_i x
      omega
    have v := congrArg RenameExample (show RenameExample i=RenameExample j from eq)
    rw [twice' _ hi,twice' _ hj] at v;exact v
  · intro i hi
    change i<2 at hi
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> rfl

private theorem single_size {i n : Nat} (l : i<n) :
    size n (fun x => sameN x i)=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [size]
    by_cases e : i=n
    · subst i
      rw [size_zero (by intro x h;simp [sameN,Nat.ne_of_lt h])]
      simp [sameN]
    · rw [ih (by omega)]
      simp [sameN,Ne.symm e]

private theorem one_only {a : Mark} {n : Nat} (small : size n a≤1)
    {i x : Nat} (hi : i<n) (hx : x<n) (u : a i=true) (v : a x=true) : i=x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [size] at small
    by_cases e : x=n
    · subst x
      rw [v] at small
      by_cases b : i=n
      · exact b
      · have := nonempty (g:=a) (show i<n by omega) u
        simp at small;omega
    · by_cases b : i=n
      · subst i
        rw [u] at small
        have := nonempty (g:=a) (show x<n by omega) v
        simp at small;omega
      · exact ih (by omega) (by omega) (by omega)

private theorem broad {p : Nat} (a : Mark) (n : Nat) : Accept n (Example p) p a := by
  intro x _ _
  simp [eqB,Support,notB,Example,bitIf,sameN,off,lit]

private theorem match_here (p i : Nat) : Support (Example p) (2+i) i=true := by
  simp [Support,Example,notB,sameN,bitIf,ltBit,two,addN,off,orB,
    Nat.add_comm 2 i]

private theorem sole_example {n p i : Nat} (_hp : p<2) (l : i<n) :
    Ready n one two n (Example p) i (p+1) := by
  refine ⟨(fun x => sameN x i),Nat.le_of_eq (single_size l),?_,?_⟩
  · intro x _ ok
    have e : x=i := of_decide_eq_true ok
    subst x;exact match_here _ _
  · intro j hj ne pass
    by_cases e : j=p
    · subst j;exact (absent _ _).mpr (Nat.lt_succ_self _)
    · have a : Support (Example p) j i=true := pass _ l (by simp [eqB,sameN,lit])
      have neq : j≠i+2 := by
        change 2+i≠j at ne
        omega
      simp [Support,Example,notB,bitIf,sameN,ltBit,orB,addN,two,e,neq] at a

theorem witness_law : WitnessLaw := by
  intro n p hn hp
  change 0<n at hn
  change p<2 at hp
  refine ⟨?_,?_,?_,?_⟩
  · intro v small _
    change size n v≤1 at small
    by_cases y : ∃x,x<n ∧ v x=true
    · obtain ⟨x,hx,a⟩ := y
      refine ⟨2+x,Nat.add_lt_add_left hx 2,(present _ _).mpr (Nat.le_add_right 2 x),?_⟩
      intro i hi u
      have e := one_only small hi hx u a
      subst i;exact match_here p x
    · refine ⟨2,show 2<2+n by omega,(present _ _).mpr (Nat.le_refl 2),?_⟩
      exact fun i l h => False.elim (y ⟨i,l,h⟩)
  · intro i l
    refine ⟨show p+1≤2 by omega,sole_example hp l,?_⟩
    rintro q ⟨a,_,_,only⟩
    have u : 2+i≠p := by omega
    exact (absent q p).mp (only p (show p<2+n by omega) u (broad a n))
  · intro _ _;exact show p+1≤2 by omega
  · intro _ _ _ _;exact Nat.le_refl _

private theorem reverse_pair (n : Nat) :
    Adjacent two n zero (Example zero) (Example one) (Interchange zero) := by
  refine ⟨Nat.lt_succ_self _,⟨?_,?_⟩,fun _ _ => rfl,?_⟩
  · intro i hi
    change i<2+n at hi
    change Interchange 0 i<2+n
    rw [switch]
    split <;> (try split) <;> omega
  · intro i j _ _ e
    have eq := congrArg (Interchange zero)
      (show Interchange zero i=Interchange zero j from e)
    rw [invol,invol] at eq;exact eq
  · intro i _ x
    change Example 1 i x=Example 0 (Interchange 0 i) x
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        have a : Interchange 0 (i+2)=i+2 := by rw [switch];simp
        rw [a]
        simp [Example,bitIf,sameN]

private theorem all_later (n : Nat) : Above n (fun _ => two) one=n := by
  unfold Above
  induction n with
  | zero => rfl
  | succ n ih => rw [size,ih];rfl

theorem sharp_law : SharpLaw := by
  intro n hn
  have l := witness_law n zero hn (show 0<2 by omega)
  have r := witness_law n one hn (show 1<2 by omega)
  refine ⟨reverse_pair n,?_⟩
  have eq := swap_law _ _ _ _ _ _ _ _ _ _ (reverse_pair n) l r
  have c : leN (successor zero) two := show 1≤2 by omega
  rw [available_law _ _ _ _ _ _ _ l c,available_law _ _ _ _ _ _ _ r c] at eq
  have early : Choices two n (fun _ => one) one=1 := by
    have u : Above n (fun _ => one) one=0 := size_zero (fun _ _ => rfl)
    unfold Choices
    rw [u];rfl
  have late : Choices two n (fun _ => two) one=1+n := by
    unfold Choices
    rw [all_later];rfl
  change Count 2 n (fun _ => one)*Choices two n (fun _ => one) one =
    Count 2 n (fun _ => two)*Choices two n (fun _ => two) one at eq
  rw [early,late,Nat.mul_one,Nat.mul_comm,Nat.add_comm 1 n] at eq
  exact eq

end MissingFactors
