import Retired

/-! Discrete colors are residues 0,1,2. A view is a subset of the first n
    receipts. Rules and colors are compared pointwise. -/
namespace Paint
open RunNames Retired

def plus3 (a b : Nat) := (a+b)%3
def paintAt (i : Nat) (v : Bool) (x : Seen) : Seen := fun j => if j=i then v else x j
def face (k : Nat) (v : Bool) (c : Rule) : Rule := fun x => c (paintAt k v x)
def hop (a b : Nat) : Nat := if b = (a+1)%3 then 0 else 1
def walk : Nat → Rule → Rule
  | 0, _, _ => 0
  | k+1, c, x => walk k (face k false c) x +
    (if x k then hop (face k false c x) (face k true c x) else 0)

def Award : Nat → Rule → Prop :=
fun n f => both (eqN (f empty) zero) (UnitBound n f)

def Shade : Nat → Rule → Rule :=
fun n f x => plus3 (count n x) (f x)

def Proper : Nat → Rule → Prop :=
fun n c => both (allSeen (fun x => ltN (c x) three))
  (allSeen (fun x => allSeen (fun y => implies (Part n x y)
     (both (implies (eqN (count n x) (count n y)) (eqN (c x) (c y)))
           (implies (eqN (successor (count n x)) (count n y)) (neN (c x) (c y)))))))

def Pinned : Nat → Rule → Prop :=
fun n c => both (eqN (c empty) zero) (Proper n c)

def Steps : Nat → Rule → Rule → Prop :=
fun n c f => allSeen (fun x => allSeen (fun y => implies (Part n x y)
  (both (implies (eqN (count n x) (count n y)) (eqN (f x) (f y)))
    (implies (eqN (successor (count n x)) (count n y))
      (eqN (f y) (addN (f x) (hop (c x) (c y))))))))

def Neighbor : Nat → Nat → Prop :=
fun a b => both (both (ltN a three) (ltN b three)) (neN a b)

def SquareLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c => allN (fun d =>
  implies (Neighbor a b) (implies (Neighbor a c) (implies (Neighbor b d)
    (implies (Neighbor c d)
      (eqN (addN (hop a b) (hop b d)) (addN (hop a c) (hop c d))))))))))

def PaintLaw : Prop :=
allN (fun n => allRule (fun f => implies (Award n f)
  (both (Pinned n (Shade n f)) (Steps n (Shade n f) f))))

def WalkLaw : Prop :=
allN (fun n => allRule (fun c => implies (Proper n c)
  (both (Award n (walk n c)) (Steps n c (walk n c)))))

def RecoverLaw : Prop :=
allN (fun n => allRule (fun f => implies (Award n f)
  (allSeen (fun x => eqN (walk n (Shade n f) x) (f x)))))

def RestoreLaw : Prop :=
allN (fun n => allRule (fun c => implies (Pinned n c)
  (allSeen (fun x => eqN (Shade n (walk n c) x) (c x)))))

def GrantLaw : Prop :=
allN (fun n => allRule (fun c => implies (Pinned n c)
  (Ready n (walk n c) (Other n (walk n c)))))

def PolicyLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun b => implies (Ready n a b)
  (both (Pinned n (Shade n a))
    (allSeen (fun x => both (eqN (walk n (Shade n a) x) (a x))
      (eqN (Other n (walk n (Shade n a)) x) (b x))))))))

private theorem stepFacts {a b : Nat} (h : Neighbor a b) :
    hop a b ≤ 1 ∧ (a + 1 + hop a b)%3 = b := by
  unfold Neighbor both ltN three neN at h
  unfold hop
  split <;> omega

theorem square_law : SquareLaw := by
  intro a b c d ab ac bd cd
  have w := stepFacts ab
  have x := stepFacts ac
  have y := stepFacts bd
  have z := stepFacts cd
  unfold eqN addN
  omega

private theorem empty_count (n : Nat) : count n empty = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,ih];rfl

theorem paint_law : PaintLaw := by
  rintro n f ⟨base,ok⟩
  have root : Shade n f empty = 0 := by
    unfold Shade plus3
    rw [empty_count,base]
    rfl
  have same (x y : Seen) (p : Part n x y) (e : count n x=count n y) : f x=f y := by
    have v := ok x y p
    unfold both leN addN at v
    omega
  refine ⟨⟨root,fun _ => Nat.mod_lt _ (by decide : 0<3),?_⟩,?_⟩
  · intro x y p
    constructor
    · intro h
      unfold eqN Shade
      rw [same x y p h,h]
    · intro h
      have v := ok x y p
      unfold both leN addN at v
      unfold eqN successor at h
      unfold neN Shade plus3
      omega
  · intro x y p
    refine ⟨same _ _ p,?_⟩
    intro h
    have v := ok x y p
    unfold both leN addN at v
    unfold eqN successor at h
    unfold eqN addN hop Shade plus3
    split <;> omega

private theorem face_part (n : Nat) (v : Bool) {x y : Seen} (p : Part n x y) :
    Part (n+1) (paintAt n v x) (paintAt n v y) := by
  intro i hi
  unfold ltN at hi
  unfold paintAt
  split
  · exact fun a => a
  · exact p _ (by unfold ltN;omega)

private theorem same_count (n : Nat) {x y : Seen} (h : ∀ i, i<n → x i=y i) :
    count n x=count n y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [count,count,ih (fun i hi => h i (by omega)),h k (by omega)]

private theorem face_count (n : Nat) (b : Bool) (x : Seen) :
    count (n+1) (paintAt n b x) = count n x + (if b then 1 else 0) := by
  rw [count,same_count n (x:=paintAt n b x) (y:=x)
    (fun i h => by simp [paintAt,show i ≠ n by omega])]
  simp [paintAt]

private theorem face_proper {n : Nat} {c : Rule} (ok : Proper (n+1) c) (v : Bool) :
    Proper n (face n v c) := by
  refine ⟨fun x => ok.1 _,?_⟩
  intro x y p
  obtain ⟨e,h⟩ := ok.2 _ _ (face_part n v p)
  unfold implies eqN at e h
  unfold successor at h
  rw [face_count,face_count] at e h
  exact ⟨fun t => e (by unfold eqN at t;omega),fun t => h (by unfold eqN successor at t;omega)⟩

private theorem vertical (n : Nat) (x : Seen) :
    Part (n+1) (paintAt n false x) (paintAt n true x) := by
  intro i _
  unfold paintAt
  split
  · intro h;cases h
  · exact fun h => h

private theorem self_face (n : Nat) (x : Seen) : paintAt n (x n) x = x := by
  funext i
  by_cases e : i=n <;> simp [paintAt,e]

private theorem propagate (n : Nat) (P : Seen → Seen → Prop)
    (trans : ∀ x y z, P x y → P y z → P x z)
    (edge : ∀ x y, Part n x y → count n y≤count n x+1 → P x y) :
    ∀ x y, Part n x y → P x y := by
  induction n generalizing P with
  | zero => exact fun x y p => edge x y p (by rw [count,count];omega)
  | succ n ih =>
    have transfer (v : Bool) (x y : Seen) (p : Part n x y) :
        P (paintAt n v x) (paintAt n v y) := by
      apply ih (fun a b => P (paintAt n v a) (paintAt n v b))
        (fun _ _ _ => trans _ _ _) _ _ _ p
      intro a b lower h
      apply edge _ _ (face_part _ _ lower)
      rw [face_count,face_count]
      omega
    intro x y p
    have h : Part n x y := fun i e => p i (Nat.lt_succ_of_lt e)
    have e := p n (Nat.lt_succ_self n)
    have top : P (paintAt n false y) (paintAt n true y) := by
      apply edge _ _ (vertical n y)
      rw [face_count,face_count];simp
    have a := self_face n x
    have b := self_face n y
    change x n = true → y n = true at e
    cases ux : x n <;> cases uy : y n <;> rw [ux] at a <;> rw [uy] at b
    · simpa only [a,b] using transfer false x y h
    · simpa only [a,b] using trans _ _ _ (transfer false x y h) top
    · rw [ux,uy] at e
      cases e rfl
    · simpa only [a,b] using transfer true x y h

private theorem less {n : Nat} {x y : Seen} (h : Part n x y) : count n x ≤ count n y := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have v := ih (fun i hi => h _ (Nat.lt_succ_of_lt hi))
    have u := h n (Nat.lt_succ_self _)
    rw [count,count]
    cases e : x n
    · simp;omega
    · have s : y n = true := u e
      simp [s,v]

private theorem alongside {n : Nat} {c : Rule} (ok : Proper (n+1) c) (x : Seen) :
    Neighbor (face n false c x) (face n true c x) := by
  refine ⟨⟨ok.1 _,ok.1 _⟩,(ok.2 _ _ (vertical n x)).2 ?_⟩
  unfold eqN successor
  rw [face_count,face_count]
  simp

private theorem walk_steps (n : Nat) (c : Rule) (p : Proper n c) : Steps n c (walk n c) := by
  induction n generalizing c with
  | zero =>
    intro x y _
    exact ⟨fun _ => rfl,fun h => by cases h⟩
  | succ n ih =>
    intro x y inc
    have sub : Part n x y := fun _ hi => inc _ (Nat.lt_succ_of_lt hi)
    have le := less sub
    have bot := face_proper p false
    have top := face_proper p true
    obtain ⟨e,d⟩ := ih _ bot x y sub
    have xx : face n (x n) c x=c x := congrArg c (self_face n x)
    have yy : face n (y n) c y=c y := congrArg c (self_face n y)
    have bothFace (v : Bool) (h : count n x = count n y) :
        face n v c x=face n v c y := ((face_proper p v).2 _ _ sub).1 h
    have imp : x n=true → y n=true := inc n (Nat.lt_succ_self _)
    unfold implies both eqN addN successor
    rw [count,count,walk,walk]
    cases u : x n <;> cases v : y n <;> rw [u] at xx <;> rw [v] at yy
    · simp only [Bool.false_eq_true,ite_false,Nat.add_zero,←xx,←yy]
      exact ⟨e,d⟩
    · simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
      refine ⟨by intro h;omega,?_⟩
      intro h
      have z : count n x=count n y := by omega
      rw [show walk _ _ y = walk _ _ x from Eq.symm (e z),← bothFace false z,xx,yy]
    · rw [u,v] at imp; cases imp rfl
    · simp only [ite_true]
      constructor
      · intro h
        have z : count n x=count n y := by omega
        rw [show walk _ _ x=walk _ _ y from e z, bothFace false z,bothFace true z]
      · intro h
        have g : successor (count n x)=count n y := by unfold successor;omega
        have sq := square_law _ _ _ _ ⟨⟨bot.1 x,bot.1 y⟩,(bot.2 _ _ sub).2 g⟩
          (alongside p x) (alongside p y) ⟨⟨top.1 x,top.1 y⟩,(top.2 _ _ sub).2 g⟩
        unfold eqN addN at sq
        have z := d g
        unfold eqN addN at z
        rw [←xx,←yy,z]
        omega

private theorem walk_empty (n : Nat) (c : Rule) : walk n c empty = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ k ih => rw [walk,ih];rfl

theorem walk_law : WalkLaw := by
  intro n c ok
  have steps := walk_steps n c ok
  refine ⟨⟨walk_empty n c,?_⟩,steps⟩
  unfold UnitBound allSeen implies leN both addN
  apply propagate n (fun x y => walk n c x ≤ walk n c y ∧
    walk n c y + count n x ≤ walk n c x + count n y)
  · intros _ _ _ p q
    omega
  · intro x y inc gap
    have l := less inc
    by_cases eq : count n x=count n y
    · have e : walk n c x = walk n c y := (steps x y inc).1 eq
      omega
    · have g : successor (count n x)=count n y := by unfold successor;omega
      have d := (steps x y inc).2 g
      unfold eqN addN at d
      have z := stepFacts (show Neighbor (c x) (c y) from
        ⟨⟨ok.1 _,ok.1 _⟩,(ok.2 x y inc).2 g⟩)
      omega

private theorem from_root (n : Nat) (x : Seen) : Part n empty x :=
  fun _ _ e => by cases e

theorem recover_law : RecoverLaw := by
  intro n f a
  obtain ⟨pin,e⟩ := paint_law n f a
  let c := Shade n f
  obtain ⟨u,d⟩ := walk_law n c pin.2
  have inc := propagate n (fun x y => f x + walk n c y = walk n c x + f y)
    (fun _ _ _ p q => by omega)
  have localEq (x y : Seen) (h : Part n x y) (gap : count n y ≤ count n x+1) :
      f x + walk n c y = walk n c x + f y := by
    have l := less h
    by_cases eq : count n x=count n y
    · have p : f x=f y := (e _ _ h).1 eq
      have q : walk n c x = walk n c y := (d _ _ h).1 eq
      omega
    · have t : successor (count n x)=count n y := by unfold successor;omega
      have p : f y = f x+hop (c x) (c y) := (e _ _ h).2 t
      have q : walk n c y=walk n c x+hop (c x) (c y) := (d _ _ h).2 t
      omega
  intro x
  have h := inc localEq _ _ (from_root n x)
  rw [show f empty=0 from a.1,show walk n c empty=0 from u.1,Nat.zero_add,Nat.zero_add] at h
  exact h

theorem restore_law : RestoreLaw := by
  rintro n c ⟨root,ok⟩
  obtain ⟨a,e⟩ := walk_law n c ok
  let f := walk n c
  let P := fun x => Shade n f x = c x
  have start : P empty := Eq.trans (paint_law n f a).1.1 (Eq.symm root)
  have advance (x y : Seen) (sub : Part n x y) (gap : count n y ≤ count n x + 1) :
      P x → P y := by
    have le := less sub
    intro h
    change (count n x + f x)%3 = c x at h
    change (count n y + f y)%3 = c y
    by_cases eq : count n x=count n y
    · have p : c x=c y := (ok.2 x y sub).1 eq
      have q : f x=f y := (e x y sub).1 eq
      rw [←eq,←q,h,p]
    · have t : successor (count n x)=count n y := by unfold successor;omega
      have d : f y=f x+hop (c x) (c y) := (e x y sub).2 t
      have z := stepFacts (show Neighbor (c x) (c y) from
        ⟨⟨ok.1 _,ok.1 _⟩,(ok.2 x y sub).2 t⟩)
      omega
  intro x
  exact propagate n (fun u v => P u → P v) (fun _ _ _ h g v => g (h v))
    advance _ _ (from_root n x) start

theorem grant_law : GrantLaw := by
  intro n c p
  obtain ⟨b,h⟩ := (extension_law n _).mpr (walk_law _ _ p.2).1
  have eq : b = Other n (walk n c) := funext (other_law n _ _ h)
  rw [←eq]
  exact h

theorem policy_law : PolicyLaw := by
  intro n a b h
  have f := (extension_law n a).mp ⟨b,h⟩
  refine ⟨(paint_law n a f).1,?_⟩
  intro x
  have p := recover_law n a f x
  refine ⟨p,?_⟩
  unfold eqN Other
  rw [show walk n (Shade n a) x=a x from p]
  exact Eq.symm (other_law n a b h x)

end Paint
