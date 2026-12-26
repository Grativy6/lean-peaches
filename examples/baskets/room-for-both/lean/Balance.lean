import Overlap

/-! A choice is a distinct n-term input compatible with the specified public
    transcript. An alternative may use any consistent input on the other side. -/
namespace Balance
open Printer RunNames Overlap Overlap.Plan

abbrev Rows := Nat → Profile
def allRows (p : Rows → Prop) := ∀ f, p f
def someRows (p : Rows → Prop) := ∃ f, p f
def spanOf (f : Rows) : Nat → Profile
  | 0 => empty
  | m+1 => fun i => spanOf f m i || f m i
def weight (d : Profile) : Nat → Nat
  | 0 => 0
  | n+1 => weight d n + asN (d n)
def compress (d f : Profile) : Nat → Nat
  | 0 => 0
  | n+1 => if d n then 2 * compress d f n + asN (f n) else compress d f n
def shift (k : Nat) (a : Profile) : Profile := fun i => a (i+k)
def block (side : Bool) (offst : Nat) : Nat → (Profile → Plan) → Plan
  | 0, finish => finish empty
  | n+1, finish =>
    (if side then askA else askB) (fun x => x (n+offst))
      (fun v => block side offst n (fun z => finish (replaceAt z n v)))
def subN (x y : Nat) := x-y
def crop (n : Nat) (a : Profile) : Profile := fun i => if i<n then a i else false
def upper (k : Nat) (a : Profile) : Profile := fun i => if i<k then false else a (i-k)
def ifPlan (b : Bool) (x y : Plan) := if b then x else y
def timesN (a b : Nat) := a*b
def eight := 8
def nine := 9

def Different : Nat → Nat → Rows → Prop :=
fun n r f => allN (fun i => allN (fun j => implies (ltN i r) (implies (ltN j r)
  (implies (Target n (f i) (f j)) (eqN i j)))))

def SpaceFor : Nat → Plan → Nat → Nat → Nat → Prop :=
fun n t q r s => someRows (fun f => someRows (fun g =>
  both (both (Different n r f) (Different n s g))
    (both (allN (fun i => implies (ltN i r)
        (someProfile (fun b => eqN (path t (f i) b) q))))
      (allN (fun j => implies (ltN j s)
        (someProfile (fun a => eqN (path t a (g j)) q)))))))

def Split : Nat → Nat → Nat → Prop :=
fun n r s => someN (fun k => both (leN k n)
  (both (leN r (power k)) (leN s (power (subN n k)))))

def CanKeep : Nat → Nat → Nat → Prop :=
fun n r s => somePlan (fun t => both (Correct n t)
  (both (leN (depth t) (successor n)) (SpaceFor n t (path t empty empty) r s)))

def SpanLaw : Prop :=
allN (fun n => allN (fun r => allRows (fun f => implies (Different n r f)
  (leN r (power (weight (spanOf f r) n))))))

def BoundLaw : Prop :=
allN (fun n => allPlan (fun t => allProfile (fun a => allProfile (fun b =>
  allN (fun r => allN (fun s => implies (Correct n t)
    (implies (eqB (outcome t a b) lit)
      (implies (SpaceFor n t (path t a b) r s) (Split n r s)))))))))

def Finish : Nat → Nat → Profile → Plan :=
fun hi lo x => ifPlan (clear hi x full)
  (block off zero lo (fun z => askA (fun a => clear lo a z) (fun y => leaf y)))
  (block lit zero lo (fun z => askB
    (fun b => andB (clear hi x (shift lo b)) (clear lo z b)) (fun y => leaf y)))

def Exchange : Nat → Nat → Plan :=
fun hi lo => block lit lo hi (Finish hi lo)

def PlanLaw : Prop :=
allN (fun hi => allN (fun lo => both
  (eqN (depth (Exchange hi lo)) (successor (addN hi lo)))
  (Correct (addN hi lo) (Exchange hi lo))))

def EmptyPathLaw : Prop :=
allN (fun hi => allN (fun lo => allProfile (fun a => allProfile (fun b =>
  implies (Target hi (shift lo a) empty) (implies (Target lo b empty)
    (eqN (path (Exchange hi lo) a b) (power (addN hi lo))))))))

def AchieveLaw : Prop :=
allN (fun hi => allN (fun lo => SpaceFor (addN hi lo) (Exchange hi lo)
  (path (Exchange hi lo) empty empty) (power lo) (power hi)))

def ExactLaw : Prop :=
allN (fun n => allN (fun r => allN (fun s => iffP (CanKeep n r s) (Split n r s))))

def ProductTrapLaw : Prop :=
both (leN (timesN three five) (power four))
  (both (deny (CanKeep four three five)) (CanKeep five three five))

def DeskLaw : Prop :=
both (CanKeep seventeen (power eight) (power nine))
  (deny (CanKeep seventeen (successor (power eight)) (successor (power eight))))

private theorem occurs (f : Rows) (r i : Nat) :
    spanOf f r i = true ↔ ∃ j, j<r ∧ f j i = true := by
  induction r with
  | zero => simp [spanOf,empty]
  | succ r ih =>
    rw [spanOf,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,h,e⟩|e)
      · exact ⟨j,by omega,e⟩
      · exact ⟨r,by omega,e⟩
    · rintro ⟨j,h,e⟩
      by_cases b : j=r
      · subst j
        exact .inr e
      · exact .inl ⟨j,by omega,e⟩

private theorem tight (d f : Profile) (n : Nat) : compress d f n < 2^weight d n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [compress,weight]
    cases d k <;> cases f k <;> simp [asN,Nat.pow_succ] <;> omega

private theorem recover (f : Rows) (r i j : Nat) (a : i<r) (b : j<r) (n : Nat)
    (h : compress (spanOf f r) (f i) n = compress (spanOf f r) (f j) n) :
    Target n (f i) (f j) := by
  induction n with
  | zero => exact fun _ k => (Nat.not_lt_zero _ k).elim
  | succ k ih =>
    rw [compress,compress] at h
    have one : compress (spanOf f r) (f i) k = compress (spanOf f r) (f j) k ∧ f i k = f j k := by
      split at h
      · cases x : f i k <;> cases y : f j k <;> simp [x,y,asN] at * <;> omega
      · next z =>
        have u : f i k ≠ true := fun e => z ((occurs f r k).mpr ⟨i,a,e⟩)
        have v : f j k ≠ true := fun e => z ((occurs f r k).mpr ⟨j,b,e⟩)
        exact ⟨h,by simp_all⟩
    intro m hm
    unfold ltN at hm
    by_cases e : m=k
    · subst m
      exact one.2
    · exact ih one.1 m (by unfold ltN;omega)

theorem span_law : SpanLaw := by
  intro n r f distinct
  let tag := fun i => compress (spanOf f r) (f i) n
  have inj : Separate r tag := fun i j hi hj e =>
    distinct i j hi hj (recover f r i j hi hj n e)
  exact (capacity_law _ _).mp ⟨tag,fun i _ => tight _ _ _,(label_law _ _).mpr inj⟩

private theorem sum_bound {n : Nat} (u v : Profile)
    (h : ∀ i, i<n → u i = true → v i = false) : weight u n + weight v n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h k (by omega)
    rw [weight,weight]
    cases e : u k <;> cases g : v k <;> simp [asN,e,g] at * <;> omega

theorem bound_law : BoundLaw := by
  intro n t a b r s valid ok space
  obtain ⟨f,g,⟨fh,gh⟩,lefts,rights⟩ := space
  have dis : ∀ i, i<n → spanOf f r i = true → spanOf g s i = false := by
    intro k hk l
    obtain ⟨i,hi,x⟩ := (occurs f r k).mp l
    obtain ⟨d,h⟩ := lefts i hi
    cases e : spanOf g s k with
    | false => rfl
    | true =>
      obtain ⟨j,hj,y⟩ := (occurs g s k).mp e
      obtain ⟨c,e'⟩ := rights j hj
      have p : outcome t c (g j) = lit :=
        Eq.trans (rectangle_law _ _ _ _ _ e').2 ok
      have bad := (cut_law n t valid _ _ p k hk).2
        ⟨f i,d,Eq.trans h (Eq.symm e'),x⟩
      rw [y] at bad
      cases bad
  have w := sum_bound _ _ dis
  exact ⟨weight (spanOf f r) n,by unfold leN;omega,span_law _ _ _ fh,
    Nat.le_trans (span_law _ _ _ gh) (Nat.pow_le_pow_right (by decide)
      (by unfold subN;omega))⟩

private theorem extend (n : Nat) (x z : Profile) (e : Target n z x) :
    Target (n+1) (replaceAt z n (x n)) x := by
  intro i hi
  unfold ltN at hi
  unfold replaceAt
  split
  · next t => rw [t]; rfl
  · exact e i (by unfold ltN;omega)

private theorem dblock (side : Bool) (k n m : Nat) (fin : Profile → Plan)
    (h : ∀ z,depth (fin z) = m) : depth (block side k n fin) = n+m := by
  induction n generalizing fin with
  | zero => simpa [block] using h empty
  | succ n ih =>
    cases side <;> rw [block] <;> simp only [Bool.false_eq_true,ite_false,ite_true,depth] <;>
      rw [ih _ (fun _ => h _),ih _ (fun _ => h _)] <;> omega

private theorem result_block (side : Bool) (k n : Nat) (fin : Profile → Plan)
    (a b : Profile) (out : Bool)
    (h : ∀ z, Target n z (shift k (if side then a else b)) → outcome (fin z) a b = out) :
    outcome (block side k n fin) a b = out := by
  induction n generalizing fin with
  | zero => exact h _ (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  | succ n ih =>
    cases side <;> rw [block] <;> simp only [Bool.false_eq_true,ite_false,ite_true,outcome] <;>
      apply ih _ <;> intro z e <;> apply h <;> exact extend _ _ _ e

private theorem empty_block (side : Bool) (k n m : Nat) (fin : Profile → Plan)
    (a b : Profile) (allOff : Target n (shift k (if side then a else b)) empty)
    (h : ∀ z, Target n z empty → path (fin z) a b = m) :
    path (block side k n fin) a b = 2^n * m := by
  induction n generalizing fin with
  | zero =>
    rw [block,Nat.pow_zero,Nat.one_mul]
    exact h _ (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  | succ n ih =>
    have u : (if side then a else b) (n+k) = false := allOff n (Nat.lt_succ_self n)
    have e : Target n (shift k (if side then a else b)) empty :=
      fun i hi => allOff i (Nat.lt_succ_of_lt hi)
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] at u <;>
      rw [block] <;> simp only [Bool.false_eq_true,ite_false,ite_true,path,u] <;>
      rw [ih (fun z => fin (replaceAt z n false)) e (fun z z0 => h _ (extend n empty z z0))] <;>
      simp [asN,Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm]

private theorem compare (n : Nat) (x y a b : Profile)
    (p : Target n x a) (q : Target n y b) : clear n x y = clear n a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l : x n = a n := p n (Nat.lt_succ_self _)
    have r : y n = b n := q n (Nat.lt_succ_self _)
    rw [clear,clear,l,r,ih (fun i h => p i (Nat.lt_succ_of_lt h)) (fun i h => q i (Nat.lt_succ_of_lt h))]

private theorem same (n : Nat) (x : Profile) : Target n x x := fun _ _ => rfl
private theorem vacuous (n : Nat) (x : Profile) (h : clear n x full = true) (y : Profile) :
    clear n x y = true := by
  apply (check_law _ _ _).mpr
  intro i hi e
  have v := (check_law _ _ _).mp h i hi e
  cases v

private theorem chunks (hi lo : Nat) (a b : Profile) :
    clear (hi+lo) a b = (clear hi (shift lo a) (shift lo b) && clear lo a b) := by
  induction hi with
  | zero => simp [clear]
  | succ k ih =>
    rw [Nat.succ_add,clear,ih,clear]
    unfold shift
    ac_rfl

private theorem empty_clear (n : Nat) (x : Profile) : clear n x empty = true :=
  (check_law _ _ _).mpr (fun _ _ _ => rfl)

private theorem clear_left (n : Nat) (x : Profile) : clear n empty x = true :=
  (check_law _ _ _).mpr (fun _ _ e => by cases e)

theorem plan_law : PlanLaw := by
  intro hi lo
  constructor
  · have d : ∀ z, depth (Finish hi lo z) = lo+1 := by
      intro z
      unfold Finish ifPlan
      split <;> exact dblock _ _ _ _ _ (fun _ => rfl)
    unfold eqN Exchange successor addN
    rw [dblock _ _ _ _ _ d,Nat.add_assoc]
  · intro a b
    unfold eqB Exchange addN
    apply result_block
    intro x hx
    have t : clear hi x (shift lo b) = clear hi (shift lo a) (shift lo b) :=
      compare _ _ _ _ _ hx (same _ _)
    rw [chunks,←t]
    unfold Finish ifPlan
    split
    · next e =>
      rw [vacuous _ _ e]
      apply result_block
      intro y hy
      change clear lo a y = (true && clear lo a b)
      rw [Bool.true_and]
      exact compare _ _ _ _ _ (same _ _) hy
    · apply result_block
      intro z hz
      change (clear hi x (shift lo b) && clear lo z b) = _
      rw [compare lo z b a b hz (same _ _)]

theorem empty_path_law : EmptyPathLaw := by
  intro hi lo a b left right
  unfold eqN power addN Exchange
  rw [Nat.pow_add]
  apply empty_block _ _ _ _ _ _ _ left
  intro z hz
  have good : clear hi z full = true := (compare hi z full empty full hz (same _ _)).trans (clear_left _ _)
  unfold Finish ifPlan
  simp only [good,ite_true]
  conv => rhs; rw [←Nat.mul_one (2 ^ lo)]
  apply empty_block _ _ _ _ _ _ _ right
  intro y hy
  have ok : clear lo a y = true := (compare _ _ _ _ _ (same _ a) hy).trans (empty_clear _ _)
  rw [path,ok]
  rfl

private theorem index_unique {m i j : Nat} (hi : i < power m) (hj : j < power m)
    (e : Target m (digit i) (digit j)) : i = j := by
  have h (k : Nat) (f g : Profile) (h : Target k f g) : pack k f = pack k g := by
    induction k generalizing f g with
    | zero => rfl
    | succ k ih =>
      have t : f 0 = g 0 := h 0 (Nat.zero_lt_succ _)
      have s := ih (fun i => f (i+1)) (fun i => g (i+1))
        (fun i p => h _ (Nat.succ_lt_succ p))
      rw [pack,pack,s,t]
  exact (Eq.symm (number_law _ _ hi)).trans ((h _ _ _ e).trans (number_law _ _ hj))

theorem achieve_law : AchieveLaw := by
  intro hi lo
  let x : Rows := fun i => crop lo (digit i)
  let y : Rows := fun i => upper lo (digit i)
  have h0 : path (Exchange hi lo) empty empty = power (hi+lo) :=
    empty_path_law hi lo _ _ (fun _ _ => rfl) (same _ _)
  refine ⟨x,y,⟨?_,?_⟩,?_,?_⟩
  · intro i j a b t
    apply index_unique a b
    intro k hk
    unfold ltN at hk
    have u := t k (by unfold ltN addN;omega)
    simpa [x,crop,hk] using u
  · intro i j a b t
    apply index_unique a b
    intro k hk
    have u := t (k+lo) (Nat.add_lt_add_right hk _)
    simpa [y,upper,show ¬k + lo < lo by omega] using u
  · intro i _
    refine ⟨empty,Eq.trans (empty_path_law _ _ _ _ ?_ (same _ _)) h0.symm⟩
    intro k _
    simp [eqB,x,shift,crop,empty,show ¬k+lo < lo by omega]
  · intro i _
    refine ⟨empty,Eq.trans (empty_path_law _ _ _ _ (fun _ _ => rfl) ?_) h0.symm⟩
    intro k hk
    unfold ltN at hk
    simp [eqB,y,upper,hk,empty]

private theorem reduce {n t q r s u v} (h : SpaceFor n t q r s) (a : u≤r) (b : v≤s) :
    SpaceFor n t q u v := by
  obtain ⟨f,g,⟨p,w⟩,l,d⟩ := h
  exact ⟨f,g,⟨fun i j hi hj => p i j (Nat.lt_of_lt_of_le hi a) (Nat.lt_of_lt_of_le hj a),
    fun i j hi hj => w i j (Nat.lt_of_lt_of_le hi b) (Nat.lt_of_lt_of_le hj b)⟩,
    fun i hi => l i (Nat.lt_of_lt_of_le hi a),fun j hj => d j (Nat.lt_of_lt_of_le hj b)⟩

theorem exact_law : ExactLaw := by
  intro n r s
  constructor
  · rintro ⟨t,valid,_,ready⟩
    exact bound_law n t empty empty r s valid (Eq.trans (valid _ _) (empty_clear _ _)) ready
  · rintro ⟨k,hk,p,q⟩
    obtain ⟨a,b⟩ := plan_law (n-k) k
    have e : addN (n-k) k = n := Nat.sub_add_cancel hk
    have c := achieve_law (n-k) k
    rw [e] at a b c
    exact ⟨_,b,Nat.le_of_eq a,reduce c p q⟩

private theorem narrow {n k m : Nat} (h : n≤k) (b : m≤power n) : m≤2^k :=
  Nat.le_trans b (Nat.pow_le_pow_right (by decide) h)

theorem product_trap_law : ProductTrapLaw := by
  refine ⟨show 15 ≤ 16 by decide,?_,(exact_law _ _ _).mpr ⟨2,?_,?_,?_⟩⟩
  · intro h
    obtain ⟨k,e,a,b⟩ := (exact_law _ _ _).mp h
    by_cases u : k ≤ 1
    · exact (show ¬3 ≤ 2^1 by decide) (narrow u a)
    · exact (show ¬5 ≤ 2^2 by decide) (narrow (by unfold subN four;omega) b)
  all_goals unfold leN; decide

theorem desk_law : DeskLaw := by
  refine ⟨(exact_law _ _ _).mpr ⟨8,?_,Nat.le_refl _,Nat.le_refl _⟩,?_⟩
  · exact show 8≤17 by decide
  · intro h
    obtain ⟨k,_,a,b⟩ := (exact_law _ _ _).mp h
    by_cases u : k ≤ 8
    · exact (Nat.not_succ_le_self (2^8)) (narrow u a)
    · exact (Nat.not_succ_le_self (2^8)) (narrow (by unfold subN seventeen;omega) b)

end Balance
