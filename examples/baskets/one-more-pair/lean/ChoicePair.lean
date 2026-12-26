import Overlap

/-! Keep at least one genuinely different pair behind each clear transcript.
    The protocol must depend only on the declared n terms. -/
namespace ChoicePair
open RunNames Printer Overlap Overlap.Plan

def xorB (x y : Bool) := x ^^ y
def select (w : Bool) (x y : Bool) := if w then x else y
def ifPlan (b : Bool) (x y : Plan) := if b then x else y
def relay (proj : Profile → Profile) : Nat → (Profile → Plan) → Plan
  | 0, finish => finish empty
  | k+1, finish => askA (fun x => proj x k)
     (fun v => relay proj k (fun z => finish (replaceAt z k v)))

def Scoped : Nat → Plan → Prop :=
fun n t => allProfile (fun a => allProfile (fun b => allProfile (fun c => allProfile (fun d =>
  implies (Target n a c) (implies (Target n b d)
    (eqN (path t a b) (path t c d)))))))

def Another : Nat → Plan → Profile → Profile → Prop :=
fun n t a b => someProfile (fun c => someProfile (fun d =>
  both (eqN (path t a b) (path t c d)) (deny (both (Target n a c) (Target n b d)))))

def Always : Nat → Plan → Prop :=
fun n t => allProfile (fun a => allProfile (fun b =>
  implies (eqB (clear n a b) lit) (Another n t a b)))

def Protect : Nat → Plan → Prop :=
fun n t => both (Correct n t) (both (Scoped n t) (Always n t))

def CanProtect : Nat → Nat → Prop :=
fun n bits => somePlan (fun t => both (leN (depth t) bits) (Protect n t))

def Mask : Nat → Profile → Profile :=
fun k a i => xorB (a i) (a k)

def Rebuild : Nat → Profile → Bool → Profile :=
fun k z v i => select (sameN i k) v (xorB (z i) v)

def LastTwo : Nat → Profile → Plan :=
fun k z => ifPlan (clear k z full)
  (askB (fun b => clear (successor k) full b) (fun noTerms =>
    ifPlan noTerms (leaf lit) (askA (fun a => notB (a k)) (fun bit => leaf bit))))
  (askA (fun a => a k) (fun v =>
    askB (clear (successor k) (Rebuild k z v)) (fun bit => leaf bit)))

def Covers : Nat → Plan :=
fun k => relay (Mask k) k (LastTwo k)

def RebuildLaw : Prop :=
allN (fun k => allProfile (fun a => allProfile (fun z => implies (Target k z (Mask k a))
  (Target (successor k) (Rebuild k z (a k)) a))))

def ValidLaw : Prop :=
allN (fun k => both (Correct (successor k) (Covers k)) (Scoped (successor k) (Covers k)))

def ShortLaw : Prop :=
allN (fun k => leN (depth (Covers k)) (successor (successor k)))

def PrivacyLaw : Prop :=
allN (fun k => Always (successor (successor k)) (Covers (successor k)))

def LimitLaw : Prop :=
allN (fun n => allPlan (fun t => implies (Correct n t)
  (both (allProfile (fun a => allProfile (fun b =>
      implies (eqN (path t full empty) (path t a b)) (Target n b empty))))
    (allProfile (fun a => allProfile (fun b =>
      implies (eqN (path t empty full) (path t a b)) (Target n a empty)))))))

def SmallLaw : Prop :=
allPlan (fun t => both (deny (Protect zero t)) (deny (Protect one t)))

def ExactLaw : Prop :=
allN (fun n => allN (fun b =>
  iffP (CanProtect n b) (both (leN two n) (ltN n b))))

def DeskLaw : Prop :=
both (CanProtect seventeen (successor seventeen)) (deny (CanProtect seventeen seventeen))

theorem rebuild_law : RebuildLaw := by
  intro k a z e i hi
  change i < k + 1 at hi
  unfold eqB Rebuild sameN select
  by_cases b : i=k
  · simp [b]
  · have h : z i = xorB (a i) (a k) := e i (by unfold ltN;omega)
    simp only [b,decide_false,Bool.false_eq_true,ite_false,h]
    cases a i <;> cases a k <;> rfl

private theorem flip (x y : Bool) : xorB (!x) (!y) = xorB x y := by
  cases x <;> cases y <;> rfl

private theorem steady {k : Nat} {a z : Profile} (p : Target k z (Mask k a))
    (h : clear k z full = true) (i : Nat) (hi : i<k+1) : a i = a k := by
  by_cases e : i=k
  · rw [e]
  · have lt : i<k := by omega
    have w : xorB (a i) (a k) ≠ true := fun c => by
      have bad := (check_law k z full).mp h i lt (Eq.trans (p i lt) c)
      cases bad
    cases b : a i <;> cases c : a k <;> first | rfl | (rw [b,c] at w; exact (w rfl).elim)

private theorem equal_clear (n : Nat) (a b c d : Profile)
    (e : Target n a c) (f : Target n b d) : clear n a b = clear n c d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clear,clear,show a n = c n from e n (Nat.lt_succ_self n),
      show b n = d n from f n (Nat.lt_succ_self n),
      ih (fun _ h => e _ (Nat.lt_succ_of_lt h)) (fun _ h => f _ (Nat.lt_succ_of_lt h))]

private theorem same (n : Nat) (a : Profile) : Target n a a := fun _ _ => rfl

private theorem zero_left (n : Nat) (b : Profile) : clear n empty b = true :=
  (check_law _ _ _).mpr (fun _ _ h => by cases h)

private theorem done_right (n : Nat) (a : Profile) : clear n a empty = true :=
  (check_law _ _ _).mpr (fun _ _ _ => rfl)

private theorem clean (n : Nat) (b : Profile) : clear n full b = true ↔ Target n b empty :=
  ⟨fun h i hi => (check_law _ _ _).mp h i hi rfl,
    fun t => (check_law _ _ _).mpr (fun i h _ => t i h)⟩

private theorem extend (k : Nat) (z x : Profile) (e : Target k z x) :
    Target (k+1) (replaceAt z k (x k)) x := by
  intro i hi
  unfold ltN at hi
  unfold replaceAt
  split
  · next t => rw [t];rfl
  · exact e i (by unfold ltN;omega)

private theorem relay_answer (f : Profile → Profile) (k : Nat) (finish : Profile → Plan)
    (a b : Profile) (v : Bool)
    (h : ∀ z, Target k z (f a) → outcome (finish z) a b = v) :
    outcome (relay f k finish) a b = v := by
  induction k generalizing finish with
  | zero => exact h _ (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  | succ k ih =>
    rw [relay,outcome]
    exact ih _ (fun z p => h _ (extend _ _ _ p))

private theorem relay_same (f : Profile → Profile) (k : Nat) (finish : Profile → Plan)
    (a b c d : Profile) (e : Target k (f a) (f c))
    (h : ∀ z, Target k z (f a) → path (finish z) a b = path (finish z) c d) :
    path (relay f k finish) a b = path (relay f k finish) c d := by
  induction k generalizing finish with
  | zero => exact h _ (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  | succ k ih =>
    have v : f a k = f c k := e k (Nat.lt_succ_self k)
    rw [relay,path,path,←v,ih _ (fun _ b => e _ (Nat.lt_succ_of_lt b))
      (fun z p => h _ (extend _ _ _ p))]

theorem valid_law : ValidLaw := by
  intro k
  constructor
  · intro a b
    unfold eqB Covers
    apply relay_answer
    intro z p
    unfold LastTwo ifPlan
    split
    · next h =>
      simp only [outcome]
      have align := steady p h
      have t : Target (successor k) a (fun _ => a k) := fun i hi => align i hi
      rw [equal_clear _ _ _ _ _ t (same _ b)]
      cases v : a k
      · rw [show clear (successor k) (fun _ => false) b = true from zero_left _ _]
        split <;> simp [outcome,v,notB,lit]
      · change _ = clear (successor k) full b
        split <;> simp_all [outcome,notB,lit]
    · exact equal_clear _ _ _ _ _ (rebuild_law k a z p) (same _ b)
  · intro a b c d h g
    have v : a k = c k := h k (Nat.lt_succ_self k)
    apply relay_same
    · intro i hi
      have w : a i = c i := h i (Nat.lt_succ_of_lt hi)
      simp only [eqB,Mask,w,v]
    · intro z _
      unfold LastTwo ifPlan
      split
      · have u := equal_clear (successor k) full b full d (same _ _) g
        rw [path,path,u]
        cases clear (successor k) full d <;>
          simp only [Bool.false_eq_true,ite_false,ite_true,path,v]
      · simp only [path,v,equal_clear _ (Rebuild k z (c k)) b _ d (same _ _) g]

private theorem relay_depth (k : Nat) (f : Profile → Profile) (finish : Profile → Plan)
    (h : ∀ z, depth (finish z) ≤ 2) : depth (relay f k finish) ≤ k+2 := by
  induction k generalizing finish with
  | zero => exact h _
  | succ k ih =>
    have a := ih (fun z => finish (replaceAt z k true)) (fun _ => h _)
    have b := ih (fun z => finish (replaceAt z k false)) (fun _ => h _)
    rw [relay,depth]
    omega

theorem short_law : ShortLaw := by
  intro k
  apply relay_depth
  intro z
  unfold LastTwo ifPlan
  split <;> exact Nat.le_refl 2

private theorem different_reply (n : Nat) (a b : Profile)
    (proper : ¬ Target n a full) :
    ∃ d, clear n a d = true ∧ ¬Target n b d := by
  by_cases blank : Target n b empty
  · refine ⟨invert a,summary_law n a,?_⟩
    intro eq
    apply proper
    intro i hi
    have bad : (!a i) = false := Eq.trans (Eq.symm (eq i hi)) (blank i hi)
    cases e : a i <;> first | rfl | simp [e] at bad
  · exact ⟨empty,done_right _ _,blank⟩

theorem privacy_law : PrivacyLaw := by
  intro m a b ok
  let k := successor m
  let n := successor k
  change clear n a b = true at ok
  change Another n (Covers k) a b
  have classEq (z : Profile) (p : Target k z (Mask k a)) :
      clear k z full = clear k (Mask k a) full := equal_clear _ _ _ _ _ p (same _ _)
  cases h : clear k (Mask k a) full
  · have proper : ¬Target n a full := by
      intro t
      have q : Target k (Mask k a) empty := by
        intro i hi
        have r : a i = true := t i (Nat.lt_succ_of_lt hi)
        have s : a k = true := t k (Nat.lt_succ_self _)
        unfold eqB Mask
        rw [r,s]
        rfl
      have v := (classEq empty (fun i hi => Eq.symm (q i hi))).symm.trans
        (zero_left _ _)
      rw [h] at v
      cases v
    obtain ⟨d,e,u⟩ := different_reply n a b proper
    refine ⟨a,d,relay_same (Mask k) k (LastTwo k) _ _ _ _ (same k _) ?_,fun w => u w.2⟩
    intro z p
    have x := (classEq z p).trans h
    have c (y : Profile) := equal_clear n _ _ _ _ (rebuild_law k a z p) (same _ y)
    unfold n at c ok e
    simp only [LastTwo,ifPlan,x,Bool.false_eq_true,ite_false,path,c,ok,e]
  · cases y : clear n full b
    · let d : Profile := fun i => if i=0 then !b 0 else true
      have q : clear n full d = false := by
        cases e : clear n full d with
        | false => rfl
        | true =>
          have wrong : true = false := (clean _ _).mp e 1
            (show 1 < m+1+1 by omega)
          cases wrong
      refine ⟨a,d,relay_same (Mask k) k (LastTwo k) _ _ _ _ (same k _) ?_,?_⟩
      · intro z p
        have x := (classEq z p).trans h
        unfold n at y q
        simp only [LastTwo,ifPlan,x,ite_true,path,y,q,Bool.false_eq_true,ite_false]
      · intro u
        have r : b 0 = !b 0 := u.2 0 (Nat.zero_lt_succ _)
        cases w : b 0 <;> simp [w] at r
    · refine ⟨invert a,b,relay_same (Mask k) k (LastTwo k) _ _ _ _ ?_ ?_,?_⟩
      · exact fun i _ => Eq.symm (flip (a i) (a k))
      · intro z p
        have x := (classEq z p).trans h
        unfold n at y
        simp only [LastTwo,ifPlan,x,ite_true,path,y]
      · intro w
        have e : a 0 = !a 0 := w.1 0 (Nat.zero_lt_succ _)
        cases u : a 0 <;> simp [u] at e

theorem limit_law : LimitLaw := by
  intro n t h
  constructor
  · intro a b e
    have p := (rectangle_law _ _ _ _ _ e).1
    have yes : outcome t full empty = lit := Eq.trans (h full empty) (done_right _ _)
    have v := (rectangle_law _ _ _ _ _ p).2
    exact (clean _ _).mp (Eq.trans (Eq.symm (h full b)) (Eq.trans v yes))
  · intro a b e
    have p := (rectangle_law _ _ _ _ _ (Eq.symm e)).1
    have yes : outcome t empty full = lit := Eq.trans (h empty full) (zero_left _ _)
    have v := (rectangle_law _ _ _ _ _ (Eq.trans p (Eq.symm e))).2
    have ok := (check_law n a full).mp (Eq.trans (Eq.symm (h a full)) (Eq.trans v yes))
    intro i hi
    cases r : a i
    · rfl
    · have bad := ok i hi r
      cases bad

private theorem singleton (x y : Profile) (e : x 0 = y 0) : Target one x y := by
  intro i hi
  change i < 1 at hi
  have z : i=0 := by omega
  subst i
  exact e

theorem small_law : SmallLaw := by
  intro t
  constructor
  · rintro ⟨_,_,room⟩
    obtain ⟨c,d,_,ne⟩ := room empty empty rfl
    exact ne ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  · rintro ⟨h,scope,room⟩
    obtain ⟨a,b,e,ne⟩ := room full empty rfl
    obtain ⟨c,d,f,nf⟩ := room empty full rfl
    have y := (limit_law _ _ h).1 a b e
    have z := (limit_law _ _ h).2 c d f
    have q : Target one a empty := by
      cases u : a 0
      · exact singleton _ _ u
      · exact (ne ⟨singleton _ _ u.symm,fun i hi => Eq.symm (y i hi)⟩).elim
    have r : Target one d empty := by
      cases u : d 0
      · exact singleton _ _ u
      · exact (nf ⟨fun i hi => Eq.symm (z i hi),singleton _ _ u.symm⟩).elim
    have m := Eq.trans e (scope _ _ _ _ q y)
    have v := Eq.trans f (scope _ _ _ _ z r)
    have bad : true = false := (limit_law _ _ h).1 empty full
      (Eq.trans m (Eq.symm v)) 0 (Nat.lt_succ_self _)
    cases bad

theorem exact_law : ExactLaw := by
  intro n b
  constructor
  · rintro ⟨t,d,h⟩
    cases n with
    | zero => exact ((small_law t).1 h).elim
    | succ k =>
      have h₂ : 2 ≤ k+1 := by
        cases k with
        | zero => exact ((small_law t).2 h).elim
        | succ k => omega
      exact ⟨h₂,(cost_law k b).mp ⟨t,d,h.1⟩⟩
  · rintro ⟨low,hi⟩
    change 2 ≤ n at low
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m =>
        exact ⟨Covers (m+1),Nat.le_trans (short_law _) hi,
          (valid_law _).1,(valid_law _).2,privacy_law m⟩

theorem desk_law : DeskLaw := by
  exact ⟨(exact_law _ _).mpr ⟨show 2 ≤ 17 by decide,Nat.lt_succ_self _⟩,
    fun h => Nat.lt_irrefl 17 ((exact_law _ _).mp h).2⟩

end ChoicePair
