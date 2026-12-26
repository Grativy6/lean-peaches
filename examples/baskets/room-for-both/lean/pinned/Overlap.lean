import Printer

/-! Two private checklists, deterministic public conversation. A question
    inspects just the indicated party's input. Each edge transmits one bit.
    Terminal verdicts are public. The tree and all labels are fixed first. -/
namespace Overlap
open RunNames Printer

inductive Plan where
  | leaf (answer : Bool)
  | askA (bit : Profile → Bool) (next : Bool → Plan)
  | askB (bit : Profile → Bool) (next : Bool → Plan)
open Plan
def allPlan (p : Plan → Prop) := ∀ t, p t
def somePlan (p : Plan → Prop) := ∃ t, p t
def someProfile (p : Profile → Prop) := ∃ x, p x
def empty : Profile := fun _ => false
def full : Profile := fun _ => true
def invert (a : Profile) : Profile := fun i => !a i
def replaceAt (a : Profile) (i : Nat) (v : Bool) : Profile :=
  fun j => if j = i then v else a j
def depth : Plan → Nat
  | leaf _ => 0
  | askA _ k | askB _ k => 1 + max (depth (k false)) (depth (k true))
def outcome : Plan → Profile → Profile → Bool
  | leaf y, _, _ => y
  | askA f k, a, b => outcome (k (f a)) a b
  | askB f k, a, b => outcome (k (f b)) a b
def path : Plan → Profile → Profile → Nat
  | leaf _, _, _ => 0
  | askA f k, a, b => 2 * path (k (f a)) a b + asN (f a)
  | askB f k, a, b => 2 * path (k (f b)) a b + asN (f b)
def clear : Nat → Profile → Profile → Bool
  | 0, _, _ => true
  | k+1, a, b => clear k a b && !(a k && b k)
def tell : Nat → (Profile → Plan) → Plan
  | 0, finish => finish empty
  | k+1, finish => askA (fun a => a k)
      (fun v => tell k (fun z => finish (replaceAt z k v)))
def copied : Nat → Profile → Profile
  | 0, _ => empty
  | k+1, a => replaceAt (copied k a) k (a k)

def Correct : Nat → Plan → Prop :=
fun n t => allProfile (fun a => allProfile (fun b => eqB (outcome t a b) (clear n a b)))

def Feasible : Nat → Nat → Prop :=
fun n bits => somePlan (fun t => both (leN (depth t) bits) (Correct n t))

def PossibleA : Plan → Nat → Nat → Prop :=
fun t r i => someProfile (fun a => someProfile (fun b =>
  both (eqN (path t a b) r) (eqB (a i) lit)))

def CheckLaw : Prop :=
allN (fun n => allProfile (fun a => allProfile (fun b =>
  iffP (eqB (clear n a b) lit)
    (allN (fun i => implies (ltN i n) (implies (eqB (a i) lit) (eqB (b i) off)))))))

def SummaryLaw : Prop :=
allN (fun n => allProfile (fun a => eqB (clear n a (invert a)) lit))

def RectangleLaw : Prop :=
allPlan (fun t => allProfile (fun a => allProfile (fun b =>
  allProfile (fun c => allProfile (fun d =>
    implies (eqN (path t a b) (path t c d))
      (both (eqN (path t a d) (path t a b)) (eqB (outcome t a b) (outcome t c d))))))))

def CutLaw : Prop :=
allN (fun n => allPlan (fun t => implies (Correct n t)
  (allProfile (fun a => allProfile (fun b => implies (eqB (outcome t a b) lit)
    (allN (fun i => implies (ltN i n)
      (both (implies (eqB (a i) lit) (PossibleA t (path t a b) i))
            (implies (PossibleA t (path t a b) i) (eqB (b i) off))))))))))

def LeakLaw : Prop :=
allN (fun n => allPlan (fun t => implies (Correct n t)
  (allProfile (fun a => allN (fun i => implies (ltN i n)
    (iffP (PossibleA t (path t a (invert a)) i) (eqB (a i) lit)))))))

def DistinctLaw : Prop :=
allN (fun n => allPlan (fun t => implies (Correct n t)
  (Separate (power n) (fun v => path t (digit v) (invert (digit v))))))

def DepthLaw : Prop :=
allN (fun k => allPlan (fun t => implies (Correct (successor k) t)
  (ltN (power (successor k)) (power (depth t)))))

def SendAll : Nat → Plan :=
fun n => tell n (fun a => askB (clear n a) (fun v => leaf v))

def SendLaw : Prop :=
allN (fun n => both (eqN (depth (SendAll n)) (successor n)) (Correct n (SendAll n)))

def CostLaw : Prop :=
allN (fun k => allN (fun bits =>
  iffP (Feasible (successor k) bits) (ltN (successor k) bits)))

def ZeroLaw : Prop :=
Feasible zero zero

def DeskLaw : Prop :=
both (Feasible seventeen (successor seventeen)) (deny (Feasible seventeen seventeen))

theorem check_law : CheckLaw := by
  intro n a b
  unfold eqB lit iffP allN implies ltN off
  induction n with
  | zero =>
    exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,fun _ => rfl⟩
  | succ k ih =>
    rw [clear,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨ok,last⟩ i hi e
      by_cases hit : i = k
      · subst i
        cases v : b k <;> first | rfl | simp [e,v] at last
      · exact ok i (by omega) e
    · intro h
      refine ⟨fun i hi => h i (by omega),?_⟩
      cases v : a k
      · rfl
      · rw [h k (Nat.lt_succ_self k) v]
        rfl

theorem summary_law : SummaryLaw := by
  intro n a
  apply (check_law _ _ _).mpr
  intro i _ eq
  unfold eqB invert off
  rw [show a i = true from eq]
  rfl

private theorem split_bit {a b : Nat} {x y : Bool} (e : 2*a+asN x = 2*b+asN y) :
    x=y ∧ a=b := by
  cases x <;> cases y <;> simp [asN] at * <;> omega

theorem rectangle_law : RectangleLaw := by
  intro p
  induction p with
  | leaf y => exact fun _ _ _ _ _ => ⟨rfl,rfl⟩
  | askA f k ih =>
    intro a b c d e
    simp only [eqN,path] at e
    obtain ⟨s,m⟩ := split_bit e
    rw [←s] at m
    obtain ⟨u,v⟩ := ih (f a) a b c d m
    unfold eqN at u
    unfold eqB at v
    simp only [both,eqN,eqB,path,outcome,←s,u,v,and_self]
  | askB f k ih =>
    intro a b c d e
    simp only [eqN,path] at e
    obtain ⟨s,m⟩ := split_bit e
    rw [←s] at m
    obtain ⟨u,v⟩ := ih (f b) a b c d m
    unfold eqN at u
    unfold eqB at v
    simp only [both,eqN,eqB,path,outcome,←s,u,v,and_self]

theorem cut_law : CutLaw := by
  intro n t valid a b ok i hi
  constructor
  · exact fun e => ⟨a,b,rfl,e⟩
  · rintro ⟨c,d,e,k⟩
    obtain ⟨p,r⟩ := rectangle_law t c d a b e
    have good : clear n c b = lit := by
      exact (Eq.symm (valid c b)).trans (Eq.trans
        (rectangle_law _ _ _ _ _ p).2 (Eq.trans r ok))
    exact (check_law n c b).mp good i hi k

theorem leak_law : LeakLaw := by
  intro n t valid a i hi
  have ok : outcome t a (invert a) = lit := Eq.trans (valid _ _) (summary_law n a)
  obtain ⟨into,fromCut⟩ := cut_law n t valid a (invert a) ok i hi
  refine ⟨?_,into⟩
  intro h
  have e : (!a i) = false := fromCut h
  cases k : a i <;> first | rfl | simp [k] at e

theorem distinct_law : DistinctLaw := by
  intro n t valid i j hi hj e
  change path t (digit i) (invert (digit i)) = path t (digit j) (invert (digit j)) at e
  have same (k : Nat) (hk : k<n) : digit i k = digit j k := by
    have a := leak_law n t valid (digit i) k hk
    have b := leak_law n t valid (digit j) k hk
    rw [e] at a
    have v : (digit i k = true) ↔ digit j k = true := Iff.trans a.symm b
    cases x : digit i k <;> cases y : digit j k <;> first | rfl | simp [x,y] at v
  have congr (m : Nat) (f g : Profile) (h : ∀ k, k<m → f k = g k) :
      pack m f = pack m g := by
    induction m generalizing f g with
    | zero => rfl
    | succ m ih =>
      rw [pack,pack,h 0 (by omega),ih _ (fun k => g (k+1)) (fun k hk => h _ (by omega))]
  exact (Eq.symm (number_law n i hi)).trans ((congr _ _ _ same).trans (number_law _ _ hj))

private theorem bounded (t : Plan) (a b : Profile) : path t a b < 2^depth t := by
  have branch (k : Bool → Plan) (v : Bool)
      (ih : ∀ x, path (k x) a b < 2^depth (k x)) :
      2 * path (k v) a b + asN v < 2^(1 + max (depth (k false)) (depth (k true))) := by
    have hi : depth (k v) ≤ max (depth (k false)) (depth (k true)) := by
      cases v <;> omega
    have j := Nat.lt_of_lt_of_le (ih v) (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hi)
    rw [Nat.add_comm 1, Nat.pow_succ]
    cases h : v <;> simp [asN] <;> rw [h] at j <;> omega
  induction t with
  | leaf _ => exact Nat.zero_lt_one
  | askA f k ih => exact branch k (f a) ih
  | askB f k ih => exact branch k (f b) ih

theorem depth_law : DepthLaw := by
  intro k t valid
  let n := k+1
  let cleanPath := fun j => path t (digit j) (invert (digit j))
  let fail := path t full full
  have different (i : Nat) : cleanPath i ≠ fail := by
    intro e
    have yes : outcome t (digit i) (invert (digit i)) = lit :=
      Eq.trans (valid _ _) (summary_law n (digit i))
    have all : clear n full full = lit := Eq.trans (Eq.symm (valid full full))
      (Eq.trans (Eq.symm (rectangle_law t _ _ _ _ e).2) yes)
    have f : true = false := (check_law n full full).mp all 0 (Nat.zero_lt_succ k) rfl
    cases f
  let encode := fun i => if i < power n then cleanPath i else fail
  have fits : Fits (power n + 1) (power (depth t)) encode := by
    intro i _
    unfold encode
    split
    · exact bounded t _ _
    · exact bounded t full full
  have inj : Separate (power n + 1) encode := by
    intro i j hi hj e
    unfold eqN encode at e
    unfold ltN at hi hj
    split at e <;> split at e
    · exact distinct_law n t valid i j (by assumption) (by assumption) e
    · exact (different _ e).elim
    · exact (different _ e.symm).elim
    · unfold eqN
      omega
  exact (capacity_law _ _).mp ⟨encode,fits,(label_law _ _).mpr inj⟩

private theorem tell_depth (n m : Nat) (finish : Profile → Plan) (h : ∀ a, depth (finish a)=m) :
    depth (tell n finish) = n+m := by
  induction n generalizing finish with
  | zero => simpa [tell] using h empty
  | succ n ih =>
    rw [tell,depth]
    rw [ih _ (fun _ => h _),ih _ (fun _ => h _)]
    omega

private theorem transmitted (n : Nat) (finish : Profile → Plan) (a b : Profile) :
    outcome (tell n finish) a b = outcome (finish (copied n a)) a b := by
  induction n generalizing finish with
  | zero => rfl
  | succ n ih => rw [tell,outcome,ih]; rfl

private theorem delivered (n : Nat) (a : Profile) (i : Nat) (h : i<n) : copied n a i=a i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [copied,replaceAt]
    split
    · next e => rw [e]
    · exact ih (by omega)

theorem send_law : SendLaw := by
  intro n
  constructor
  · exact tell_depth n 1 _ (fun _ => rfl)
  · intro a b
    unfold eqB SendAll
    rw [transmitted,outcome,outcome]
    have eq (m : Nat) (k : m ≤ n) : clear m (copied n a) b = clear m a b := by
      induction m with
      | zero => rfl
      | succ m ih => rw [clear,clear,ih (by omega),delivered n a m (by omega)]
    exact eq _ (Nat.le_refl _)

theorem cost_law : CostLaw := by
  intro k bits
  constructor
  · rintro ⟨t,d,r⟩
    have low : 2^(k+1) < (2:Nat)^depth t := depth_law k t r
    by_cases e : bits ≤ k+1
    · exact (Nat.not_lt_of_ge
        (Nat.pow_le_pow_right (by decide) (Nat.le_trans d e)) low).elim
    · exact Nat.lt_of_not_ge e
  · intro h
    exact ⟨SendAll (k+1),show depth (SendAll (k+1)) ≤ bits from
      (show depth (SendAll (k+1)) = k+1+1 from (send_law _).1) ▸ h,(send_law _).2⟩

theorem zero_law : ZeroLaw := by
  exact ⟨leaf true,Nat.le_refl _,fun _ _ => rfl⟩

theorem desk_law : DeskLaw := by
  exact ⟨(cost_law 16 _).mpr (Nat.lt_succ_self 17),
    fun h => Nat.lt_irrefl 17 ((cost_law 16 _).mp h)⟩

end Overlap
