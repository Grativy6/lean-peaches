import Overlap

/-! Count distinct input pairs on a single clean transcript. The witness
    functions return canonical n-bit supplier and buyer selections. -/
namespace ThirdChoice
open Printer RunNames Overlap Overlap.Plan

abbrev Sheet := Nat → Nat → Nat
def allSheet (p : Sheet → Prop) := ∀ r, p r
def someSheet (p : Sheet → Prop) := ∃ r, p r
def timesN (i j : Nat) := i*j
def trits (n : Nat) := 3^n
def encode : Nat → Profile → Profile → Nat
  | 0, _, _ => 0
  | n+1, a, b => 3 * encode n a b + asN (a n) + 2 * asN (b n)
def nodeA (mask : Nat) (l r : Plan) :=
  askA (fun x => !(digit mask (pack 3 x))) (fun b => if b then r else l)
def nodeB (mask : Nat) (l r : Plan) :=
  askB (fun x => !(digit mask (pack 3 x))) (fun b => if b then r else l)
def pick (i a b c : Nat) := if i=0 then a else if i=1 then b else c
def leftSheet (q i : Nat) :=
  match q with
  | 0 => pick i 4 4 4
  | 3 => pick i 1 1 1
  | 5 => pick i 0 1 5
  | 11 => pick i 0 0 3
  | 15 => pick i 5 6 7
  | 17 => pick i 0 2 6
  | 19 => pick i 2 2 2
  | 27 => pick i 0 0 0
  | _ => 0
def rightSheet (q i : Nat) :=
  match q with
  | 0 => pick i 0 1 2
  | 3 => pick i 0 4 6
  | 5 => pick i 2 2 2
  | 11 => pick i 0 4 0
  | 15 => pick i 0 0 0
  | 17 => pick i 1 1 1
  | 19 => pick i 0 4 5
  | 27 => pick i 3 5 6
  | _ => 0

def OnPath : Nat → Plan → Nat → Nat → Nat → Prop :=
fun n t q a b => both (both (ltN a (power n)) (ltN b (power n)))
  (both (eqB (clear n (digit a) (digit b)) lit)
    (eqN (path t (digit a) (digit b)) q))

def Listed : Nat → Plan → Nat → Sheet → Sheet → Nat → Prop :=
fun n t m f g q => both
  (allN (fun i => implies (ltN i m) (OnPath n t q (f q i) (g q i))))
  (allN (fun i => allN (fun j => implies (ltN i m) (implies (ltN j m)
    (implies (eqN (f q i) (f q j)) (implies (eqN (g q i) (g q j)) (eqN i j)))))))

def Guaranteed : Nat → Plan → Nat → Sheet → Sheet → Prop :=
fun n t m f g => allProfile (fun a => allProfile (fun b => implies (eqB (clear n a b) lit)
  (Listed n t m f g (path t a b))))

def ExistsFloor : Nat → Nat → Prop :=
fun n m => somePlan (fun t => someSheet (fun f => someSheet (fun g =>
  both (Correct n t) (Guaranteed n t m f g))))

def FitLaw : Prop :=
allN (fun n => allProfile (fun a => allProfile (fun b =>
  implies (eqB (clear n a b) lit) (ltN (encode n a b) (trits n)))))

def SeparateLaw : Prop :=
allN (fun n => allProfile (fun a => allProfile (fun b => allProfile (fun c => allProfile (fun d =>
  implies (eqB (clear n a b) lit) (implies (eqB (clear n c d) lit)
    (implies (eqN (encode n a b) (encode n c d)) (both (Target n a c) (Target n b d)))))))))

def CeilingLaw : Prop :=
allN (fun n => allN (fun m => implies (ExistsFloor n m)
  (leN (timesN (power n) m) (trits n))))

def Tree : Plan :=
(nodeA 16
  (nodeB 15
    (leaf lit)
    (leaf off))
  (nodeB 6
    (nodeB 2
      (nodeA 101
        (nodeA 32
          (leaf off)
          (leaf lit))
        (leaf off))
      (nodeA 99
        (nodeA 35
          (leaf lit)
          (leaf off))
        (leaf off)))
    (nodeA 15
      (nodeA 6
        (nodeA 2
          (nodeB 81
            (leaf lit)
            (leaf off))
          (nodeB 49
            (leaf lit)
            (leaf off)))
        (nodeB 17
          (leaf lit)
          (nodeA 1
            (leaf lit)
            (leaf off))))
      (nodeB 112
        (leaf off)
        (nodeB 9
          (nodeB 1
            (leaf lit)
            (leaf off))
          (leaf off))))))

def DepthLaw : Prop :=
eqN (depth Tree) six

def VerdictLaw : Prop :=
Correct three Tree

def ThreeLaw : Prop :=
Guaranteed three Tree three leftSheet rightSheet

def TightLaw : Prop :=
both (ExistsFloor three three) (deny (ExistsFloor three four))

theorem fit_law : FitLaw := by
  intro n a b ok
  unfold eqB lit at ok
  unfold ltN trits
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [clear,Bool.and_eq_true] at ok
    obtain ⟨h,e⟩ := ok
    specialize ih h
    rw [encode,Nat.pow_succ]
    cases u : a n <;> cases v : b n <;> simp [asN,u,v] at * <;> omega

theorem separate_law : SeparateLaw := by
  intro n a b c d h k e
  unfold eqB lit at h k
  unfold eqN at e
  induction n with
  | zero => exact ⟨fun _ l => (Nat.not_lt_zero _ l).elim,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    rw [clear,Bool.and_eq_true] at h k
    obtain ⟨p,q⟩ := h
    obtain ⟨r,s⟩ := k
    rw [encode,encode] at e
    have bits : encode n a b = encode n c d ∧ a n = c n ∧ b n = d n := by
      cases x : a n <;> cases y : b n <;> cases u : c n <;> cases v : d n <;>
        simp [x,y,u,v,asN] at * <;> omega
    have old := ih p r bits.1
    constructor
    · intro i hi
      by_cases hit : i=n
      · subst i
        exact bits.2.1
      · exact old.1 i (by unfold ltN at *;omega)
    · intro i hi
      by_cases hit : i=n
      · subst i
        exact bits.2.2
      · exact old.2 i (by unfold ltN at *;omega)

private theorem number_match {n i j : Nat} (hi : ltN i (power n)) (hj : ltN j (power n))
    (e : Target n (digit i) (digit j)) : i=j := by
  have swap (k : Nat) (f g : Profile) (t : Target k f g) : pack k f = pack k g := by
    induction k generalizing f g with
    | zero => rfl
    | succ k ih =>
      have h := ih (fun i => f (i+1)) (fun i => g (i+1))
          (fun i e => t _ (Nat.succ_lt_succ e))
      rw [pack,pack,h,show f 0 = g 0 from t 0 (Nat.zero_lt_succ k)]
  exact (Eq.symm (number_law _ _ hi)).trans ((swap _ _ _ e).trans (number_law _ _ hj))

theorem ceiling_law : CeilingLaw := by
  intro n m existsFloor
  obtain ⟨t,f,g,valid,guarantee⟩ := existsFloor
  by_cases z : m = 0
  · simp [timesN,leN,z]
  have pos : 0 < m := by omega
  let q := fun k => path t (digit k) (invert (digit k))
  let A := fun i => f (q (i/m)) (i%m)
  let B := fun i => g (q (i/m)) (i%m)
  let tag := fun i => encode n (digit (A i)) (digit (B i))
  have on (i : Nat) : OnPath n t (q (i/m)) (A i) (B i) :=
    (guarantee _ _ (summary_law n (digit (i/m)))).1 _ (Nat.mod_lt _ pos)
  have fit : Fits (power n*m) (trits n) tag :=
    fun i _ => fit_law _ _ _ (on i).2.1
  have inj : Separate (power n*m) tag := by
    intro i j hi hj same
    have x := on i
    have y := on j
    have e := separate_law n _ _ _ _ x.2.1 y.2.1 same
    have a := number_match x.1.1 y.1.1 e.1
    have b := number_match x.1.2 y.1.2 e.2
    have w : q (i/m) = q (j/m) := by
      rw [←show path t (digit (A i)) (digit (B i)) = _ from x.2.2,a,b]
      exact y.2.2
    have r : i/m = j/m := distinct_law n t valid _ _
      ((Nat.div_lt_iff_lt_mul pos).mpr hi) ((Nat.div_lt_iff_lt_mul pos).mpr hj) w
    unfold A at a
    unfold B at b
    rw [w] at a b
    have rem : i%m=j%m := (guarantee _ _ (summary_law n (digit (j/m)))).2 _ _
      (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) a b
    unfold eqN
    exact (Nat.mod_add_div i m).symm.trans (by rw [r,rem,Nat.mod_add_div])
  exact (capacity_law _ _).mp ⟨tag,fit,(label_law _ _).mpr inj⟩

theorem depth_law : DepthLaw := by
  rfl

private def localRead (t : Plan) := ∀ a b c d : Profile,
    pack three a = pack three c → pack three b = pack three d →
    outcome t a b = outcome t c d ∧ path t a b = path t c d

private theorem base (x : Bool) : localRead (leaf x) :=
  fun _ _ _ _ _ _ => ⟨rfl,rfl⟩

private theorem atA (m : Nat) (l r : Plan) (p : localRead l) (q : localRead r) :
    localRead (nodeA m l r) := by
  intro a b c d e f
  unfold three at e
  simp only [nodeA,outcome,path,e]
  cases !(digit m (pack 3 c)) <;> simp [p _ _ _ _ e f,q _ _ _ _ e f]

private theorem atB (m : Nat) (l r : Plan) (p : localRead l) (q : localRead r) :
    localRead (nodeB m l r) := by
  intro a b c d e f
  unfold three at f
  simp only [nodeB,outcome,path,f]
  cases !(digit m (pack 3 d)) <;> simp [p _ _ _ _ e f,q _ _ _ _ e f]

private theorem stable : localRead Tree := by
  unfold Tree
  repeat first | apply base | apply atA | apply atB

private theorem sameClear (a b : Profile) (n : Nat) (h : n ≤ three) :
    clear n (digit (pack three a)) (digit (pack three b)) = clear n a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clear,clear,ih (by omega),
      show digit (pack three a) n = a n from (pack_law _ a).2 n h,
      show digit (pack three b) n = b n from (pack_law _ b).2 n h]

private theorem one_of_eight (n : Nat) (h : n < power three) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by
  change n < 8 at h
  omega

private def catalog (q : Nat) := [0,3,5,11,15,17,19,27].contains q

set_option maxHeartbeats 1500000 in
private theorem grid (i j : Nat) (a : i < power three) (b : j < power three) :
    outcome Tree (digit i) (digit j) = clear three (digit i) (digit j) ∧
    catalog (path Tree (digit i) (digit j)) = clear three (digit i) (digit j) := by
  rcases one_of_eight i a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases one_of_eight j b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem verdict_law : VerdictLaw := by
  intro a b
  have aa := (pack_law three a).1
  have bb := (pack_law three b).1
  have h := stable (digit (pack three a)) (digit (pack three b)) a b
    (number_law _ _ aa) (number_law _ _ bb)
  exact (h.1.symm.trans (grid _ _ aa bb).1).trans (sameClear a b _ (Nat.le_refl _))

private theorem choices (i : Nat) (h : ltN i three) : i=0 ∨ i=1 ∨ i=2 := by
  change i<3 at h
  omega

set_option maxHeartbeats 1500000 in
private theorem lookup (q : Nat) (h : catalog q = true) :
    Listed three Tree three leftSheet rightSheet q := by
  simp [catalog] at h
  constructor
  · intro i hi
    rcases choices i hi with rfl|rfl|rfl <;>
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold OnPath both ltN eqB eqN <;> decide
  · intro i j hi hj
    rcases choices i hi with rfl|rfl|rfl <;>
      rcases choices j hj with rfl|rfl|rfl <;>
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        unfold implies eqN <;> decide

theorem three_law : ThreeLaw := by
  intro a b ok
  apply lookup
  have aa := (pack_law three a).1
  have bb := (pack_law three b).1
  have h := stable (digit (pack three a)) (digit (pack three b)) a b
    (number_law _ _ aa) (number_law _ _ bb)
  rw [←h.2,(grid _ _ aa bb).2,sameClear _ _ _ (Nat.le_refl _)]
  exact ok

theorem tight_law : TightLaw := by
  refine ⟨⟨Tree,leftSheet,rightSheet,verdict_law,three_law⟩,?_⟩
  intro h
  exact (show ¬(32 ≤ 27) by decide) (ceiling_law three four h)

end ThirdChoice
