import AtCenter

/- A question reads any one bit of the natural allowance. A later question may
   depend on all previous answers. Leaves may stop early. -/
namespace Adaptive
open AtCenter Stripes.Reentry
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def turn (i x : ℕ) := x ^^^ 2^i
def low (n x : ℕ) := x % 2^n
def force (i : ℕ) (b : Bool) (x : ℕ) := if x.testBit i = b then x else turn i x
def point (a n x : ℕ) : Bool := low n x == low n a

theorem sameBit (i x : ℕ) : (turn i x).testBit i = !x.testBit i := by
  simp [turn, Nat.testBit_xor]

theorem outside (i j x : ℕ) (h : i ≠ j) : (turn i x).testBit j = x.testBit j := by
  simp [turn, Nat.testBit_xor,h]

theorem fixed (i x : ℕ) : low i (turn i x) = low i x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : i = j
  · subst j; simp [low,Nat.testBit_mod_two_pow]
  simp [low,Nat.testBit_mod_two_pow,outside i j x h]

theorem next (i x y : ℕ) :
    low (i+1) x = low (i+1) y ↔ low i x = low i y ∧ x.testBit i = y.testBit i := by
  constructor
  · intro h
    have r (z : ℕ) : low i (low (i+1) z) = low i z :=
      Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow _ (by omega))
    have s (z : ℕ) : (low (i+1) z).testBit i = z.testBit i := by
      simp [low, Nat.testBit_mod_two_pow]
    exact ⟨(r x).symm.trans ((congrArg (low i) h).trans (r y)),
      (s x).symm.trans ((congrArg (fun z => z.testBit i) h).trans (s y))⟩
  · rintro ⟨h,t⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rcases lt_trichotomy j i with u|u|u
    · have m := congrArg (fun z => Nat.testBit z j) h
      simp [low, Nat.testBit_mod_two_pow, u] at m
      simp [low, Nat.testBit_mod_two_pow, Nat.le_of_lt u, m]
    · subst j; simp [low, Nat.testBit_mod_two_pow, t]
    · simp [low, Nat.testBit_mod_two_pow, Nat.not_le_of_gt u]

/-- Decision trees of height at most d. Repeated and arbitrarily high bits are allowed. -/
inductive Reads : ℕ → (ℕ → Bool) → Prop where
| stop {d f} (b : Bool) (h : ∀ x, f x = b) : Reads d f
| ask {d f} (i : ℕ) (u v : ℕ → Bool) (a : Reads d u) (b : Reads d v)
    (h : ∀ x : ℕ, f x = if x.testBit i then u x else v x) : Reads (d+1) f

theorem upper {n : ℕ} {f : ℕ → Bool} (h : ∀ x y, low n x = low n y → f x = f y) :
    Reads n f := by
  induction n generalizing f with
  | zero => exact .stop (f 0) (fun x => h x 0 (by simp [low,Nat.mod_one]))
  | succ i ih =>
    have flat (b : Bool) : Reads i (fun x => f (force i b x)) := by
      apply ih
      intro x y s
      apply h
      rw [next]
      have pin (z : ℕ) : (force i b z).testBit i = b := by
        unfold force; split
        · assumption
        · rw [sameBit]; cases b <;> grind
      have old (z : ℕ) : low i (force i b z) = low i z := by
        unfold force; split <;> simp [fixed]
      rw [old, old, pin, pin]
      exact ⟨s,rfl⟩
    apply Reads.ask i _ _ (flat true) (flat false)
    intro x
    cases h : x.testBit i <;> simp [force,h]

/-- Parity of the answers on the cube of independent toggles. -/
def cube : List ℕ → (ℕ → Bool) → ℕ → Bool
  | [], f, x => f x
  | i::l, f, x => cube l f x ^^ cube l f (turn i x)

theorem shuffle (i : ℕ) (a b : List ℕ) (f : ℕ → Bool) (x : ℕ) :
    cube (a ++ i::b) f x = (cube (a ++ b) f x ^^ cube (a ++ b) f (turn i x)) := by
  induction a generalizing x with
  | nil => rfl
  | cons j a ih =>
    have c : turn i (turn j x) = turn j (turn i x) := by
      simp only [turn, Nat.xor_assoc, Nat.xor_comm (2^j) (2^i)]
    simp only [List.cons_append,cube,ih,c]
    exact (show ∀ p q r s : Bool, ((p ^^ q) ^^ (r ^^ s)) = ((p ^^ r) ^^ (q ^^ s)) from
      fun p q r s => by cases p <;> cases q <;> cases r <;> cases s <;> rfl) _ _ _ _

theorem restrictCube {i : ℕ} {f u v : ℕ → Bool}
    (h : ∀ x : ℕ, f x = if x.testBit i then u x else v x)
    (l : List ℕ) (e : i ∉ l) (x : ℕ) :
    cube l f x = if x.testBit i then cube l u x else cube l v x := by
  induction l generalizing x with
  | nil => exact h x
  | cons j l ih =>
    simp at e
    simp only [cube,ih e.2,outside j i x (Ne.symm e.1)]
    split <;> rfl

theorem vanish {d : ℕ} {f : ℕ → Bool} (hf : Reads d f)
    (l : List ℕ) (nd : l.Nodup) (big : d < l.length) (x : ℕ) : cube l f x = false := by
  induction hf generalizing l x with
  | @stop n f b h =>
    have flat (s : List ℕ) (a y : ℕ) : cube s f a = cube s f y := by
      induction s generalizing a y with
      | nil => simp [cube,h]
      | cons i s ih => rw [cube,cube,ih a y,ih (turn i a) (turn i y)]
    cases l with
    | nil => simp at big
    | cons i l => rw [cube,flat l x (turn i x)]; simp
  | @ask n f i u v a b h iu iv =>
    have step (s : List ℕ) (ns : s.Nodup) (size : n<s.length)
        (miss : i ∉ s) (y : ℕ) : cube s f y = false := by
      rw [restrictCube h s miss,iu s ns size,iv s ns size]; simp
    by_cases m : i ∈ l
    · obtain ⟨p,q,rfl⟩ := List.append_of_mem m
      rw [shuffle]
      obtain ⟨u₁,w⟩ := List.nodup_cons.mp (List.nodup_middle.mp nd)
      have z : n < (p++q).length := by simp at big ⊢; omega
      rw [step _ w z u₁,step _ w z u₁];rfl
    exact step l nd (by omega) m x

theorem peel (l : List ℕ) (i : ℕ) (f : ℕ → Bool) (x : ℕ) :
    cube (l++[i]) f x = cube l (fun z => f z ^^ f (turn i z)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append,cube,ih]

theorem pointStep (a n x : ℕ) :
    (point a (n+1) x ^^ point a (n+1) (turn n x)) = point a n x := by
  have p (z : ℕ) : point a (n+1) z = (point a n z && (z.testBit n == a.testBit n)) := by
    rw [Bool.eq_iff_iff]
    simp [point,next]
  have r : point a n (turn n x) = point a n x := by unfold point;rw [fixed]
  rw [p,p,r,sameBit]
  cases point a n x <;> cases x.testBit n <;> cases a.testBit n <;> rfl

theorem fullPoint (a n x : ℕ) : cube (List.range n) (point a n) x = true := by
  induction n with
  | zero => simp [cube,point,low,Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, peel, show (fun z => point a (n+1) z ^^ point a (n+1) (turn n z))
        = point a n from funext (pointStep a n)]
    exact ih

open scoped Classical
noncomputable def blink (x : ℕ) : Bool := decide (∃ q, 8 ≤ q ∧ reports x q 2)

theorem actual (x : ℕ) : blink x = true ↔ ∃ q, 8 ≤ q ∧ reports x q 2 := by
  simp [blink]

theorem agree (s : ℕ) {x y : ℕ} (h : low s x = low s y)
    (p : ℕ) (l : p ≤ s) : low p x = low p y := by
  unfold low at *
  rw [← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 l), h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)]

theorem pay (x q : ℕ) (h : 8 ≤ q) : reports x q 2 ↔ Found x q := by
  simpa [iffP,either,both,eqN] using every_law x q h 2

theorem rest (x y q : ℕ) (e : low 74 x = low 74 y) (u : q ≠ 70) (h : 8 ≤ q) :
    reports x q 2 ↔ reports y q 2 := by
  rw [pay x q h, pay y q h]
  have w (d : ℕ) (l : d ≤ 74) : x % 2^d = y % 2^d := agree 74 e d l
  simp only [Found, either, cell, show ¬70=q from Ne.symm u, false_and, false_or,
    w 9 (by decide), w 10 (by decide), w 11 (by decide), w 13 (by decide),
    w 15 (by decide), w 17 (by decide), w 18 (by decide), w 74 (by decide)]

theorem special (x : ℕ) : reports x 70 2 ↔ low 74 x = evenX ∧ low 76 x ≠ evenX := by
  rw [pay x 70 (by decide),table x 70 (by decide)]
  simp [lateTest,low]

theorem baseline (x : ℕ) (h : low 74 x = evenX) : blink x = !point evenX 76 x := by
  apply Bool.eq_iff_iff.mpr
  have c : low 76 evenX = evenX := by decide
  rw [actual]
  simp only [Bool.not_eq_true',point,beq_eq_false_iff_ne,c]
  constructor
  · rintro ⟨q,b,r⟩
    have a : reports 45478513161286649374798 70 2 := (special _).mpr (by decide)
    have s : q = 70 := by
      by_contra t
      have g := (rest x 45478513161286649374798 q (h.trans (by decide)) t b).mp r
      exact t (single_law _ _ _ b (by unfold leN;decide) g a)
    subst q
    exact ((special x).mp r).2
  exact fun u => ⟨70, by decide, (special x).mpr ⟨h,u⟩⟩

theorem top (x : ℕ) : (blink x ^^ blink (turn 75 x)) = point evenX 75 x := by
  have h := agree 75 (fixed 75 x) 74 (by decide)
  by_cases b : low 74 x = evenX
  · rw [baseline x b, baseline _ (h.trans b)]
    convert pointStep evenX 75 x using 1
    cases point evenX 76 x <;> cases point evenX 76 (turn 75 x) <;> rfl
  have o : ∀ q, 8 ≤ q → (reports x q 2 ↔ reports (turn 75 x) q 2) := by
    intro q t
    by_cases u : q = 70
    · subst q; rw [special,special,h];simp [b]
    exact rest _ _ _ h.symm u t
  have j : blink x = blink (turn 75 x) := by
    rw [Bool.eq_iff_iff,actual,actual]
    exact exists_congr (fun q => and_congr_right (o q))
  have ne : low 75 x ≠ low 75 evenX :=
    fun a => b ((agree 75 a 74 (by decide)).trans (by decide))
  simp [j,point,ne]

theorem odd : cube (List.range 76) blink 0 = true := by
  rw [show 76=Nat.succ 75 by rfl,List.range_succ,peel,show
    (fun x => blink x ^^ blink (turn 75 x)) = point evenX 75 from funext top]
  exact fullPoint _ _ _

theorem enough : Reads 76 blink := by
  apply upper
  intro x y h
  rw [Bool.eq_iff_iff,actual,actual]
  exact exists_congr (fun q => and_congr_right (fun t => (record_law 76).mpr (by unfold leN;decide) x y h q t 2))

theorem needed (n : ℕ) (h : Reads n blink) : 76 ≤ n := by
  by_contra! w
  have p := vanish h (List.range 76) List.nodup_range (by simpa using w) 0
  rw [odd] at p
  contradiction

/-- One 75-bit word prices two of the three late even classes.
    The remaining class still needs all 76 bits. -/
theorem shorter (x : ℕ) :
    x % 2^75 = 26589047229808068520014 ↔
    x % 2^76 = 26589047229808068520014 ∨ x % 2^76 = 64367979092765230229582 := by
  have h : x % 2^76 % 2^75 = x % 2^75 := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide))
  omega

end Adaptive
