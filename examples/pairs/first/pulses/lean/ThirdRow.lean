import BreakIt
import PrimeRhythm

namespace ThirdRow
open SixBeats PrimeRhythm

def allN (p : Nat → Prop) := ∀ n, p n
def someN (p : Nat → Prop) := ∃ n, p n
def allFlag (q : (Nat → Prop) → Prop) := ∀ f, q f
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def deny (p : Prop) := ¬p
def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def ltN (a b : Nat) := a < b
def divides (a b : Nat) := a ∣ b
def square (a : Nat) := a*a
def indivisible := BreakIt.Prime
def heardOn (a : Nat) := SixBeats.prime a = true
def lightPair := PrimeRhythm.light
def rankAt := SixBeats.count
def onThird (a : Nat) := PrimeRhythm.third a = true
def repeats (s w : Nat) (f : Nat → Prop) :=
  (∃ x, s ≤ x ∧ x < s+w ∧ f x) ∧
  ∀ x, s ≤ x → x < s+2*w → (f (x+w) ↔ f x)
def band (x : Nat) := 2 + (x-5)/6

def closed : Nat → Prop :=
fun n => both (leN 2 n) (allN (fun p =>
  implies (indivisible p) (implies (leN (square p) n) (deny (divides p n)))))

def strictCut : Nat → Prop :=
fun n => both (leN 2 n) (allN (fun p =>
  implies (indivisible p) (implies (ltN (square p) n) (deny (divides p n)))))

def primeSquare : Nat → Prop :=
fun n => someN (fun p => both (indivisible p) (eqN n (square p)))

def last : (Nat → Prop) → Nat → Prop :=
fun f x => f (rankAt (rankAt x))

def PrimeLaw : Prop :=
allN (fun n => iffP (indivisible n) (closed n))

def BridgeLaw : Prop :=
allN (fun n => iffP (heardOn n) (indivisible n))

def SquareLaw : Prop :=
allN (fun n => iffP (both (strictCut n) (deny (closed n))) (primeSquare n))

def TrapLaw : Prop :=
both (strictCut 49) (deny (closed 49))

def LightLaw : Prop :=
allN (fun s => allN (fun w =>
  iffP (lightPair s w) (both (eqN s 5) (eqN w 6))))

def RankLaw : Prop :=
allN (fun x => iffP (onThird x) (last closed x))

def PlateauLaw : Prop :=
allN (fun x => implies (leN 5 x) (implies (ltN x 23)
  (eqN (rankAt (rankAt x)) (band x))))

def FilterLaw : Prop :=
allFlag (fun f => allN (fun s => allN (fun w => implies (lightPair s w)
  (iffP (repeats s w (last f)) (both (f 2) (both (f 3) (f 4)))))))

def FalseLaw : Prop :=
both (lightPair 5 6)
  (both (deny (repeats 5 6 (last closed))) (repeats 5 6 (last strictCut)))

def AtLaw : Prop :=
both (eqN (rankAt 17) 7) (both (eqN (rankAt 7) 4)
  (both (deny (onThird 17)) (last strictCut 17)))

theorem prime_law : PrimeLaw := by
  intro n
  exact BreakIt.Witness.prime_tests_iff n

theorem bridge_law : BridgeLaw := by
  intro n
  unfold iffP heardOn prime indivisible
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨bound,test⟩
    apply (BreakIt.Witness.all_tests_iff n).mpr
    refine ⟨bound, ?_⟩
    intro p hp fits factor
    have strict : p < p*p := by
      have m := Nat.mul_lt_mul_of_pos_left (show 1<p from hp) (show 0<p by omega)
      simpa using m
    exact (test p (Nat.lt_of_lt_of_le strict fits)).resolve_left (by omega)
      (Nat.dvd_iff_mod_eq_zero.mp factor)
  · intro good
    refine ⟨good.1, ?_⟩
    intro p small
    by_cases e : p<2
    · exact Or.inl e
    right
    intro eq
    rcases good.only_divisors (Nat.dvd_iff_mod_eq_zero.mpr eq) with same|same <;> omega

theorem square_law : SquareLaw := by
  intro n
  constructor
  · rintro ⟨ok,no⟩
    apply Classical.byContradiction
    intro none
    apply no
    refine ⟨ok.1,?_⟩
    intro p hp bound yes
    have small : p*p ≤ n := bound
    rcases Nat.eq_or_lt_of_le small with same|less
    · exact none ⟨p,hp,same.symm⟩
    · exact ok.2 p hp less yes
  · rintro ⟨p,hp,eq⟩
    change n = p*p at eq
    subst n
    change BreakIt.Prime p at hp
    have big := hp.1
    refine ⟨⟨Nat.le_trans big (Nat.le_mul_of_pos_right p (by omega)), ?_⟩,?_⟩
    · intro q good small factor
      change BreakIt.Prime q at good
      have qdiv : q ∣ p := (good.euclid factor).elim id id
      have qbig := good.1
      have same := (hp.only_divisors qdiv).resolve_left (by omega)
      subst q
      exact Nat.lt_irrefl (p*p) small
    · intro tests
      exact tests.2 p hp (Nat.le_refl _) (Nat.dvd_mul_right _ _)

theorem trap_law : TrapLaw := by
  exact (square_law 49).mpr ⟨7,BreakIt.Witness.seven,rfl⟩

theorem light_law : LightLaw := by
  intro s w
  exact PrimeRhythm.light_iff s w

theorem rank_law : RankLaw := by
  intro x
  unfold onThird last rankAt
  rw [PrimeRhythm.third_note]
  exact (Iff.trans (bridge_law _) (prime_law _))

theorem plateau_law : PlateauLaw := by
  intro x a b
  change 5 ≤ x at a
  change x < 23 at b
  have h : ∀ i : Fin 18, count (count (5+i.val)) = band (5+i.val) := by decide +kernel
  have t := h ⟨x-5,by omega⟩
  change count (count x) = band x
  simpa only [Nat.add_sub_of_le a] using t

theorem filter_law : FilterLaw := by
  intro f s w ok
  obtain ⟨hs,hw⟩ := (light_law s w).mp ok
  unfold eqN at hs hw
  subst s w
  have first (x : Nat) (h : 5≤x) (k : x<11) : last f x ↔ f 2 := by
    have v : rankAt (rankAt x) = band x := plateau_law x h (by unfold ltN; omega)
    rw [last,v,show band x=2 by unfold band; omega]
  have next (x : Nat) (h : 11≤x) (k : x<17) : last f x ↔ f 3 := by
    have v : rankAt (rankAt x) = band x := plateau_law x (by unfold leN; omega) (by unfold ltN;omega)
    rw [last,v,show band x=3 by unfold band;omega]
  have finalBar (x : Nat) (h : 17≤x) (k : x<23) : last f x ↔ f 4 := by
    have v : rankAt (rankAt x) = band x := plateau_law x (by unfold leN; omega) k
    rw [last,v,show band x=4 by unfold band;omega]
  constructor
  · rintro ⟨⟨x,h,k,a⟩,same⟩
    have h2 := (first x h k).mp a
    have h3 : last f 11 := (same 5 (by decide) (by decide)).mpr ((first 5 (by decide) (by decide)).mpr h2)
    have h4 : last f 17 := (same 11 (by decide) (by decide)).mpr h3
    exact ⟨h2,(next 11 (by decide) (by decide)).mp h3,(finalBar 17 (by decide) (by decide)).mp h4⟩
  · rintro ⟨a,b,c⟩
    have allOn (x : Nat) (l : 5≤x) (u : x<23) : last f x := by
      rcases Nat.lt_or_ge x 11 with h|h
      · exact (first x l h).mpr a
      rcases Nat.lt_or_ge x 17 with j|j
      · exact (next x h j).mpr b
      exact (finalBar x j u).mpr c
    exact ⟨⟨5,by decide,by decide,allOn 5 (by decide) (by decide)⟩,
      fun x l u => iff_of_true (allOn (x+6) (by omega) (by omega)) (allOn x l (by omega))⟩

theorem four_bad : strictCut 4 ∧ ¬closed 4 := by
  exact (square_law 4).mpr ⟨2,(bridge_law 2).mp (by decide : prime 2=true),rfl⟩

theorem false_law : FalseLaw := by
  have ok : lightPair 5 6 := (light_law 5 6).mpr ⟨rfl,rfl⟩
  have smaller (i : Nat) (h : heardOn i) : strictCut i := by
    have c := (prime_law _).mp ((bridge_law i).mp h)
    exact ⟨c.1,fun p hp lt => c.2 p hp (Nat.le_of_lt lt)⟩
  exact ⟨ok,fun all => four_bad.2 ((filter_law closed _ _ ok).mp all).2.2,
    (filter_law _ _ _ ok).mpr ⟨smaller 2 (by decide : prime 2=true),
      smaller 3 (by decide : prime 3=true),four_bad.1⟩⟩

theorem at_law : AtLaw := by
  have a : rankAt 17 = 7 := by decide
  have b : rankAt 7 = 4 := by decide
  refine ⟨a,b,fun h => ?_,?_⟩
  · have e : closed (rankAt (rankAt 17)) := (rank_law 17).mp h
    rw [a,b] at e
    exact four_bad.2 e
  · change strictCut (rankAt (rankAt 17))
    rw [a,b]
    exact four_bad.1

end ThirdRow
