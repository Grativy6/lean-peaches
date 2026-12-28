import SplitTotals
open Window.K Window.Warning Window.Meters Window.Growing
set_option maxRecDepth 26000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 5000
set_option Elab.async false

namespace OneBitMore

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def nextN (a : Nat) := a+1
def row (x : Nat) := x
def low (d n : Nat) := 24 < n ∧ 2^4200 < ways n 24 ∧ ways n 24 ≡ 2^4200 [MOD 2^d*four]
def front (h n : Nat) := h ≤ 4200 ∧ ways n 24 < 2^4200 + 2^(4200-h)
def allTables (test : (Nat → Nat → Prop) → Prop) := ∀ f, test f

def R91 : Nat :=
row 469474466890223939387744405324262585142035413424758723

def R92 : Nat :=
row 469474466892517312802037171625325127368965683314425877

def R93 : Nat :=
row 469474466892517312802037171625325127368965683314425877

def R94 : Nat :=
row 469474466901194312604572475038386463102698066274680847

def R95 : Nat :=
row 469474466909464713172438681525030864079521726478598154

def R96 : Nat :=
row 469474466917675401959604707900876287099576622532298760

def possible : Nat → Nat → Prop :=
fun d h => someN (fun n => both (low d n) (front h n))

def Report : Nat → Nat → Nat → Prop :=
fun d r c => both (low d r) (both (allN (fun n => implies (low d n) (leN r n)))
   (allN (fun h => iffP (possible d h) (leN h c))))

def Down : (Nat → Nat → Prop) → Prop :=
fun f => allN (fun d => allN (fun h =>
   both (implies (f (nextN d) h) (f d h)) (implies (f d (nextN h)) (f d h))))

def Peak : (Nat → Nat → Prop) → Nat → Nat → Prop :=
fun f d h => both (f d h) (negP (f d (nextN h)))

def Back : (Nat → Nat → Prop) → Nat → Nat → Prop :=
fun f d h => both (negP (f d (nextN h))) (f (nextN d) h)

def ControlLaw : Prop :=
both (possible 91 34)
  (both (negP (possible 92 33))
  (both (possible 93 32)
  (both (negP (possible 94 31))
  (both (negP (possible 95 30)) (possible 96 29)))))

def NearestLaw : Prop :=
both (Report 91 R91 37)
  (both (Report 92 R92 32)
  (both (Report 93 R93 32)
  (both (Report 94 R94 30)
  (both (Report 95 R95 29) (Report 96 R96 29)))))

def DownLaw : Prop :=
Down possible

def PlateauLaw : Prop :=
allTables (fun f => implies (Down f) (allN (fun d => allN (fun h =>
    iffP (Back f d h) (both (Peak f d h) (Peak f (nextN d) h))))))

def ReturnLaw : Prop :=
allN (fun d => allN (fun h => implies (leN 91 d) (implies (ltN d 96)
  (iffP (Back possible d h)
    (either (both (eqN d 92) (eqN h 32)) (both (eqN d 95) (eqN h 29)))))))

def BesideLaw : Prop :=
both (eqN R92 R93) (ltN R95 R96)

private theorem echo_test (d h : ℕ) :
    possible d h ↔ ∃ n, Echo 24 (2^d*four) h n 4200 := by
  constructor
  · rintro ⟨n,⟨a,b,c⟩,e,f⟩
    refine ⟨n,testified (W:=h) ?_ le_rfl e⟩
    simp only [testRow,along_exact,decide_eq_true_eq]
    exact ⟨a,b,f,c⟩
  · rintro ⟨n,e⟩
    exact ⟨n,⟨e.1,e.2.2.1,e.2.2.2.2.2.1⟩,e.2.1,(echo_front e).gap⟩

theorem control_law : ControlLaw := by
  simp only [ControlLaw,both,negP,echo_test]
  exact Window.Growing.controls

theorem down_law : DownLaw := by
  intro d h
  constructor
  · rintro ⟨n,⟨a,b,c⟩,f⟩
    exact ⟨n,⟨a,b,c.of_dvd (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_succ d)) (dvd_refl _))⟩,f⟩
  · rintro ⟨n,a,b,c⟩
    have p := Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.sub_le_sub_left (Nat.le_succ h) 4200)
    exact ⟨n,a,(Nat.le_succ h).trans b,lt_of_lt_of_le c (Nat.add_le_add_left p _)⟩

theorem plateau_law : PlateauLaw := by
  intro f down d h
  constructor
  · rintro ⟨no,yes⟩
    exact ⟨⟨(down d h).1 yes,no⟩,yes,fun q => no ((down d (nextN h)).1 q)⟩
  · rintro ⟨⟨_,no⟩,yes,_⟩
    exact ⟨no,yes⟩

theorem beside_law : BesideLaw := by
  exact ⟨rfl, by unfold ltN; decide⟩

private def windowCheck (d x c : ℕ) : Bool :=
  testRow four 4200 c d x && crossesAt 4200 (c+1) startB x

private theorem closest {d x c u v : ℕ} {ys : List ℕ}
    (ld : d ≤ 4200) (hc : c ≤ 4200)
    (ok : windowCheck d x c = true)
    (lowRows : endings 24 d = ys)
    (w : Weights four (2^(4+d)) u v)
    (later : delayed (four*2^(4+d)) startB x
      (combine four (2^(4+d)) u v plus29 ys) = true) : Report d x c := by
  obtain ⟨test,stop⟩ := Bool.and_eq_true_iff.mp ok
  simp only [testRow,along_exact,decide_eq_true_eq] at test
  simp only [crossesAt,along_exact,decide_eq_true_eq] at stop
  have hit : low d x := ⟨test.1,test.2.1,test.2.2.2⟩
  have first : ∀ n, low d n → x ≤ n := by
    intro n h
    have floor : startB ≤ n := by
      by_contra! early
      exact h.2.1.not_ge ((ways_mono_runs 24 n (startB-1) (by omega)).trans stop.1)
    have lo : 2^d ∣ ways n 24 := Nat.modEq_zero_iff_dvd.mp
      ((h.2.2.of_dvd (dvd_mul_right _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 ld)))
    have small := low_list lo
    rw [lowRows,show (24:ℕ).log2=4 by decide] at small
    have a := add_places (h.2.2.of_dvd (dvd_mul_left _ _))
    have cop := (Nat.coprime_two_left.mpr four_odd).symm.pow_right (4+d)
    have two := Nat.one_lt_pow (by omega : 4+d≠0) (by decide : 1<2)
    exact after_gap (Nat.mul_pos four_odd.pos (Nat.two_pow_pos _))
      (listed_joint cop (by decide +kernel) two w a small) floor later
  refine ⟨hit, first, fun h => ⟨?_,?_⟩⟩
  · rintro ⟨n,dn,_,hi⟩
    change h ≤ c
    by_contra! late
    have p := Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.sub_le_sub_left late 4200)
    exact hi.not_ge ((Nat.add_le_add_left p _).trans
      (stop.2.trans (ways_mono_runs 24 x n (first n dn))))
  · intro le
    have p := Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.sub_le_sub_left (show h ≤ c from le) 4200)
    exact ⟨x,hit,Nat.le_trans le hc,lt_of_lt_of_le test.2.2.1 (Nat.add_le_add_left p _)⟩

private theorem at91 : Report 91 R91 37 := by
  exact closest (u:=526552450915207056913613308345318080010780672)
    (v:=120084047477447848193036669368538918585106433)
    (by decide) (by decide) (by decide +kernel)
    (extend_list 82 9 low82 level82) (by unfold Weights; decide +kernel) (by decide +kernel)

private theorem at92 : Report 92 R92 32 := by
  exact closest (u:=526552450915207056913613308345318080010780672)
    (v:=766720545870102753299686647082395917180993537)
    (by decide) (by decide) (by decide +kernel)
    level92 (by unfold Weights; decide +kernel) (by decide +kernel)

private theorem at93 : Report 93 R93 32 := by
  exact closest (u:=526552450915207056913613308345318080010780672)
    (v:=2059993542655412563512986602510109914372767745)
    (by decide) (by decide) (by decide +kernel)
    (extend_list 92 1 low92 level92) (by unfold Weights; decide +kernel) (by decide +kernel)

private theorem at94 : Report 94 R94 30 := by
  exact closest (u:=3113098444485826677340213219200746074394329088)
    (v:=2059993542655412563512986602510109914372767745)
    (by decide) (by decide) (by decide +kernel)
    level94 (by unfold Weights; decide +kernel) (by decide +kernel)

private theorem at95 : Report 95 R95 29 := by
  exact closest (u:=3113098444485826677340213219200746074394329088)
    (v:=7233085529796651804366186424220965903139864577)
    (by decide) (by decide) (by decide +kernel)
    level95 (by unfold Weights; decide +kernel) (by decide +kernel)

private theorem at96 : Report 96 R96 29 := by
  exact closest (u:=3113098444485826677340213219200746074394329088)
    (v:=17579269504079130286072586067642677880674058241)
    (by decide) (by decide) (by decide +kernel)
    (extend_list 95 1 low95 level95) (by unfold Weights; decide +kernel) (by decide +kernel)

theorem nearest_law : NearestLaw := by
  exact ⟨at91, at92, at93, at94, at95, at96⟩

theorem return_law : ReturnLaw := by
  intro d h lo hi
  change 91 ≤ d at lo
  change d < 96 at hi
  change (¬possible d (h+1)) ∧ possible (d+1) h ↔
    (d=92 ∧ h=32) ∨ (d=95 ∧ h=29)
  have use {i n a} (p : Report i n a) (l : ℕ) : possible i l ↔ l ≤ a := p.2.2 l
  interval_cases d <;>
    simp only [show (91:ℕ)+1=92 by rfl, show (92:ℕ)+1=93 by rfl,
      show (93:ℕ)+1=94 by rfl, show (94:ℕ)+1=95 by rfl,
      show (95:ℕ)+1=96 by rfl,
      use at91,use at92,use at93,use at94,use at95,use at96,true_and] <;> omega

end OneBitMore
