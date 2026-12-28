import EveryInterval
import OneDepth
open Stripes Stripes.Reentry Window.Roots Window.Settling
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace LastTwo

def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def direct (k : Nat) := 0 < loss (cleared k) 10 7
def fires (k q : Nat) := OneDepth.payment k q=2
def missing (k : Nat) := (places k).card+2≤k
def eligible (s : Nat) := s%128=47
def sameLow := OneDepth.agrees

def First : Nat → Prop :=
fun s => allN (fun i => implies (ltN i 44) (negP (direct (plusN s i))))

def Survives : Nat → Prop :=
fun s => allN (fun i => implies (ltN i 44)
  (both (negP (direct (plusN s i)))
    (allN (fun q => implies (leN 8 q) (negP (fires (plusN s i) q))))))

def Shortcut : Nat → Prop :=
fun s => both (eligible s) (both (negP (fires (plusN s 12) 9))
  (allN (fun q => implies (both (leN 8 q) (leN q 70))
    (negP (fires (plusN s 31) q)))))

def Reads : Nat → Prop :=
fun p => allN (fun s => allN (fun t => implies (sameLow p s t) (iffP (Survives s) (Survives t))))

def CoverageLaw : Prop :=
allN (fun s => someN (fun k => both (both (leN s k) (ltN k (plusN s 45))) (missing k)))

def DirectLaw : Prop :=
allN (fun s => someN (fun k => both (both (leN s k) (ltN k (plusN s 45))) (direct k)))

def StartLaw : Prop :=
allN (fun s => iffP (First s) (eligible s))

def ShortcutLaw : Prop :=
allN (fun s => iffP (Survives s) (Shortcut s))

def PriceLaw : Prop :=
allN (fun p => iffP (Reads p) (leN 76 p))

def ExampleLaw : Prop :=
both (Survives (plusN 3000 3063)) (both (negP (Survives 47)) (negP (Survives 559)))

private theorem bill (k q : Nat) (lo : 8≤q) :
    fires k q ↔ (if q<14 then earlyTest k q else lateTest k q) := by
  unfold fires
  rw [show OneDepth.payment k q=OneDepth.prediction k q from OneDepth.schedule_law k q lo,
      OneDepth.prediction]
  split <;> simp_all

private theorem trim {k a b r : Nat} (h : k%a=r) (e : b ∣ a) : k%b=r%b := by
  rw [←h,Nat.mod_mod_of_dvd _ e]

private theorem cut (k q : Nat) (lo : 8≤q) (hit : fires k q) :
    (k%128=59 ∨ k%128=78) ∧ (k%128=78 → q≤70) ∧
    (k%128=59 → q=9 ∨ (k%512=187 ∨ k%512=315) ∨ k%8192=6203) := by
  rw [bill k q lo] at hit
  by_cases early : q<14
  · rw [ite_eq_left early] at hit
    interval_cases q <;> simp only [earlyTest] at hit <;> omega
  · rw [ite_eq_right early,lateTest] at hit
    rcases hit with ⟨rfl,H,_⟩|⟨rfl,H,_⟩
    · have key : k%128=78 := trim H (by decide : 128 ∣ 2^74)
      omega
    · have key : k%128=59 := trim H (by decide : 128 ∣ 2^72)
      have low : k%8192=6203 := trim H (by decide : 8192 ∣ 2^72)
      omega

private theorem paid_twice (s q : Nat) (enter : eligible s) (lo : 8≤q)
    (H : fires (s+12) q) : q=9 ∨ fires (s+31) 8 ∨ fires (s+31) 10 := by
  unfold eligible at enter
  obtain ⟨_,_,test⟩ := cut (s+12) q lo H
  have := test (by omega)
  rw [bill _ 8 (by decide),bill _ 10 (by decide)]
  simp only [show 8<14 by decide, show 10<14 by decide, ite_true,earlyTest]
  omega

theorem coverage_law : CoverageLaw := by
  intro s
  obtain ⟨k,L,U,H⟩ := Stripes.Intervals.every_forty_five s
  exact ⟨k,⟨L,U⟩,H⟩

theorem direct_law : DirectLaw := by
  intro s
  obtain ⟨lo,hi,v⟩ := Stripes.Intervals.distance (s%128) (Nat.mod_lt _ (by decide))
  let d := Stripes.Intervals.next (s%128)
  refine ⟨d + 128*(s/128),⟨?_,?_⟩,?_⟩
  · change s≤d+128*(s/128)
    unfold d
    omega
  · change d+128*(s/128)<s+45
    unfold d
    omega
  · apply (Stripes.first_iff _).mpr
    rw [Nat.add_mul_mod_self_left]
    unfold d
    rcases v with e|e|e|e|e|e|e <;> rw [e] <;> decide

theorem start_law : StartLaw := by
  intro s
  constructor
  · intro E
    obtain ⟨k,⟨L,U⟩,D⟩ := direct_law s
    change s≤k at L
    change k<s+45 at U
    have top : k=s+44 := by
      by_contra! h
      apply E (k-s) (by change k-s<44;omega)
      change direct (s+(k-s))
      rwa [Nat.add_sub_of_le L]
    subst k
    have no (j : Nat) (small : j<44) : ¬(s+j)%128=14 ∧ ¬(s+j)%128=27 ∧
        ¬(s+j)%128=46 ∧ ¬(s+j)%128=91 ∧ ¬(s+j)%128=110 ∧ ¬(s+j)%128=123 := by
      have N : ¬direct (s+j) := E j small
      unfold direct at N
      rw [Stripes.first_iff] at N
      push Not at N
      exact N
    have L' := (Stripes.first_iff _).mp D
    have := no 25 (by decide)
    have := no 31 (by decide)
    change s%128=47
    omega
  · intro E i L
    unfold eligible at E
    change i<44 at L
    change ¬direct (s+i)
    rw [direct,Stripes.first_iff]
    omega

theorem shortcut_law : ShortcutLaw := by
  intro s
  constructor
  · intro H
    exact ⟨(start_law s).mp (fun i h => (H i h).1),
      (H 12 (by unfold ltN;decide)).2 9 (by unfold leN;decide),
      fun q J => (H 31 (by unfold ltN;decide)).2 q J.1⟩
  · rintro ⟨H,O,E⟩ i L
    refine ⟨(start_law s).mpr H i L,?_⟩
    intro q Q B
    change fires (s+i) q at B
    change i<44 at L
    have C : s%128=47 := H
    rcases (cut _ _ Q B).1 with a|a
    · have eq : i=12 := by omega
      subst i
      rcases paid_twice s q H Q B with rfl|A|A
      · exact O B
      · exact E 8 (by unfold both leN;decide) A
      · exact E 10 (by unfold both leN;decide) A
    · have eq : i=31 := by omega
      exact E q ⟨Q,(cut _ _ Q B).2.1 a⟩ (by simpa only [plusN,eq] using B)

private theorem passes0 (s : Nat) (H : eligible s)
    (O : ¬fires (s+12) 9) (E : ∀q, 8≤q → ¬fires (s+31) q) : Survives s :=
  (shortcut_law s).mpr ⟨H,O,fun q h=>E q h.1⟩

theorem price_law : PriceLaw := by
  intro p
  constructor
  · intro K
    change 76≤p
    by_contra! low
    have A : Survives 7699581298329487665199 := by
      apply passes0
      · unfold eligible
        decide +kernel
      · rw [bill _ _ (by decide)]
        norm_num [earlyTest]
      · intro q Q
        rw [bill _ _ Q]
        split
        · interval_cases q <;> norm_num [earlyTest]
        · norm_num [lateTest,evenX,oddX]
    have J : sameLow p 7699581298329487665199 45478513161286649374767 := by
      have eq : OneDepth.agrees 75 7699581298329487665199 45478513161286649374767 := by
        unfold OneDepth.agrees
        decide +kernel
      exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : p≤75)) eq
    have R := (shortcut_law _).mp ((K _ _ J).mp A)
    apply R.2.2 70 (by unfold both leN;decide)
    unfold plusN
    rw [bill _ _ (by decide)]
    norm_num [lateTest,evenX,oddX]
  · intro H s t E
    change 76≤p at H
    have low : s%128=t%128 := Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : 7≤p)) E
    have also (i q : Nat) (le : 8≤q) : fires (s+i) q ↔ fires (t+i) q := by
      have pair : OneDepth.agrees p (s+i) (t+i) := Nat.ModEq.add_right i E
      have value : OneDepth.payment (s+i) q = OneDepth.payment (t+i) q :=
        (OneDepth.decide_law p).mpr H (s+i) (t+i) pair q le
      unfold fires
      rw [value]
    unfold iffP
    rw [show Survives s ↔ Shortcut s from shortcut_law s,show Survives t ↔ Shortcut t from shortcut_law t]
    unfold Shortcut eligible both negP allN implies leN plusN
    rw [low,also 12 9 (by decide)]
    exact and_congr_right (fun _ => and_congr_right (fun _ =>
      forall_congr' fun q => forall_congr' fun h => not_congr (also 31 q h.1)))

theorem example_law : ExampleLaw := by
  refine ⟨passes0 6063 (by unfold eligible;decide) ?_ ?_,?_,?_⟩
  · rw [bill _ _ (by decide)]
    norm_num [earlyTest]
  · intro q Q
    rw [bill _ _ Q]
    split
    · interval_cases q <;> norm_num [earlyTest]
    · norm_num [lateTest,evenX,oddX]
  · intro H
    apply ((shortcut_law _).mp H).2.2 10 (by unfold both leN;decide)
    unfold plusN
    rw [bill _ _ (by decide)]
    norm_num [earlyTest]
  · intro H
    apply ((shortcut_law _).mp H).2.1
    unfold plusN
    rw [bill _ _ (by decide)]
    norm_num [earlyTest]

end LastTwo
