import FiveConsecutive
open Stripes Stripes.BorrowTime Stripes.Center Stripes.Density Stripes.Frequency
open Stripes.Run Stripes.Seeds Stripes.Reentry Stripes.Moments Stripes.Lifted Stripes.Reflection
open Window.Settling
open scoped Classical
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000
set_option Elab.async false

namespace FirstRepeat

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allMask (f : (Nat → Bool) → Prop) := ∀ s, f s
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def bits (x i : Nat) := x.testBit i
def pattern := bits 58
def parity (n : Nat) := n%2
def alternate (b : Bool) (j : Nat) := if j%2=0 then b else !b
def allObs (p : (Nat → Nat → Prop) → Prop) := ∀ O, p O
def source (O : Nat → Nat → Prop) := O=Stripes.BorrowTime.Occurs

def EndAt : (Nat → Bool) → (Nat → Bool) → Nat → Nat → Prop :=
fun x w i d => both (allN (fun j => implies (ltN j d) (eqB (x (plusN i j)) (w j))))
  (negP (eqB (x (plusN i d)) (w d)))

def Forces : (Nat → Bool) → Nat → Prop :=
fun w n => allMask (fun x => allN (fun r => implies (ltN r 2)
  (someN (fun i => someN (fun d => both (ltN (plusN i d) n)
    (both (EndAt x w i d) (eqN (parity (plusN (plusN i d) 1)) r)))))))

def Turn : (Nat → Bool) → Nat → Prop :=
fun w d => both (ltN 0 d) (both (eqN (parity d) 0)
  (both (allN (fun j => implies (ltN j d) (eqB (w j) (alternate (w 0) j))))
     (negP (eqB (w d) (alternate (w 0) d)))))

def Reports : (Nat → Nat → Prop) → Nat → Nat → Nat → Prop :=
fun obs n z l => allN (fun i => allN (fun d => implies (ltN i 6) (implies (ltN (plusN i d) l)
  (implies (EndAt (bits z) pattern i d)
    (allN (fun r => iffP (obs (plusN n i) r)
      (eqN (parity (plusN (plusN (plusN n i) d) 1)) r)))))))

def Model : (Nat → Nat → Prop) → Prop :=
fun obs => both (allN (fun n => implies (leN 41 n)
  (someN (fun z => both (ltN z 64) (Reports obs n z 6))))) (Reports obs 210 229 8)

def Sharp : (Nat → Nat → Prop) → Prop :=
fun obs => both (allN (fun n => implies (leN 41 n) (allN (fun r => implies (ltN r 2)
    (someN (fun i => both (ltN i 6) (obs (plusN n i) r)))))))
  (allN (fun i => implies (ltN i 5)
    (both (obs (plusN 210 i) 1) (negP (obs (plusN 210 i) 0)))))

def TurningLaw : Prop :=
allMask (fun w => allN (fun n => iffP (Forces w n)
   (someN (fun d => both (leN (plusN d 2) n) (Turn w d)))))

def LengthLaw : Prop :=
allN (fun n => iffP (Forces pattern n) (leN 6 n))

def ModelLaw : Prop :=
allObs (fun obs => implies (source obs) (Model obs))

def WindowLaw : Prop :=
allObs (fun obs => implies (Model obs) (Sharp obs))

def OriginalLaw : Prop :=
allObs (fun obs => implies (source obs) (Sharp obs))

private theorem forced {w : Nat → Bool} {d n : Nat}
    (len : d+2 ≤ n) (T : Turn w d) : Forces w n := by
  rcases T with ⟨pos,even,P,last⟩
  change 0<d at pos
  change d%2=0 at even
  change ∀ i, i < d → w i=alternate (w 0) i at P
  change w d≠alternate (w 0) d at last
  intro x r R
  change r<2 at R
  let b := 1-r
  by_contra bad
  have avoid (i j : Nat) (L : i+j<n) (H : EndAt x w i j) (C : (i+j+1)%2=r) : False :=
    bad ⟨i,j,L,H,C⟩
  have atEven (i : Nat) (lo : i≤d) (e : i%2=0) : x (b+i)=w 0 := by
    by_contra! h
    apply avoid (b+i) 0 (by unfold b;omega) _ (by unfold b;omega)
    exact ⟨fun _ u => False.elim (Nat.not_lt_zero _ u),h⟩
  have same (i : Nat) (I : i<d) : x (b+i)=alternate (w 0) i := by
    by_cases e : i%2=0
    · rw [alternate,ite_eq_left e]
      exact atEven i I.le e
    rw [alternate,ite_eq_right e]
    by_contra! ne
    have wrong : x (b+i)=w 0 := by
      revert ne
      cases x (b+i) <;> cases w 0 <;> decide
    have j := atEven (i+1) I (by omega)
    have diff : x (b+i+1)≠w 1 := by
      rw [Nat.add_assoc,j,P 1 (by omega)]
      change w 0≠ !(w 0)
      cases w 0 <;> decide
    apply avoid (b+i) 1 (by unfold b;omega) _ (by unfold b;omega)
    refine ⟨?_,diff⟩
    intro t h
    change t<1 at h
    have eq : t=0 := by omega
    rw [eq]
    exact wrong
  apply avoid b d (by unfold b;omega) _ (by unfold b;omega)
  refine ⟨fun i I => (same i I).trans (P i I).symm,?_⟩
  rw [alternate,ite_eq_left even] at last
  exact fun E => last (Eq.trans (Eq.symm E) (atEven d le_rfl even))

theorem turning_law : TurningLaw := by
  intro w n
  constructor
  · intro H
    let x (i : Nat) := alternate (w 0) (i+1)
    obtain ⟨i,d,L,⟨P,N⟩,C⟩ := H x 0 (by unfold ltN;decide)
    change (i+d+1)%2=0 at C
    change i+d<n at L
    change ∀ j, j<d → x (i+j)=w j at P
    change x (i+d)≠w d at N
    have odd : i%2=1 := by
      by_contra! h
      have B := P 0 (by omega)
      unfold x at B
      rw [alternate,ite_eq_right (by omega)] at B
      revert B
      cases w 0 <;> decide
    have read (j : Nat) : x (i+j)=alternate (w 0) j := by
      unfold x alternate
      rw [show (i+j+1)%2=j%2 by omega]
    rw [read] at N
    have pos : 0<d := by
      by_contra! h
      rw [show d=0 by omega] at N
      exact N rfl
    exact ⟨d,show d+2≤n by omega,pos,show d%2=0 by omega,
      fun j h => (P j h).symm.trans (read j),Ne.symm N⟩
  · rintro ⟨d,L,T⟩
    exact forced L T

private theorem firstFour : Turn pattern 4 := by
  refine ⟨by unfold ltN;decide,by unfold eqN parity;decide,?_,by unfold negP eqB alternate pattern bits;decide⟩
  intro i I
  change i<4 at I
  interval_cases i <;> unfold eqB alternate pattern bits <;> decide

theorem length_law : LengthLaw := by
  intro n
  constructor
  · intro F
    obtain ⟨d,L,_,_,P,N⟩ := (turning_law _ _).mp F
    change d+2 ≤ n at L
    by_contra h
    change ¬6≤n at h
    have Z := firstFour.2.2.1 d (by change d<4;omega)
    exact N Z
  · intro L
    exact forced (d:=4) L firstFour

private def cutB (z i d : Nat) : Prop :=
  (∀ j : Fin d, bits z (i+j.val)=pattern j.val) ∧ bits z (i+d)≠pattern d

private theorem smallTable :
    ∀ z : Fin 64, ∀ i : Fin 6, ∀ d : Fin 6, i.val+d.val<6 →
    cutB z.val i.val d.val → IsDelay z.val 8390 i.val (d.val+1) := by
  unfold cutB IsDelay bits pattern
  decide +kernel

private theorem lastTable :
    ∀ i : Fin 6, ∀ d : Fin 8, i.val+d.val<8 →
    cutB 229 i.val d.val → IsDelay 229 8390 i.val (d.val+1) := by
  unfold cutB IsDelay bits pattern
  decide +kernel

private theorem transfer {M n y l : Nat} (old : 41≤n) (late : n+19≤M)
    (R : Readable 650 0 M y) (size : l ≤ 8)
    (T : ∀ i d : Nat, i<6 → i+d<l → cutB (block y n l) i d →
      IsDelay (block y n l) 8390 i (d+1)) : Reports Occurs n (block y n l) l := by
  intro i d I D H r
  change i<6 at I
  change i+d<l at D
  have test := T i d I D ⟨fun j => H.1 j.val j.isLt,H.2⟩
  have p : Prefix (headAt 650 (n+i)) 650 (n+i) := ⟨by omega,by decide,rfl⟩
  obtain ⟨x,C,A,B,E,c,s⟩ := stop_exists p (by decide : 0<2)
  have result := parity650 p c.toChoice s old late I R (by omega) (by omega) test
  change Occurs (n+i) r ↔ (n+i+d+1)%2=r
  constructor
  · rintro ⟨_,_,_,_,other,Hr⟩
    have same := (c.toChoice.unique other.toChoice).1
    omega
  · intro Hr
    exact ⟨_,_,_,_,c,by omega⟩

theorem model_law : ModelLaw := by
  rintro _ rfl
  constructor
  · intro n L
    change 41≤n at L
    obtain ⟨y,R⟩ := Stripes.BorrowTime.read_some
      (by decide : 650=138 ∨ 650=394 ∨ 650=650)
      (by decide : 0 < 2) (by omega : 40 ≤ n+19)
    have V : block y n 6 < 64 := Nat.mod_lt _ (by decide)
    refine ⟨block y n 6,V,transfer L le_rfl R (by decide) ?_⟩
    exact fun i d I D => smallTable ⟨_,V⟩ ⟨_,I⟩ ⟨d,by omega⟩ D
  · obtain ⟨y,R,E⟩ := Stripes.BorrowTime.word229
    rw [←E]
    apply transfer (by decide) (by decide) R (by decide)
    rw [E]
    exact fun i d I D => lastTable ⟨_,I⟩ ⟨d,by omega⟩ D

private theorem five :
    ∀ i : Fin 5, ∃ d : Fin 8, i.val+d.val<8 ∧ cutB 229 i.val d.val ∧
      (i.val+d.val+1)%2=1 := by
  unfold cutB bits pattern
  decide +kernel

theorem window_law : WindowLaw := by
  rintro O ⟨H,T⟩
  constructor
  · intro n L r R
    change r<2 at R
    obtain ⟨z,_,D⟩ := H n L
    have Q : Forces pattern 6 := (length_law _).mpr le_rfl
    obtain ⟨i,d,I,M,E⟩ := Q (bits z) ((n+r)%2) (Nat.mod_lt _ (by decide))
    change i+d<6 at I
    change (i+d+1)%2=(n+r)%2 at E
    have lim : i<6 := by omega
    exact ⟨i,lim,(D _ _ lim I M r).mpr (show (n+i+d+1)%2=r by omega)⟩
  · intro i low
    change i<5 at low
    obtain ⟨d,L,⟨E,F⟩,R⟩ := five ⟨i,low⟩
    change i+d.val<8 at L
    change (i+d.val+1)%2=1 at R
    have B := T i d.val (show i<6 by omega) L
      ⟨fun j J => E ⟨j,J⟩,F⟩
    change ∀ r, O (210+i) r ↔ (210+i+d.val+1)%2=r at B
    exact ⟨(B 1).mpr (by omega),fun h => by have := (B 0).mp h;omega⟩

theorem original_law : OriginalLaw := by
  rintro _ rfl
  exact Stripes.BorrowTime.six_sharp

end FirstRepeat
