import ThreeCosts
open Window.K Window.Warning
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 8192

namespace ThreeHills

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def more := Extra
def hypothesis := Heights.Input
def half (k : Nat) := ways (2*k+1) k = 2^(2*k) ∧
  width (size (2*k+1) k false) = 2*k ∧ width (size (2*k+1) k true) = 2*k+1
def gate := Scales.Gate
def crosses (k d : Nat) (b : Nat) (h : Nat) := Scales.Crossing k d b h
def noZeroTen := Heights.Pivots.clean10
def noZeroTwelve := Heights.Pivots.clean12
def noZeroFourteen := Heights.Pivots.clean14
def reads := Narrow.Reads
def fits := Narrow.Fits
def collision := Narrow.Collision
def exceptional (q : Nat) :=
  ∀ j, Narrow.Reads q 2 (OneLess.hard 19) (OneLess.hard j)
def tie (q : Nat) :=
  ∃ x y : Fourteen.V, x 19 % 2 ≠ y 19 % 2 ∧
  ∀ j, OneLess.reading j x ≡ OneLess.reading j y [MOD 2^q]

def HalfwayLaw : Prop :=
allN (fun k => half k)

def TenLaw : Prop :=
implies (hypothesis 10 96 15 1) (allN (fun n => iffP (more n 10) (eqN n 21)))

def TwelveLaw : Prop :=
implies (hypothesis 12 415 20 1) (allN (fun n => iffP (more n 12) (eqN n 25)))

def FourteenLaw : Prop :=
implies (hypothesis 14 4098 23 2) (allN (fun n => iffP (more n 14) (eqN n 29)))

def StartTenLaw : Prop :=
crosses 10 20 2057 88

def StartTwelveLaw : Prop :=
crosses 12 24 9743428 249

def StartFourteenLaw : Prop :=
crosses 14 28 86323213 332

def EndTenLaw : Prop :=
crosses 10 21 636325 171

def EndTwelveLaw : Prop :=
crosses 12 40 579326328069 440

def EndFourteenLaw : Prop :=
crosses 14 300 563520833505906489548708583146209190032046288123721527394948220297938956050571601905713181 4137

def PriceTenLaw : Prop :=
allN (fun d => iffP (gate 10 96 d) (leN 21 d))

def PriceTwelveLaw : Prop :=
allN (fun d => iffP (gate 12 415 d) (leN 40 d))

def PriceFourteenLaw : Prop :=
allN (fun d => iffP (gate 14 4098 d) (leN 300 d))

def FinalTenLaw : Prop :=
allN (fun q => iffP (noZeroTen q) (leN 15 q))

def FinalTwelveLaw : Prop :=
allN (fun q => iffP (noZeroTwelve q) (leN 20 q))

def FinalFourteenLaw : Prop :=
allN (fun q => iffP (noZeroFourteen q) (leN 23 q))

def ReaderLaw : Prop :=
allN (fun q => allN (fun g => implies (leN 2 q) (implies (either (eqN g 1) (eqN g 2))
  (allN (fun p => allN (fun w => iffP (reads q g p w) (fits q g p w)))))))

def DescentLaw : Prop :=
allN (fun q => allN (fun g => implies (leN 2 q) (implies (either (eqN g 1) (eqN g 2))
  (negP (collision q g)))))

def CoupledLaw : Prop :=
allN (fun q => iffP (exceptional q) (leN 23 q))

def LostLaw : Prop :=
tie 22

theorem halfway_law : HalfwayLaw := by
  exact Window.K.odd_half

theorem ten_law : TenLaw := by
  exact Heights.apply10

theorem twelve_law : TwelveLaw := by
  exact Heights.apply12

theorem fourteen_law : FourteenLaw := by
  exact Heights.apply14

theorem start_ten_law : StartTenLaw := by
  exact Scales.first10

theorem start_twelve_law : StartTwelveLaw := by
  exact Scales.first12

theorem start_fourteen_law : StartFourteenLaw := by
  exact Scales.first14

theorem end_ten_law : EndTenLaw := by
  exact Scales.end10

theorem end_twelve_law : EndTwelveLaw := by
  exact Scales.end12

theorem end_fourteen_law : EndFourteenLaw := by
  exact Scales.end14

theorem price_ten_law : PriceTenLaw := by
  exact Scales.price10

theorem price_twelve_law : PriceTwelveLaw := by
  exact Scales.price12

theorem price_fourteen_law : PriceFourteenLaw := by
  exact Scales.price14

theorem final_ten_law : FinalTenLaw := by
  exact Heights.Pivots.ten

theorem final_twelve_law : FinalTwelveLaw := by
  exact Heights.Pivots.twelve

theorem final_fourteen_law : FinalFourteenLaw := by
  exact Fourteen.pivot_width

theorem reader_law : ReaderLaw := by
  intro q g h ok p w
  exact Narrow.criterion h ok

theorem descent_law : DescentLaw := by
  intro q g h ok
  exact Narrow.impossible h ok

theorem coupled_law : CoupledLaw := by
  intro q
  constructor
  · intro all
    unfold leN
    by_contra! low
    have zero : 2^q ∣ OneLess.hard 19 := by
      apply dvd_trans (Nat.pow_dvd_pow 2 (by omega : q≤22))
      have h := OneLess.bottom
      exact Nat.dvd_of_mod_eq_zero (show OneLess.hard 19 % 4194304=0 by omega)
    have even := OneLess.low_zero 0
    have h := all 0 (OneLess.hard 0/2) 0 0 1 (by
      constructor
      · simp [Nat.ModEq,Nat.mod_eq_zero_of_dvd zero]
      · simp only [Nat.ModEq,mul_zero,mul_one,add_zero,zero_add]
        rw [show 2*(OneLess.hard 0/2)=OneLess.hard 0 by omega])
    omega
  · exact fun high => (OneLess.sharp q).mpr high 3 2 4 1 7 3

theorem lost_law : LostLaw := by
  exact OneLess.tie

end ThreeHills
