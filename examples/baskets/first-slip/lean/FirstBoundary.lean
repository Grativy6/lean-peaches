import FirstSlip
namespace FirstBoundary
open Lean.Grind Std TenGuard TenReports ClockData ClockSigns FirstSlip
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def Aleg (t : K) :=
  640*(1396*inject unitTime)+497*t

def Arise (t : K) :=
  149*(1396*inject unitTime)-497*t

def Bleg (t : K) :=
  395*(1396*inject unitTime)+497*t

def Brise (t : K) :=
  439*(1396*inject unitTime)-497*t

def Larm (t : K) :=
  308*Aleg t-379*Arise t

def Rarm (t : K) :=
  874*Brise t+1078*Bleg t

def leftX (t : K) :=
  Bleg t*Larm t+Aleg t*Rarm t

def leftY (t : K) :=
  Brise t*Larm t-Arise t*Rarm t

def divider (t : K) :=
  2*(Aleg t*Brise t+Arise t*Bleg t)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem source_law (t : K) :
    original coordX t=leftX t ∧ original coordY t=leftY t ∧ original coordD t=divider t := by
  simp only [original,coordX,coordY,coordD,pc,pl,ps,poly,inject,leftX,leftY,divider,Larm,Rarm,Aleg,Arise,Bleg,Brise]
  exact ⟨by grind,by grind,by grind⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem bands_law (p : Poly) (i z : Zed) (h : K) :
    value (lowGap p i z) h =
      inject (2*tenScale)*value (curve p i) h - inject (2*z-1)*value (curve coordD i) h ∧
    value (highGap p i z) h =
      inject (2*z+1)*value (curve coordD i) h - inject (2*tenScale)*value (curve p i) h := by
  unfold lowGap highGap
  rw [combine_law,combine_law]
  simp only [inject,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul]
  constructor <;> grind

theorem rounding_law (p : Poly) (i z : Zed) (h : K) :
    ReportsAt p i z h ↔
    inject (2*z-1)*original coordD (inject (nominal i)+h) ≤
        inject (2*tenScale)*original p (inject (nominal i)+h) ∧
    inject (2*tenScale)*original p (inject (nominal i)+h) ≤
        inject (2*z+1)*original coordD (inject (nominal i)+h) := by
  obtain ⟨a,b⟩ := bands_law p i z h
  unfold ReportsAt
  rw [a,b,shift_law,shift_law]
  grind

theorem radix_law :
    let m := (1000000000000000000:Int)
    let i := (18873031171443297069:Int)
    0 < ClockData.offset*m*m - rate*i*m - bow*i*i ∧
    ClockData.offset*m*m - rate*(i+1)*m - bow*(i+1)*(i+1) < 0 := by decide

theorem root_law (d s : K) (hd : 0≤d) (hs : inject rate ≤ s)
    (sq : s*s = inject rate * inject rate + 4*inject ClockData.offset*inject bow) :
    Safe d ↔ (s+inject rate)*d < 2*inject ClockData.offset := by
  let a := (inject ClockData.offset:K)
  let b := (inject rate:K)
  let c := (inject bow:K)
  have ha : 0<a := cast_positive _ (by decide)
  have hb : 0<b := cast_positive _ (by decide)
  have hs0 : b ≤ s := hs
  have pos := OrderedRing.mul_le_mul_of_nonneg_right (show 0≤s-b by grind) hd
  have up : 0 < 2*a+(s-b)*d := by grind
  have m : 0 < 4*a := by grind
  have factor : (2*a-(s+b)*d)*(2*a+(s-b)*d) = 4*a*budget d := by
    have id : (2*a-(s+b)*d)*(2*a+(s-b)*d) =
        4*a*(a-b*d-c*d*d)+(b*b+4*a*c-s*s)*d*d := by grind
    have quad : s*s=b*b+4*a*c := sq
    rw [id, quad]
    change _ = 4*a*(a-b*d-c*d*d)
    grind
  rw [exact_law _ hd]
  change 0<budget d ↔ (s+b)*d < 2*a
  constructor
  · intro h
    have good := OrderedRing.mul_pos m h
    by_cases v : (s+b)*d < 2*a
    · exact v
    · have bad := OrderedRing.mul_le_mul_of_nonneg_right (show 2*a-(s+b)*d ≤ 0 by grind)
        (show 0≤2*a+(s-b)*d by grind)
      grind
  · intro h
    have good := OrderedRing.mul_pos (show 0 < 2*a-(s+b)*d by grind) up
    by_cases v : 0 < budget d
    · exact v
    · have bad := OrderedRing.mul_le_mul_of_nonneg_left (show budget d ≤ 0 by grind) (show 0≤4*a by grind)
      grind
end FirstBoundary
