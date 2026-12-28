import FourTrails
open TwoReadings Trace17
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option Elab.async false

namespace SameSheet

def eqN (a b : Nat) := a = b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allB (f : Bool → Prop) := ∀ i, f i
def block (a b c d e f g h : Nat) (s : List Nat) := a::b::c::d::e::f::g::h::s
def octet (x : Nat) (s : List Nat) := x::s
def endBytes : List Nat := []
def size (s : List Nat) := s.length
def equalBytes (s t : List Nat) := s = t
def windows (s : List Nat) := s.flatMap (fun x => if x=10 then [13,10] else [x])
def yesR := Result.yes
def noR := Result.no
def openR := Result.unresolved
def line (a b c d : Result) := [a,b,c,d]
def equalRows (a b : List Result) := a = b
def checked := [out .fresh,out .dissent,out .copy,out .missing]
def patch (i : Nat) (r : Result) (xs : List Result) := xs.set i r
def allR (p : Result → Prop) := ∀ r,p r
def sameR (a b : Result) := a = b
def force (i j : Nat) (r : Result) := Source17.forces (graph .copy) true 3 4 [i,j] r
def price (r : Result) (n : Nat) := Source17.least (graph .copy) true 3 4 r n
def openField := TwoEndorsements.OneBit TwoEndorsements.allowed
def decodes (xs : List Result) (u v w z : Bool) :=
  ∃ f : Result → Bool → Result,
    line (f (xs[0]?.getD openR) u) (f (xs[1]?.getD openR) v)
      (f (xs[2]?.getD openR) w) (f (xs[3]?.getD openR) z) = checked

def LeftKey : List Nat :=
  block 114 147 228 236 139 18 71 21 (
  block 37 210 112 132 163 109 143 201 (
  block 242 151 169 232 161 146 115 146 (
  block 236 223 105 185 189 158 161 130 (endBytes))))

def LeftBody : List Nat :=
  block 123 34 97 114 116 105 102 97 (
  block 99 116 34 58 34 115 104 97 (
  block 50 53 54 58 53 51 53 102 (
  block 98 53 51 48 57 54 99 98 (
  block 48 102 55 98 100 56 49 51 (
  block 102 56 56 97 98 49 54 49 (
  block 97 51 56 50 51 48 49 50 (
  block 56 50 48 56 98 97 56 49 (
  block 97 98 55 98 102 48 51 99 (
  block 101 100 52 55 102 100 48 55 (
  block 49 54 48 98 34 44 34 99 (
  block 108 97 105 109 34 58 34 68 (
  block 111 32 116 104 101 32 116 119 (
  block 111 32 114 101 112 111 114 116 (
  block 115 32 100 111 99 117 109 101 (
  block 110 116 32 97 32 115 101 99 (
  block 111 110 100 32 109 97 116 99 (
  block 104 105 110 103 32 99 104 101 (
  block 99 107 63 34 44 34 100 101 (
  block 99 105 115 105 111 110 115 34 (
  block 58 123 34 99 111 112 121 34 (
  block 58 34 121 101 115 34 44 34 (
  block 100 105 115 115 101 110 116 34 (
  block 58 34 110 111 34 44 34 102 (
  block 114 101 115 104 34 58 34 121 (
  block 101 115 34 44 34 109 105 115 (
  block 115 105 110 103 34 58 34 111 (
  block 112 101 110 34 125 44 34 112 (
  block 101 114 109 105 115 115 105 111 (
  block 110 115 34 58 123 125 44 34 (
  block 112 114 111 102 105 108 101 34 (
  block 58 34 99 108 101 97 110 45 (
  block 112 101 97 99 104 101 115 46 (
  block 119 111 114 107 105 110 103 45 (
  block 116 101 114 109 115 47 49 34 (
  block 44 34 116 97 115 107 34 58 (
  block 34 67 108 97 115 115 105 102 (
  block 121 32 101 97 99 104 32 99 (
  block 97 115 101 32 105 110 32 116 (
  block 104 101 32 115 121 110 116 104 (
  block 101 116 105 99 32 101 120 112 (
  block 101 114 105 109 101 110 116 32 (
  block 97 98 111 117 116 32 49 55 (
  octet 46 (
  octet 34 (
  octet 125 (endBytes))))))))))))))))))))))))))))))))))))))))))))))

def RightKey : List Nat :=
  block 226 238 21 127 100 105 17 202 (
  block 124 137 239 241 53 7 151 44 (
  block 4 239 189 53 226 135 167 51 (
  block 41 255 186 1 128 224 98 81 (endBytes))))

def RightBody : List Nat :=
  block 123 34 97 114 116 105 102 97 (
  block 99 116 34 58 34 115 104 97 (
  block 50 53 54 58 53 51 53 102 (
  block 98 53 51 48 57 54 99 98 (
  block 48 102 55 98 100 56 49 51 (
  block 102 56 56 97 98 49 54 49 (
  block 97 51 56 50 51 48 49 50 (
  block 56 50 48 56 98 97 56 49 (
  block 97 98 55 98 102 48 51 99 (
  block 101 100 52 55 102 100 48 55 (
  block 49 54 48 98 34 44 34 99 (
  block 108 97 105 109 34 58 34 68 (
  block 111 32 116 104 101 32 116 119 (
  block 111 32 114 101 112 111 114 116 (
  block 115 32 100 111 99 117 109 101 (
  block 110 116 32 97 32 115 101 99 (
  block 111 110 100 32 109 97 116 99 (
  block 104 105 110 103 32 99 104 101 (
  block 99 107 63 34 44 34 100 101 (
  block 99 105 115 105 111 110 115 34 (
  block 58 123 34 99 111 112 121 34 (
  block 58 34 121 101 115 34 44 34 (
  block 100 105 115 115 101 110 116 34 (
  block 58 34 110 111 34 44 34 102 (
  block 114 101 115 104 34 58 34 121 (
  block 101 115 34 44 34 109 105 115 (
  block 115 105 110 103 34 58 34 111 (
  block 112 101 110 34 125 44 34 112 (
  block 101 114 109 105 115 115 105 111 (
  block 110 115 34 58 123 125 44 34 (
  block 112 114 111 102 105 108 101 34 (
  block 58 34 99 108 101 97 110 45 (
  block 112 101 97 99 104 101 115 46 (
  block 119 111 114 107 105 110 103 45 (
  block 116 101 114 109 115 47 49 34 (
  block 44 34 116 97 115 107 34 58 (
  block 34 67 108 97 115 115 105 102 (
  block 121 32 101 97 99 104 32 99 (
  block 97 115 101 32 105 110 32 116 (
  block 104 101 32 115 121 110 116 104 (
  block 101 116 105 99 32 101 120 112 (
  block 101 114 105 109 101 110 116 32 (
  block 97 98 111 117 116 32 49 55 (
  octet 46 (
  octet 34 (
  octet 125 (endBytes))))))))))))))))))))))))))))))))))))))))))))))

def BookSubject : List Nat :=
  block 123 10 32 32 34 113 117 101 (
  block 115 116 105 111 110 34 58 32 (
  block 34 73 115 32 49 55 32 112 (
  block 114 105 109 101 63 34 44 10 (
  block 32 32 34 99 97 115 101 115 (
  block 34 58 32 91 10 32 32 32 (
  block 32 123 10 32 32 32 32 32 (
  block 32 34 105 100 34 58 32 34 (
  block 102 114 101 115 104 34 44 32 (
  block 34 65 34 58 32 34 121 101 (
  block 115 34 44 32 34 66 34 58 (
  block 32 34 121 101 115 34 44 10 (
  block 32 32 32 32 32 32 34 114 (
  block 111 111 116 115 34 58 32 91 (
  block 34 116 114 105 97 108 34 44 (
  block 32 34 108 105 115 116 34 93 (
  block 44 10 32 32 32 32 32 32 (
  block 34 112 97 114 101 110 116 115 (
  block 34 58 32 123 34 65 34 58 (
  block 32 91 34 116 114 105 97 108 (
  block 34 93 44 32 34 66 34 58 (
  block 32 91 34 108 105 115 116 34 (
  block 93 125 10 32 32 32 32 125 (
  block 44 10 32 32 32 32 123 10 (
  block 32 32 32 32 32 32 34 105 (
  block 100 34 58 32 34 100 105 115 (
  block 115 101 110 116 34 44 32 34 (
  block 65 34 58 32 34 121 101 115 (
  block 34 44 32 34 66 34 58 32 (
  block 34 110 111 34 44 10 32 32 (
  block 32 32 32 32 34 114 111 111 (
  block 116 115 34 58 32 91 34 116 (
  block 114 105 97 108 34 44 32 34 (
  block 111 116 104 101 114 34 93 44 (
  block 10 32 32 32 32 32 32 34 (
  block 112 97 114 101 110 116 115 34 (
  block 58 32 123 34 65 34 58 32 (
  block 91 34 116 114 105 97 108 34 (
  block 93 44 32 34 66 34 58 32 (
  block 91 34 111 116 104 101 114 34 (
  block 93 125 10 32 32 32 32 125 (
  block 44 10 32 32 32 32 123 10 (
  block 32 32 32 32 32 32 34 105 (
  block 100 34 58 32 34 99 111 112 (
  block 121 34 44 32 34 65 34 58 (
  block 32 34 121 101 115 34 44 32 (
  block 34 66 34 58 32 34 121 101 (
  block 115 34 44 10 32 32 32 32 (
  block 32 32 34 114 111 111 116 115 (
  block 34 58 32 91 34 116 114 105 (
  block 97 108 34 93 44 10 32 32 (
  block 32 32 32 32 34 112 97 114 (
  block 101 110 116 115 34 58 32 123 (
  block 34 65 34 58 32 91 34 116 (
  block 114 105 97 108 34 93 44 32 (
  block 34 66 34 58 32 91 34 108 (
  block 101 100 103 101 114 34 93 44 (
  block 32 34 108 101 100 103 101 114 (
  block 34 58 32 91 34 65 34 93 (
  block 125 10 32 32 32 32 125 44 (
  block 10 32 32 32 32 123 10 32 (
  block 32 32 32 32 32 34 105 100 (
  block 34 58 32 34 109 105 115 115 (
  block 105 110 103 34 44 32 34 65 (
  block 34 58 32 34 121 101 115 34 (
  block 44 32 34 66 34 58 32 34 (
  block 121 101 115 34 44 10 32 32 (
  block 32 32 32 32 34 114 111 111 (
  block 116 115 34 58 32 91 34 116 (
  block 114 105 97 108 34 93 44 10 (
  block 32 32 32 32 32 32 34 112 (
  block 97 114 101 110 116 115 34 58 (
  block 32 123 34 65 34 58 32 91 (
  block 34 116 114 105 97 108 34 93 (
  block 44 32 34 66 34 58 32 91 (
  block 34 117 110 107 110 111 119 110 (
  block 34 93 125 10 32 32 32 32 (
  block 125 10 32 32 93 10 125 10 (endBytes))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def CleanSubject : List Nat :=
  block 123 13 10 32 32 34 113 117 (
  block 101 115 116 105 111 110 34 58 (
  block 32 34 73 115 32 49 55 32 (
  block 112 114 105 109 101 63 34 44 (
  block 13 10 32 32 34 99 97 115 (
  block 101 115 34 58 32 91 13 10 (
  block 32 32 32 32 123 13 10 32 (
  block 32 32 32 32 32 34 105 100 (
  block 34 58 32 34 102 114 101 115 (
  block 104 34 44 32 34 65 34 58 (
  block 32 34 121 101 115 34 44 32 (
  block 34 66 34 58 32 34 121 101 (
  block 115 34 44 13 10 32 32 32 (
  block 32 32 32 34 114 111 111 116 (
  block 115 34 58 32 91 34 116 114 (
  block 105 97 108 34 44 32 34 108 (
  block 105 115 116 34 93 44 13 10 (
  block 32 32 32 32 32 32 34 112 (
  block 97 114 101 110 116 115 34 58 (
  block 32 123 34 65 34 58 32 91 (
  block 34 116 114 105 97 108 34 93 (
  block 44 32 34 66 34 58 32 91 (
  block 34 108 105 115 116 34 93 125 (
  block 13 10 32 32 32 32 125 44 (
  block 13 10 32 32 32 32 123 13 (
  block 10 32 32 32 32 32 32 34 (
  block 105 100 34 58 32 34 100 105 (
  block 115 115 101 110 116 34 44 32 (
  block 34 65 34 58 32 34 121 101 (
  block 115 34 44 32 34 66 34 58 (
  block 32 34 110 111 34 44 13 10 (
  block 32 32 32 32 32 32 34 114 (
  block 111 111 116 115 34 58 32 91 (
  block 34 116 114 105 97 108 34 44 (
  block 32 34 111 116 104 101 114 34 (
  block 93 44 13 10 32 32 32 32 (
  block 32 32 34 112 97 114 101 110 (
  block 116 115 34 58 32 123 34 65 (
  block 34 58 32 91 34 116 114 105 (
  block 97 108 34 93 44 32 34 66 (
  block 34 58 32 91 34 111 116 104 (
  block 101 114 34 93 125 13 10 32 (
  block 32 32 32 125 44 13 10 32 (
  block 32 32 32 123 13 10 32 32 (
  block 32 32 32 32 34 105 100 34 (
  block 58 32 34 99 111 112 121 34 (
  block 44 32 34 65 34 58 32 34 (
  block 121 101 115 34 44 32 34 66 (
  block 34 58 32 34 121 101 115 34 (
  block 44 13 10 32 32 32 32 32 (
  block 32 34 114 111 111 116 115 34 (
  block 58 32 91 34 116 114 105 97 (
  block 108 34 93 44 13 10 32 32 (
  block 32 32 32 32 34 112 97 114 (
  block 101 110 116 115 34 58 32 123 (
  block 34 65 34 58 32 91 34 116 (
  block 114 105 97 108 34 93 44 32 (
  block 34 66 34 58 32 91 34 108 (
  block 101 100 103 101 114 34 93 44 (
  block 32 34 108 101 100 103 101 114 (
  block 34 58 32 91 34 65 34 93 (
  block 125 13 10 32 32 32 32 125 (
  block 44 13 10 32 32 32 32 123 (
  block 13 10 32 32 32 32 32 32 (
  block 34 105 100 34 58 32 34 109 (
  block 105 115 115 105 110 103 34 44 (
  block 32 34 65 34 58 32 34 121 (
  block 101 115 34 44 32 34 66 34 (
  block 58 32 34 121 101 115 34 44 (
  block 13 10 32 32 32 32 32 32 (
  block 34 114 111 111 116 115 34 58 (
  block 32 91 34 116 114 105 97 108 (
  block 34 93 44 13 10 32 32 32 (
  block 32 32 32 34 112 97 114 101 (
  block 110 116 115 34 58 32 123 34 (
  block 65 34 58 32 91 34 116 114 (
  block 105 97 108 34 93 44 32 34 (
  block 66 34 58 32 91 34 117 110 (
  block 107 110 111 119 110 34 93 125 (
  block 13 10 32 32 32 32 125 13 (
  block 10 32 32 93 13 10 125 13 (
  octet 10 (endBytes))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def LeftClaim : List Result :=
line yesR noR yesR openR

def RightClaim : List Result :=
line yesR noR yesR openR

def KeysLaw : Prop :=
both (eqN (size LeftKey) 32) (both (eqN (size RightKey) 32) (negP (equalBytes LeftKey RightKey)))

def BodyLaw : Prop :=
both (eqN (size LeftBody) 347) (equalBytes LeftBody RightBody)

def BytesLaw : Prop :=
both (eqN (size BookSubject) 624)
 (both (eqN (size CleanSubject) 649)
 (both (equalBytes (windows BookSubject) CleanSubject) (negP (equalBytes BookSubject CleanSubject))))

def AnswersLaw : Prop :=
both (equalRows LeftClaim RightClaim)
 (both (equalRows checked (line yesR noR noR openR)) (negP (equalRows LeftClaim checked)))

def RepairLaw : Prop :=
allN (fun i => allR (fun r => iffP (equalRows (patch i r LeftClaim) checked)
 (both (eqN i 2) (sameR r noR))))

def EvidenceLaw : Prop :=
both (force 4 5 noR) (price noR 2)

def HintLaw : Prop :=
allB (fun u => allB (fun v => allB (fun w => allB (fun z =>
 iffP (decodes LeftClaim u v w z) (negP (eqB u w))))))

def LimitsLaw : Prop :=
negP openField

theorem keys_law : KeysLaw := by
  exact ⟨rfl,rfl, by intro h; have b := congrArg List.head? h; contradiction⟩

theorem body_law : BodyLaw := by
  exact ⟨rfl,rfl⟩

theorem bytes_law : BytesLaw := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro h
  have a : 624 = 649 := congrArg List.length h
  contradiction

theorem answers_law : AnswersLaw := by
  refine ⟨rfl,Trace17.answers,?_⟩
  intro h
  have a : LeftClaim = line yesR noR noR openR := Eq.trans h Trace17.answers
  have b := congrArg (fun xs => xs[2]?) a
  contradiction

theorem repair_law : RepairLaw := by
  intro i r
  unfold equalRows checked iffP
  rw [Trace17.answers]
  match i with
  | 0 | 1 | 2 | 3 | n+4 =>
    cases r <;> simp [LeftClaim,line,patch,List.set,both,noR,yesR,openR,sameR,eqN]

theorem evidence_law : EvidenceLaw := by
  exact ⟨Trace17.receipt,Trace17.copy_cost⟩

theorem hint_law : HintLaw := by
  intro u v w z
  constructor
  · rintro ⟨f,a⟩ e
    change u = w at e
    subst w
    have b : [f .yes u,f .no v,f .yes u,f .unresolved z] = [.yes,.no,.no,.unresolved] :=
      a.trans Trace17.answers
    simp at b
    exact Result.noConfusion (b.1.symm.trans b.2.2.1)
  · intro h
    refine ⟨fun r bit => if r = .yes ∧ bit = w then .no else r, ?_⟩
    change u ≠ w at h
    unfold checked
    rw [Trace17.answers]
    simp [LeftClaim,line,noR,yesR,openR,h]

theorem limits_law : LimitsLaw := by
  exact TwoEndorsements.short_law

end SameSheet
