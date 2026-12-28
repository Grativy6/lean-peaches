import BeforeTheTrip

open RunNames BlindTables SecondPeak OneMoreBit CallSheet TwoAtTheTill FiveFaces BeforeTheTrip

def faceFirst (data : Bits) : Bits := atB data 7 :: data.take 7
def sourceRows (mode : Nat) : Codes := if mode=1 then Protected else Plain sample
def checkedRows (mode : Nat) : Codes := if mode=0 then Plain sample else Protected
def delivered (mode : Nat) (raw : Bits) : Bits := if mode=1 then faceFirst raw else raw
def assess (mode : Nat) (raw : Bits) : Bits := if mode=2 then Recheck raw else delivered mode raw
def inspected (mode : Nat) (used : Bits) : Bits := if mode=0 then used else faceFirst used
def profile (c : Codes) (x : Bits) : Row := Universe.map (fun i => mismatch (c i) x)
def valid (mode : Nat) (raw used : Bits) (wire measure : Row) (verdict : Nat) :=
  mode<3 ∧ raw.length=(if mode=1 then 8 else 7) ∧ used.length=(if mode=0 then 7 else 8) ∧
  assess mode raw = inspected mode used ∧
  profile (sourceRows mode) (delivered mode raw)=wire ∧
  profile (checkedRows mode) (assess mode raw)=measure ∧
  Nearest Universe (checkedRows mode) (assess mode raw)=verdict

private theorem certify (m : Nat) (x z : Bits) (a b : Row) (d : Nat)
    (h : decide (m<3)=true)
    (fr : x.length=(if m=1 then 8 else 7))
    (fz : z.length=(if m=0 then 7 else 8))
    (u : assess m x=inspected m z)
    (v : profile (sourceRows m) (delivered m x)=a)
    (w : profile (checkedRows m) (assess m x)=b)
    (q : Nearest Universe (checkedRows m) (assess m x)=d) :
    valid m x z a b d := ⟨of_decide_eq_true h,fr,fz,u,v,w,q⟩
theorem case_0 : valid 1 [false, true, true, false, true, true, false, false] [false, true, true, false, true, true, false, false] [2, 4, 2, 2, 6, 6, 4, 6] [2, 4, 2, 2, 6, 6, 4, 6] 0 := by
  exact certify 1 [false, true, true, false, true, true, false, false] [false, true, true, false, true, true, false, false] [2, 4, 2, 2, 6, 6, 4, 6] [2, 4, 2, 2, 6, 6, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
