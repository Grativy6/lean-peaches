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
theorem case_0 : valid 0 [false, false, false, false, false, false, false] [false, false, false, false, false, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 3, 4, 3, 3, 3] 0 := by
  exact certify 0 [false, false, false, false, false, false, false] [false, false, false, false, false, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 3, 4, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_1 : valid 0 [false, false, false, false, false, false, true] [false, false, false, false, false, false, true] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 4, 3, 4, 4, 2] 0 := by
  exact certify 0 [false, false, false, false, false, false, true] [false, false, false, false, false, false, true] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 4, 3, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_2 : valid 0 [false, false, false, false, false, true, false] [false, false, false, false, false, true, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 4, 3, 4, 2, 4] 0 := by
  exact certify 0 [false, false, false, false, false, true, false] [false, false, false, false, false, true, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 4, 3, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_3 : valid 0 [false, false, false, false, false, true, true] [false, false, false, false, false, true, true] [4, 4, 2, 5, 2, 5, 3, 3] [4, 4, 2, 5, 2, 5, 3, 3] 0 := by
  exact certify 0 [false, false, false, false, false, true, true] [false, false, false, false, false, true, true] [4, 4, 2, 5, 2, 5, 3, 3] [4, 4, 2, 5, 2, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_4 : valid 0 [false, false, false, false, true, false, false] [false, false, false, false, true, false, false] [3, 3, 5, 2, 5, 2, 4, 4] [3, 3, 5, 2, 5, 2, 4, 4] 0 := by
  exact certify 0 [false, false, false, false, true, false, false] [false, false, false, false, true, false, false] [3, 3, 5, 2, 5, 2, 4, 4] [3, 3, 5, 2, 5, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_5 : valid 0 [false, false, false, false, true, false, true] [false, false, false, false, true, false, true] [4, 2, 4, 3, 4, 3, 5, 3] [4, 2, 4, 3, 4, 3, 5, 3] 0 := by
  exact certify 0 [false, false, false, false, true, false, true] [false, false, false, false, true, false, true] [4, 2, 4, 3, 4, 3, 5, 3] [4, 2, 4, 3, 4, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_6 : valid 0 [false, false, false, false, true, true, false] [false, false, false, false, true, true, false] [2, 4, 4, 3, 4, 3, 3, 5] [2, 4, 4, 3, 4, 3, 3, 5] 0 := by
  exact certify 0 [false, false, false, false, true, true, false] [false, false, false, false, true, true, false] [2, 4, 4, 3, 4, 3, 3, 5] [2, 4, 4, 3, 4, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_7 : valid 0 [false, false, false, false, true, true, true] [false, false, false, false, true, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [3, 3, 3, 4, 3, 4, 4, 4] 0 := by
  exact certify 0 [false, false, false, false, true, true, true] [false, false, false, false, true, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [3, 3, 3, 4, 3, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_8 : valid 0 [false, false, false, true, false, false, false] [false, false, false, true, false, false, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 4, 3, 2, 4, 4] 0 := by
  exact certify 0 [false, false, false, true, false, false, false] [false, false, false, true, false, false, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 4, 3, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_9 : valid 0 [false, false, false, true, false, false, true] [false, false, false, true, false, false, true] [4, 2, 4, 5, 2, 3, 5, 3] [4, 2, 4, 5, 2, 3, 5, 3] 0 := by
  exact certify 0 [false, false, false, true, false, false, true] [false, false, false, true, false, false, true] [4, 2, 4, 5, 2, 3, 5, 3] [4, 2, 4, 5, 2, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_10 : valid 0 [false, false, false, true, false, true, false] [false, false, false, true, false, true, false] [2, 4, 4, 5, 2, 3, 3, 5] [2, 4, 4, 5, 2, 3, 3, 5] 0 := by
  exact certify 0 [false, false, false, true, false, true, false] [false, false, false, true, false, true, false] [2, 4, 4, 5, 2, 3, 3, 5] [2, 4, 4, 5, 2, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_11 : valid 0 [false, false, false, true, false, true, true] [false, false, false, true, false, true, true] [3, 3, 3, 6, 1, 4, 4, 4] [3, 3, 3, 6, 1, 4, 4, 4] 5 := by
  exact certify 0 [false, false, false, true, false, true, true] [false, false, false, true, false, true, true] [3, 3, 3, 6, 1, 4, 4, 4] [3, 3, 3, 6, 1, 4, 4, 4] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_12 : valid 0 [false, false, false, true, true, false, false] [false, false, false, true, true, false, false] [2, 2, 6, 3, 4, 1, 5, 5] [2, 2, 6, 3, 4, 1, 5, 5] 6 := by
  exact certify 0 [false, false, false, true, true, false, false] [false, false, false, true, true, false, false] [2, 2, 6, 3, 4, 1, 5, 5] [2, 2, 6, 3, 4, 1, 5, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_13 : valid 0 [false, false, false, true, true, false, true] [false, false, false, true, true, false, true] [3, 1, 5, 4, 3, 2, 6, 4] [3, 1, 5, 4, 3, 2, 6, 4] 2 := by
  exact certify 0 [false, false, false, true, true, false, true] [false, false, false, true, true, false, true] [3, 1, 5, 4, 3, 2, 6, 4] [3, 1, 5, 4, 3, 2, 6, 4] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_14 : valid 0 [false, false, false, true, true, true, false] [false, false, false, true, true, true, false] [1, 3, 5, 4, 3, 2, 4, 6] [1, 3, 5, 4, 3, 2, 4, 6] 1 := by
  exact certify 0 [false, false, false, true, true, true, false] [false, false, false, true, true, true, false] [1, 3, 5, 4, 3, 2, 4, 6] [1, 3, 5, 4, 3, 2, 4, 6] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_15 : valid 0 [false, false, false, true, true, true, true] [false, false, false, true, true, true, true] [2, 2, 4, 5, 2, 3, 5, 5] [2, 2, 4, 5, 2, 3, 5, 5] 0 := by
  exact certify 0 [false, false, false, true, true, true, true] [false, false, false, true, true, true, true] [2, 2, 4, 5, 2, 3, 5, 5] [2, 2, 4, 5, 2, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_16 : valid 0 [false, false, true, false, false, false, false] [false, false, true, false, false, false, false] [3, 5, 3, 2, 5, 4, 2, 4] [3, 5, 3, 2, 5, 4, 2, 4] 0 := by
  exact certify 0 [false, false, true, false, false, false, false] [false, false, true, false, false, false, false] [3, 5, 3, 2, 5, 4, 2, 4] [3, 5, 3, 2, 5, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_17 : valid 0 [false, false, true, false, false, false, true] [false, false, true, false, false, false, true] [4, 4, 2, 3, 4, 5, 3, 3] [4, 4, 2, 3, 4, 5, 3, 3] 0 := by
  exact certify 0 [false, false, true, false, false, false, true] [false, false, true, false, false, false, true] [4, 4, 2, 3, 4, 5, 3, 3] [4, 4, 2, 3, 4, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_18 : valid 0 [false, false, true, false, false, true, false] [false, false, true, false, false, true, false] [2, 6, 2, 3, 4, 5, 1, 5] [2, 6, 2, 3, 4, 5, 1, 5] 7 := by
  exact certify 0 [false, false, true, false, false, true, false] [false, false, true, false, false, true, false] [2, 6, 2, 3, 4, 5, 1, 5] [2, 6, 2, 3, 4, 5, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_19 : valid 0 [false, false, true, false, false, true, true] [false, false, true, false, false, true, true] [3, 5, 1, 4, 3, 6, 2, 4] [3, 5, 1, 4, 3, 6, 2, 4] 3 := by
  exact certify 0 [false, false, true, false, false, true, true] [false, false, true, false, false, true, true] [3, 5, 1, 4, 3, 6, 2, 4] [3, 5, 1, 4, 3, 6, 2, 4] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_20 : valid 0 [false, false, true, false, true, false, false] [false, false, true, false, true, false, false] [2, 4, 4, 1, 6, 3, 3, 5] [2, 4, 4, 1, 6, 3, 3, 5] 4 := by
  exact certify 0 [false, false, true, false, true, false, false] [false, false, true, false, true, false, false] [2, 4, 4, 1, 6, 3, 3, 5] [2, 4, 4, 1, 6, 3, 3, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_21 : valid 0 [false, false, true, false, true, false, true] [false, false, true, false, true, false, true] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 2, 5, 4, 4, 4] 0 := by
  exact certify 0 [false, false, true, false, true, false, true] [false, false, true, false, true, false, true] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 2, 5, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_22 : valid 0 [false, false, true, false, true, true, false] [false, false, true, false, true, true, false] [1, 5, 3, 2, 5, 4, 2, 6] [1, 5, 3, 2, 5, 4, 2, 6] 1 := by
  exact certify 0 [false, false, true, false, true, true, false] [false, false, true, false, true, true, false] [1, 5, 3, 2, 5, 4, 2, 6] [1, 5, 3, 2, 5, 4, 2, 6] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_23 : valid 0 [false, false, true, false, true, true, true] [false, false, true, false, true, true, true] [2, 4, 2, 3, 4, 5, 3, 5] [2, 4, 2, 3, 4, 5, 3, 5] 0 := by
  exact certify 0 [false, false, true, false, true, true, true] [false, false, true, false, true, true, true] [2, 4, 2, 3, 4, 5, 3, 5] [2, 4, 2, 3, 4, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_24 : valid 0 [false, false, true, true, false, false, false] [false, false, true, true, false, false, false] [2, 4, 4, 3, 4, 3, 3, 5] [2, 4, 4, 3, 4, 3, 3, 5] 0 := by
  exact certify 0 [false, false, true, true, false, false, false] [false, false, true, true, false, false, false] [2, 4, 4, 3, 4, 3, 3, 5] [2, 4, 4, 3, 4, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_25 : valid 0 [false, false, true, true, false, false, true] [false, false, true, true, false, false, true] [3, 3, 3, 4, 3, 4, 4, 4] [3, 3, 3, 4, 3, 4, 4, 4] 0 := by
  exact certify 0 [false, false, true, true, false, false, true] [false, false, true, true, false, false, true] [3, 3, 3, 4, 3, 4, 4, 4] [3, 3, 3, 4, 3, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_26 : valid 0 [false, false, true, true, false, true, false] [false, false, true, true, false, true, false] [1, 5, 3, 4, 3, 4, 2, 6] [1, 5, 3, 4, 3, 4, 2, 6] 1 := by
  exact certify 0 [false, false, true, true, false, true, false] [false, false, true, true, false, true, false] [1, 5, 3, 4, 3, 4, 2, 6] [1, 5, 3, 4, 3, 4, 2, 6] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_27 : valid 0 [false, false, true, true, false, true, true] [false, false, true, true, false, true, true] [2, 4, 2, 5, 2, 5, 3, 5] [2, 4, 2, 5, 2, 5, 3, 5] 0 := by
  exact certify 0 [false, false, true, true, false, true, true] [false, false, true, true, false, true, true] [2, 4, 2, 5, 2, 5, 3, 5] [2, 4, 2, 5, 2, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_28 : valid 0 [false, false, true, true, true, false, false] [false, false, true, true, true, false, false] [1, 3, 5, 2, 5, 2, 4, 6] [1, 3, 5, 2, 5, 2, 4, 6] 1 := by
  exact certify 0 [false, false, true, true, true, false, false] [false, false, true, true, true, false, false] [1, 3, 5, 2, 5, 2, 4, 6] [1, 3, 5, 2, 5, 2, 4, 6] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_29 : valid 0 [false, false, true, true, true, false, true] [false, false, true, true, true, false, true] [2, 2, 4, 3, 4, 3, 5, 5] [2, 2, 4, 3, 4, 3, 5, 5] 0 := by
  exact certify 0 [false, false, true, true, true, false, true] [false, false, true, true, true, false, true] [2, 2, 4, 3, 4, 3, 5, 5] [2, 2, 4, 3, 4, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_30 : valid 0 [false, false, true, true, true, true, false] [false, false, true, true, true, true, false] [0, 4, 4, 3, 4, 3, 3, 7] [0, 4, 4, 3, 4, 3, 3, 7] 1 := by
  exact certify 0 [false, false, true, true, true, true, false] [false, false, true, true, true, true, false] [0, 4, 4, 3, 4, 3, 3, 7] [0, 4, 4, 3, 4, 3, 3, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_31 : valid 0 [false, false, true, true, true, true, true] [false, false, true, true, true, true, true] [1, 3, 3, 4, 3, 4, 4, 6] [1, 3, 3, 4, 3, 4, 4, 6] 1 := by
  exact certify 0 [false, false, true, true, true, true, true] [false, false, true, true, true, true, true] [1, 3, 3, 4, 3, 4, 4, 6] [1, 3, 3, 4, 3, 4, 4, 6] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_32 : valid 0 [false, true, false, false, false, false, false] [false, true, false, false, false, false, false] [5, 3, 3, 2, 5, 4, 4, 2] [5, 3, 3, 2, 5, 4, 4, 2] 0 := by
  exact certify 0 [false, true, false, false, false, false, false] [false, true, false, false, false, false, false] [5, 3, 3, 2, 5, 4, 4, 2] [5, 3, 3, 2, 5, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_33 : valid 0 [false, true, false, false, false, false, true] [false, true, false, false, false, false, true] [6, 2, 2, 3, 4, 5, 5, 1] [6, 2, 2, 3, 4, 5, 5, 1] 8 := by
  exact certify 0 [false, true, false, false, false, false, true] [false, true, false, false, false, false, true] [6, 2, 2, 3, 4, 5, 5, 1] [6, 2, 2, 3, 4, 5, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_34 : valid 0 [false, true, false, false, false, true, false] [false, true, false, false, false, true, false] [4, 4, 2, 3, 4, 5, 3, 3] [4, 4, 2, 3, 4, 5, 3, 3] 0 := by
  exact certify 0 [false, true, false, false, false, true, false] [false, true, false, false, false, true, false] [4, 4, 2, 3, 4, 5, 3, 3] [4, 4, 2, 3, 4, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_35 : valid 0 [false, true, false, false, false, true, true] [false, true, false, false, false, true, true] [5, 3, 1, 4, 3, 6, 4, 2] [5, 3, 1, 4, 3, 6, 4, 2] 3 := by
  exact certify 0 [false, true, false, false, false, true, true] [false, true, false, false, false, true, true] [5, 3, 1, 4, 3, 6, 4, 2] [5, 3, 1, 4, 3, 6, 4, 2] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_36 : valid 0 [false, true, false, false, true, false, false] [false, true, false, false, true, false, false] [4, 2, 4, 1, 6, 3, 5, 3] [4, 2, 4, 1, 6, 3, 5, 3] 4 := by
  exact certify 0 [false, true, false, false, true, false, false] [false, true, false, false, true, false, false] [4, 2, 4, 1, 6, 3, 5, 3] [4, 2, 4, 1, 6, 3, 5, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_37 : valid 0 [false, true, false, false, true, false, true] [false, true, false, false, true, false, true] [5, 1, 3, 2, 5, 4, 6, 2] [5, 1, 3, 2, 5, 4, 6, 2] 2 := by
  exact certify 0 [false, true, false, false, true, false, true] [false, true, false, false, true, false, true] [5, 1, 3, 2, 5, 4, 6, 2] [5, 1, 3, 2, 5, 4, 6, 2] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_38 : valid 0 [false, true, false, false, true, true, false] [false, true, false, false, true, true, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 2, 5, 4, 4, 4] 0 := by
  exact certify 0 [false, true, false, false, true, true, false] [false, true, false, false, true, true, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 2, 5, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_39 : valid 0 [false, true, false, false, true, true, true] [false, true, false, false, true, true, true] [4, 2, 2, 3, 4, 5, 5, 3] [4, 2, 2, 3, 4, 5, 5, 3] 0 := by
  exact certify 0 [false, true, false, false, true, true, true] [false, true, false, false, true, true, true] [4, 2, 2, 3, 4, 5, 5, 3] [4, 2, 2, 3, 4, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_40 : valid 0 [false, true, false, true, false, false, false] [false, true, false, true, false, false, false] [4, 2, 4, 3, 4, 3, 5, 3] [4, 2, 4, 3, 4, 3, 5, 3] 0 := by
  exact certify 0 [false, true, false, true, false, false, false] [false, true, false, true, false, false, false] [4, 2, 4, 3, 4, 3, 5, 3] [4, 2, 4, 3, 4, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_41 : valid 0 [false, true, false, true, false, false, true] [false, true, false, true, false, false, true] [5, 1, 3, 4, 3, 4, 6, 2] [5, 1, 3, 4, 3, 4, 6, 2] 2 := by
  exact certify 0 [false, true, false, true, false, false, true] [false, true, false, true, false, false, true] [5, 1, 3, 4, 3, 4, 6, 2] [5, 1, 3, 4, 3, 4, 6, 2] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_42 : valid 0 [false, true, false, true, false, true, false] [false, true, false, true, false, true, false] [3, 3, 3, 4, 3, 4, 4, 4] [3, 3, 3, 4, 3, 4, 4, 4] 0 := by
  exact certify 0 [false, true, false, true, false, true, false] [false, true, false, true, false, true, false] [3, 3, 3, 4, 3, 4, 4, 4] [3, 3, 3, 4, 3, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_43 : valid 0 [false, true, false, true, false, true, true] [false, true, false, true, false, true, true] [4, 2, 2, 5, 2, 5, 5, 3] [4, 2, 2, 5, 2, 5, 5, 3] 0 := by
  exact certify 0 [false, true, false, true, false, true, true] [false, true, false, true, false, true, true] [4, 2, 2, 5, 2, 5, 5, 3] [4, 2, 2, 5, 2, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_44 : valid 0 [false, true, false, true, true, false, false] [false, true, false, true, true, false, false] [3, 1, 5, 2, 5, 2, 6, 4] [3, 1, 5, 2, 5, 2, 6, 4] 2 := by
  exact certify 0 [false, true, false, true, true, false, false] [false, true, false, true, true, false, false] [3, 1, 5, 2, 5, 2, 6, 4] [3, 1, 5, 2, 5, 2, 6, 4] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_45 : valid 0 [false, true, false, true, true, false, true] [false, true, false, true, true, false, true] [4, 0, 4, 3, 4, 3, 7, 3] [4, 0, 4, 3, 4, 3, 7, 3] 2 := by
  exact certify 0 [false, true, false, true, true, false, true] [false, true, false, true, true, false, true] [4, 0, 4, 3, 4, 3, 7, 3] [4, 0, 4, 3, 4, 3, 7, 3] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_46 : valid 0 [false, true, false, true, true, true, false] [false, true, false, true, true, true, false] [2, 2, 4, 3, 4, 3, 5, 5] [2, 2, 4, 3, 4, 3, 5, 5] 0 := by
  exact certify 0 [false, true, false, true, true, true, false] [false, true, false, true, true, true, false] [2, 2, 4, 3, 4, 3, 5, 5] [2, 2, 4, 3, 4, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_47 : valid 0 [false, true, false, true, true, true, true] [false, true, false, true, true, true, true] [3, 1, 3, 4, 3, 4, 6, 4] [3, 1, 3, 4, 3, 4, 6, 4] 2 := by
  exact certify 0 [false, true, false, true, true, true, true] [false, true, false, true, true, true, true] [3, 1, 3, 4, 3, 4, 6, 4] [3, 1, 3, 4, 3, 4, 6, 4] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_48 : valid 0 [false, true, true, false, false, false, false] [false, true, true, false, false, false, false] [4, 4, 2, 1, 6, 5, 3, 3] [4, 4, 2, 1, 6, 5, 3, 3] 4 := by
  exact certify 0 [false, true, true, false, false, false, false] [false, true, true, false, false, false, false] [4, 4, 2, 1, 6, 5, 3, 3] [4, 4, 2, 1, 6, 5, 3, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_49 : valid 0 [false, true, true, false, false, false, true] [false, true, true, false, false, false, true] [5, 3, 1, 2, 5, 6, 4, 2] [5, 3, 1, 2, 5, 6, 4, 2] 3 := by
  exact certify 0 [false, true, true, false, false, false, true] [false, true, true, false, false, false, true] [5, 3, 1, 2, 5, 6, 4, 2] [5, 3, 1, 2, 5, 6, 4, 2] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_50 : valid 0 [false, true, true, false, false, true, false] [false, true, true, false, false, true, false] [3, 5, 1, 2, 5, 6, 2, 4] [3, 5, 1, 2, 5, 6, 2, 4] 3 := by
  exact certify 0 [false, true, true, false, false, true, false] [false, true, true, false, false, true, false] [3, 5, 1, 2, 5, 6, 2, 4] [3, 5, 1, 2, 5, 6, 2, 4] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_51 : valid 0 [false, true, true, false, false, true, true] [false, true, true, false, false, true, true] [4, 4, 0, 3, 4, 7, 3, 3] [4, 4, 0, 3, 4, 7, 3, 3] 3 := by
  exact certify 0 [false, true, true, false, false, true, true] [false, true, true, false, false, true, true] [4, 4, 0, 3, 4, 7, 3, 3] [4, 4, 0, 3, 4, 7, 3, 3] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_52 : valid 0 [false, true, true, false, true, false, false] [false, true, true, false, true, false, false] [3, 3, 3, 0, 7, 4, 4, 4] [3, 3, 3, 0, 7, 4, 4, 4] 4 := by
  exact certify 0 [false, true, true, false, true, false, false] [false, true, true, false, true, false, false] [3, 3, 3, 0, 7, 4, 4, 4] [3, 3, 3, 0, 7, 4, 4, 4] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_53 : valid 0 [false, true, true, false, true, false, true] [false, true, true, false, true, false, true] [4, 2, 2, 1, 6, 5, 5, 3] [4, 2, 2, 1, 6, 5, 5, 3] 4 := by
  exact certify 0 [false, true, true, false, true, false, true] [false, true, true, false, true, false, true] [4, 2, 2, 1, 6, 5, 5, 3] [4, 2, 2, 1, 6, 5, 5, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_54 : valid 0 [false, true, true, false, true, true, false] [false, true, true, false, true, true, false] [2, 4, 2, 1, 6, 5, 3, 5] [2, 4, 2, 1, 6, 5, 3, 5] 4 := by
  exact certify 0 [false, true, true, false, true, true, false] [false, true, true, false, true, true, false] [2, 4, 2, 1, 6, 5, 3, 5] [2, 4, 2, 1, 6, 5, 3, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_55 : valid 0 [false, true, true, false, true, true, true] [false, true, true, false, true, true, true] [3, 3, 1, 2, 5, 6, 4, 4] [3, 3, 1, 2, 5, 6, 4, 4] 3 := by
  exact certify 0 [false, true, true, false, true, true, true] [false, true, true, false, true, true, true] [3, 3, 1, 2, 5, 6, 4, 4] [3, 3, 1, 2, 5, 6, 4, 4] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_56 : valid 0 [false, true, true, true, false, false, false] [false, true, true, true, false, false, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 2, 5, 4, 4, 4] 0 := by
  exact certify 0 [false, true, true, true, false, false, false] [false, true, true, true, false, false, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 2, 5, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_57 : valid 0 [false, true, true, true, false, false, true] [false, true, true, true, false, false, true] [4, 2, 2, 3, 4, 5, 5, 3] [4, 2, 2, 3, 4, 5, 5, 3] 0 := by
  exact certify 0 [false, true, true, true, false, false, true] [false, true, true, true, false, false, true] [4, 2, 2, 3, 4, 5, 5, 3] [4, 2, 2, 3, 4, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_58 : valid 0 [false, true, true, true, false, true, false] [false, true, true, true, false, true, false] [2, 4, 2, 3, 4, 5, 3, 5] [2, 4, 2, 3, 4, 5, 3, 5] 0 := by
  exact certify 0 [false, true, true, true, false, true, false] [false, true, true, true, false, true, false] [2, 4, 2, 3, 4, 5, 3, 5] [2, 4, 2, 3, 4, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_59 : valid 0 [false, true, true, true, false, true, true] [false, true, true, true, false, true, true] [3, 3, 1, 4, 3, 6, 4, 4] [3, 3, 1, 4, 3, 6, 4, 4] 3 := by
  exact certify 0 [false, true, true, true, false, true, true] [false, true, true, true, false, true, true] [3, 3, 1, 4, 3, 6, 4, 4] [3, 3, 1, 4, 3, 6, 4, 4] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_60 : valid 0 [false, true, true, true, true, false, false] [false, true, true, true, true, false, false] [2, 2, 4, 1, 6, 3, 5, 5] [2, 2, 4, 1, 6, 3, 5, 5] 4 := by
  exact certify 0 [false, true, true, true, true, false, false] [false, true, true, true, true, false, false] [2, 2, 4, 1, 6, 3, 5, 5] [2, 2, 4, 1, 6, 3, 5, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_61 : valid 0 [false, true, true, true, true, false, true] [false, true, true, true, true, false, true] [3, 1, 3, 2, 5, 4, 6, 4] [3, 1, 3, 2, 5, 4, 6, 4] 2 := by
  exact certify 0 [false, true, true, true, true, false, true] [false, true, true, true, true, false, true] [3, 1, 3, 2, 5, 4, 6, 4] [3, 1, 3, 2, 5, 4, 6, 4] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_62 : valid 0 [false, true, true, true, true, true, false] [false, true, true, true, true, true, false] [1, 3, 3, 2, 5, 4, 4, 6] [1, 3, 3, 2, 5, 4, 4, 6] 1 := by
  exact certify 0 [false, true, true, true, true, true, false] [false, true, true, true, true, true, false] [1, 3, 3, 2, 5, 4, 4, 6] [1, 3, 3, 2, 5, 4, 4, 6] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_63 : valid 0 [false, true, true, true, true, true, true] [false, true, true, true, true, true, true] [2, 2, 2, 3, 4, 5, 5, 5] [2, 2, 2, 3, 4, 5, 5, 5] 0 := by
  exact certify 0 [false, true, true, true, true, true, true] [false, true, true, true, true, true, true] [2, 2, 2, 3, 4, 5, 5, 5] [2, 2, 2, 3, 4, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_64 : valid 0 [true, false, false, false, false, false, false] [true, false, false, false, false, false, false] [5, 5, 5, 4, 3, 2, 2, 2] [5, 5, 5, 4, 3, 2, 2, 2] 0 := by
  exact certify 0 [true, false, false, false, false, false, false] [true, false, false, false, false, false, false] [5, 5, 5, 4, 3, 2, 2, 2] [5, 5, 5, 4, 3, 2, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_65 : valid 0 [true, false, false, false, false, false, true] [true, false, false, false, false, false, true] [6, 4, 4, 5, 2, 3, 3, 1] [6, 4, 4, 5, 2, 3, 3, 1] 8 := by
  exact certify 0 [true, false, false, false, false, false, true] [true, false, false, false, false, false, true] [6, 4, 4, 5, 2, 3, 3, 1] [6, 4, 4, 5, 2, 3, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_66 : valid 0 [true, false, false, false, false, true, false] [true, false, false, false, false, true, false] [4, 6, 4, 5, 2, 3, 1, 3] [4, 6, 4, 5, 2, 3, 1, 3] 7 := by
  exact certify 0 [true, false, false, false, false, true, false] [true, false, false, false, false, true, false] [4, 6, 4, 5, 2, 3, 1, 3] [4, 6, 4, 5, 2, 3, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_67 : valid 0 [true, false, false, false, false, true, true] [true, false, false, false, false, true, true] [5, 5, 3, 6, 1, 4, 2, 2] [5, 5, 3, 6, 1, 4, 2, 2] 5 := by
  exact certify 0 [true, false, false, false, false, true, true] [true, false, false, false, false, true, true] [5, 5, 3, 6, 1, 4, 2, 2] [5, 5, 3, 6, 1, 4, 2, 2] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_68 : valid 0 [true, false, false, false, true, false, false] [true, false, false, false, true, false, false] [4, 4, 6, 3, 4, 1, 3, 3] [4, 4, 6, 3, 4, 1, 3, 3] 6 := by
  exact certify 0 [true, false, false, false, true, false, false] [true, false, false, false, true, false, false] [4, 4, 6, 3, 4, 1, 3, 3] [4, 4, 6, 3, 4, 1, 3, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_69 : valid 0 [true, false, false, false, true, false, true] [true, false, false, false, true, false, true] [5, 3, 5, 4, 3, 2, 4, 2] [5, 3, 5, 4, 3, 2, 4, 2] 0 := by
  exact certify 0 [true, false, false, false, true, false, true] [true, false, false, false, true, false, true] [5, 3, 5, 4, 3, 2, 4, 2] [5, 3, 5, 4, 3, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_70 : valid 0 [true, false, false, false, true, true, false] [true, false, false, false, true, true, false] [3, 5, 5, 4, 3, 2, 2, 4] [3, 5, 5, 4, 3, 2, 2, 4] 0 := by
  exact certify 0 [true, false, false, false, true, true, false] [true, false, false, false, true, true, false] [3, 5, 5, 4, 3, 2, 2, 4] [3, 5, 5, 4, 3, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_71 : valid 0 [true, false, false, false, true, true, true] [true, false, false, false, true, true, true] [4, 4, 4, 5, 2, 3, 3, 3] [4, 4, 4, 5, 2, 3, 3, 3] 0 := by
  exact certify 0 [true, false, false, false, true, true, true] [true, false, false, false, true, true, true] [4, 4, 4, 5, 2, 3, 3, 3] [4, 4, 4, 5, 2, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_72 : valid 0 [true, false, false, true, false, false, false] [true, false, false, true, false, false, false] [4, 4, 6, 5, 2, 1, 3, 3] [4, 4, 6, 5, 2, 1, 3, 3] 6 := by
  exact certify 0 [true, false, false, true, false, false, false] [true, false, false, true, false, false, false] [4, 4, 6, 5, 2, 1, 3, 3] [4, 4, 6, 5, 2, 1, 3, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_73 : valid 0 [true, false, false, true, false, false, true] [true, false, false, true, false, false, true] [5, 3, 5, 6, 1, 2, 4, 2] [5, 3, 5, 6, 1, 2, 4, 2] 5 := by
  exact certify 0 [true, false, false, true, false, false, true] [true, false, false, true, false, false, true] [5, 3, 5, 6, 1, 2, 4, 2] [5, 3, 5, 6, 1, 2, 4, 2] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_74 : valid 0 [true, false, false, true, false, true, false] [true, false, false, true, false, true, false] [3, 5, 5, 6, 1, 2, 2, 4] [3, 5, 5, 6, 1, 2, 2, 4] 5 := by
  exact certify 0 [true, false, false, true, false, true, false] [true, false, false, true, false, true, false] [3, 5, 5, 6, 1, 2, 2, 4] [3, 5, 5, 6, 1, 2, 2, 4] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_75 : valid 0 [true, false, false, true, false, true, true] [true, false, false, true, false, true, true] [4, 4, 4, 7, 0, 3, 3, 3] [4, 4, 4, 7, 0, 3, 3, 3] 5 := by
  exact certify 0 [true, false, false, true, false, true, true] [true, false, false, true, false, true, true] [4, 4, 4, 7, 0, 3, 3, 3] [4, 4, 4, 7, 0, 3, 3, 3] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_76 : valid 0 [true, false, false, true, true, false, false] [true, false, false, true, true, false, false] [3, 3, 7, 4, 3, 0, 4, 4] [3, 3, 7, 4, 3, 0, 4, 4] 6 := by
  exact certify 0 [true, false, false, true, true, false, false] [true, false, false, true, true, false, false] [3, 3, 7, 4, 3, 0, 4, 4] [3, 3, 7, 4, 3, 0, 4, 4] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_77 : valid 0 [true, false, false, true, true, false, true] [true, false, false, true, true, false, true] [4, 2, 6, 5, 2, 1, 5, 3] [4, 2, 6, 5, 2, 1, 5, 3] 6 := by
  exact certify 0 [true, false, false, true, true, false, true] [true, false, false, true, true, false, true] [4, 2, 6, 5, 2, 1, 5, 3] [4, 2, 6, 5, 2, 1, 5, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_78 : valid 0 [true, false, false, true, true, true, false] [true, false, false, true, true, true, false] [2, 4, 6, 5, 2, 1, 3, 5] [2, 4, 6, 5, 2, 1, 3, 5] 6 := by
  exact certify 0 [true, false, false, true, true, true, false] [true, false, false, true, true, true, false] [2, 4, 6, 5, 2, 1, 3, 5] [2, 4, 6, 5, 2, 1, 3, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_79 : valid 0 [true, false, false, true, true, true, true] [true, false, false, true, true, true, true] [3, 3, 5, 6, 1, 2, 4, 4] [3, 3, 5, 6, 1, 2, 4, 4] 5 := by
  exact certify 0 [true, false, false, true, true, true, true] [true, false, false, true, true, true, true] [3, 3, 5, 6, 1, 2, 4, 4] [3, 3, 5, 6, 1, 2, 4, 4] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_80 : valid 0 [true, false, true, false, false, false, false] [true, false, true, false, false, false, false] [4, 6, 4, 3, 4, 3, 1, 3] [4, 6, 4, 3, 4, 3, 1, 3] 7 := by
  exact certify 0 [true, false, true, false, false, false, false] [true, false, true, false, false, false, false] [4, 6, 4, 3, 4, 3, 1, 3] [4, 6, 4, 3, 4, 3, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_81 : valid 0 [true, false, true, false, false, false, true] [true, false, true, false, false, false, true] [5, 5, 3, 4, 3, 4, 2, 2] [5, 5, 3, 4, 3, 4, 2, 2] 0 := by
  exact certify 0 [true, false, true, false, false, false, true] [true, false, true, false, false, false, true] [5, 5, 3, 4, 3, 4, 2, 2] [5, 5, 3, 4, 3, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_82 : valid 0 [true, false, true, false, false, true, false] [true, false, true, false, false, true, false] [3, 7, 3, 4, 3, 4, 0, 4] [3, 7, 3, 4, 3, 4, 0, 4] 7 := by
  exact certify 0 [true, false, true, false, false, true, false] [true, false, true, false, false, true, false] [3, 7, 3, 4, 3, 4, 0, 4] [3, 7, 3, 4, 3, 4, 0, 4] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_83 : valid 0 [true, false, true, false, false, true, true] [true, false, true, false, false, true, true] [4, 6, 2, 5, 2, 5, 1, 3] [4, 6, 2, 5, 2, 5, 1, 3] 7 := by
  exact certify 0 [true, false, true, false, false, true, true] [true, false, true, false, false, true, true] [4, 6, 2, 5, 2, 5, 1, 3] [4, 6, 2, 5, 2, 5, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_84 : valid 0 [true, false, true, false, true, false, false] [true, false, true, false, true, false, false] [3, 5, 5, 2, 5, 2, 2, 4] [3, 5, 5, 2, 5, 2, 2, 4] 0 := by
  exact certify 0 [true, false, true, false, true, false, false] [true, false, true, false, true, false, false] [3, 5, 5, 2, 5, 2, 2, 4] [3, 5, 5, 2, 5, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_85 : valid 0 [true, false, true, false, true, false, true] [true, false, true, false, true, false, true] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 3, 4, 3, 3, 3] 0 := by
  exact certify 0 [true, false, true, false, true, false, true] [true, false, true, false, true, false, true] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 3, 4, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_86 : valid 0 [true, false, true, false, true, true, false] [true, false, true, false, true, true, false] [2, 6, 4, 3, 4, 3, 1, 5] [2, 6, 4, 3, 4, 3, 1, 5] 7 := by
  exact certify 0 [true, false, true, false, true, true, false] [true, false, true, false, true, true, false] [2, 6, 4, 3, 4, 3, 1, 5] [2, 6, 4, 3, 4, 3, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_87 : valid 0 [true, false, true, false, true, true, true] [true, false, true, false, true, true, true] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 4, 3, 4, 2, 4] 0 := by
  exact certify 0 [true, false, true, false, true, true, true] [true, false, true, false, true, true, true] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 4, 3, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_88 : valid 0 [true, false, true, true, false, false, false] [true, false, true, true, false, false, false] [3, 5, 5, 4, 3, 2, 2, 4] [3, 5, 5, 4, 3, 2, 2, 4] 0 := by
  exact certify 0 [true, false, true, true, false, false, false] [true, false, true, true, false, false, false] [3, 5, 5, 4, 3, 2, 2, 4] [3, 5, 5, 4, 3, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_89 : valid 0 [true, false, true, true, false, false, true] [true, false, true, true, false, false, true] [4, 4, 4, 5, 2, 3, 3, 3] [4, 4, 4, 5, 2, 3, 3, 3] 0 := by
  exact certify 0 [true, false, true, true, false, false, true] [true, false, true, true, false, false, true] [4, 4, 4, 5, 2, 3, 3, 3] [4, 4, 4, 5, 2, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_90 : valid 0 [true, false, true, true, false, true, false] [true, false, true, true, false, true, false] [2, 6, 4, 5, 2, 3, 1, 5] [2, 6, 4, 5, 2, 3, 1, 5] 7 := by
  exact certify 0 [true, false, true, true, false, true, false] [true, false, true, true, false, true, false] [2, 6, 4, 5, 2, 3, 1, 5] [2, 6, 4, 5, 2, 3, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_91 : valid 0 [true, false, true, true, false, true, true] [true, false, true, true, false, true, true] [3, 5, 3, 6, 1, 4, 2, 4] [3, 5, 3, 6, 1, 4, 2, 4] 5 := by
  exact certify 0 [true, false, true, true, false, true, true] [true, false, true, true, false, true, true] [3, 5, 3, 6, 1, 4, 2, 4] [3, 5, 3, 6, 1, 4, 2, 4] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_92 : valid 0 [true, false, true, true, true, false, false] [true, false, true, true, true, false, false] [2, 4, 6, 3, 4, 1, 3, 5] [2, 4, 6, 3, 4, 1, 3, 5] 6 := by
  exact certify 0 [true, false, true, true, true, false, false] [true, false, true, true, true, false, false] [2, 4, 6, 3, 4, 1, 3, 5] [2, 4, 6, 3, 4, 1, 3, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_93 : valid 0 [true, false, true, true, true, false, true] [true, false, true, true, true, false, true] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 4, 3, 2, 4, 4] 0 := by
  exact certify 0 [true, false, true, true, true, false, true] [true, false, true, true, true, false, true] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 4, 3, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_94 : valid 0 [true, false, true, true, true, true, false] [true, false, true, true, true, true, false] [1, 5, 5, 4, 3, 2, 2, 6] [1, 5, 5, 4, 3, 2, 2, 6] 1 := by
  exact certify 0 [true, false, true, true, true, true, false] [true, false, true, true, true, true, false] [1, 5, 5, 4, 3, 2, 2, 6] [1, 5, 5, 4, 3, 2, 2, 6] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_95 : valid 0 [true, false, true, true, true, true, true] [true, false, true, true, true, true, true] [2, 4, 4, 5, 2, 3, 3, 5] [2, 4, 4, 5, 2, 3, 3, 5] 0 := by
  exact certify 0 [true, false, true, true, true, true, true] [true, false, true, true, true, true, true] [2, 4, 4, 5, 2, 3, 3, 5] [2, 4, 4, 5, 2, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_96 : valid 0 [true, true, false, false, false, false, false] [true, true, false, false, false, false, false] [6, 4, 4, 3, 4, 3, 3, 1] [6, 4, 4, 3, 4, 3, 3, 1] 8 := by
  exact certify 0 [true, true, false, false, false, false, false] [true, true, false, false, false, false, false] [6, 4, 4, 3, 4, 3, 3, 1] [6, 4, 4, 3, 4, 3, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_97 : valid 0 [true, true, false, false, false, false, true] [true, true, false, false, false, false, true] [7, 3, 3, 4, 3, 4, 4, 0] [7, 3, 3, 4, 3, 4, 4, 0] 8 := by
  exact certify 0 [true, true, false, false, false, false, true] [true, true, false, false, false, false, true] [7, 3, 3, 4, 3, 4, 4, 0] [7, 3, 3, 4, 3, 4, 4, 0] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_98 : valid 0 [true, true, false, false, false, true, false] [true, true, false, false, false, true, false] [5, 5, 3, 4, 3, 4, 2, 2] [5, 5, 3, 4, 3, 4, 2, 2] 0 := by
  exact certify 0 [true, true, false, false, false, true, false] [true, true, false, false, false, true, false] [5, 5, 3, 4, 3, 4, 2, 2] [5, 5, 3, 4, 3, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_99 : valid 0 [true, true, false, false, false, true, true] [true, true, false, false, false, true, true] [6, 4, 2, 5, 2, 5, 3, 1] [6, 4, 2, 5, 2, 5, 3, 1] 8 := by
  exact certify 0 [true, true, false, false, false, true, true] [true, true, false, false, false, true, true] [6, 4, 2, 5, 2, 5, 3, 1] [6, 4, 2, 5, 2, 5, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_100 : valid 0 [true, true, false, false, true, false, false] [true, true, false, false, true, false, false] [5, 3, 5, 2, 5, 2, 4, 2] [5, 3, 5, 2, 5, 2, 4, 2] 0 := by
  exact certify 0 [true, true, false, false, true, false, false] [true, true, false, false, true, false, false] [5, 3, 5, 2, 5, 2, 4, 2] [5, 3, 5, 2, 5, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_101 : valid 0 [true, true, false, false, true, false, true] [true, true, false, false, true, false, true] [6, 2, 4, 3, 4, 3, 5, 1] [6, 2, 4, 3, 4, 3, 5, 1] 8 := by
  exact certify 0 [true, true, false, false, true, false, true] [true, true, false, false, true, false, true] [6, 2, 4, 3, 4, 3, 5, 1] [6, 2, 4, 3, 4, 3, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_102 : valid 0 [true, true, false, false, true, true, false] [true, true, false, false, true, true, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 3, 4, 3, 3, 3] 0 := by
  exact certify 0 [true, true, false, false, true, true, false] [true, true, false, false, true, true, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 3, 4, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_103 : valid 0 [true, true, false, false, true, true, true] [true, true, false, false, true, true, true] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 4, 3, 4, 4, 2] 0 := by
  exact certify 0 [true, true, false, false, true, true, true] [true, true, false, false, true, true, true] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 4, 3, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_104 : valid 0 [true, true, false, true, false, false, false] [true, true, false, true, false, false, false] [5, 3, 5, 4, 3, 2, 4, 2] [5, 3, 5, 4, 3, 2, 4, 2] 0 := by
  exact certify 0 [true, true, false, true, false, false, false] [true, true, false, true, false, false, false] [5, 3, 5, 4, 3, 2, 4, 2] [5, 3, 5, 4, 3, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_105 : valid 0 [true, true, false, true, false, false, true] [true, true, false, true, false, false, true] [6, 2, 4, 5, 2, 3, 5, 1] [6, 2, 4, 5, 2, 3, 5, 1] 8 := by
  exact certify 0 [true, true, false, true, false, false, true] [true, true, false, true, false, false, true] [6, 2, 4, 5, 2, 3, 5, 1] [6, 2, 4, 5, 2, 3, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_106 : valid 0 [true, true, false, true, false, true, false] [true, true, false, true, false, true, false] [4, 4, 4, 5, 2, 3, 3, 3] [4, 4, 4, 5, 2, 3, 3, 3] 0 := by
  exact certify 0 [true, true, false, true, false, true, false] [true, true, false, true, false, true, false] [4, 4, 4, 5, 2, 3, 3, 3] [4, 4, 4, 5, 2, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_107 : valid 0 [true, true, false, true, false, true, true] [true, true, false, true, false, true, true] [5, 3, 3, 6, 1, 4, 4, 2] [5, 3, 3, 6, 1, 4, 4, 2] 5 := by
  exact certify 0 [true, true, false, true, false, true, true] [true, true, false, true, false, true, true] [5, 3, 3, 6, 1, 4, 4, 2] [5, 3, 3, 6, 1, 4, 4, 2] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_108 : valid 0 [true, true, false, true, true, false, false] [true, true, false, true, true, false, false] [4, 2, 6, 3, 4, 1, 5, 3] [4, 2, 6, 3, 4, 1, 5, 3] 6 := by
  exact certify 0 [true, true, false, true, true, false, false] [true, true, false, true, true, false, false] [4, 2, 6, 3, 4, 1, 5, 3] [4, 2, 6, 3, 4, 1, 5, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_109 : valid 0 [true, true, false, true, true, false, true] [true, true, false, true, true, false, true] [5, 1, 5, 4, 3, 2, 6, 2] [5, 1, 5, 4, 3, 2, 6, 2] 2 := by
  exact certify 0 [true, true, false, true, true, false, true] [true, true, false, true, true, false, true] [5, 1, 5, 4, 3, 2, 6, 2] [5, 1, 5, 4, 3, 2, 6, 2] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_110 : valid 0 [true, true, false, true, true, true, false] [true, true, false, true, true, true, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 4, 3, 2, 4, 4] 0 := by
  exact certify 0 [true, true, false, true, true, true, false] [true, true, false, true, true, true, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 4, 3, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_111 : valid 0 [true, true, false, true, true, true, true] [true, true, false, true, true, true, true] [4, 2, 4, 5, 2, 3, 5, 3] [4, 2, 4, 5, 2, 3, 5, 3] 0 := by
  exact certify 0 [true, true, false, true, true, true, true] [true, true, false, true, true, true, true] [4, 2, 4, 5, 2, 3, 5, 3] [4, 2, 4, 5, 2, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_112 : valid 0 [true, true, true, false, false, false, false] [true, true, true, false, false, false, false] [5, 5, 3, 2, 5, 4, 2, 2] [5, 5, 3, 2, 5, 4, 2, 2] 0 := by
  exact certify 0 [true, true, true, false, false, false, false] [true, true, true, false, false, false, false] [5, 5, 3, 2, 5, 4, 2, 2] [5, 5, 3, 2, 5, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_113 : valid 0 [true, true, true, false, false, false, true] [true, true, true, false, false, false, true] [6, 4, 2, 3, 4, 5, 3, 1] [6, 4, 2, 3, 4, 5, 3, 1] 8 := by
  exact certify 0 [true, true, true, false, false, false, true] [true, true, true, false, false, false, true] [6, 4, 2, 3, 4, 5, 3, 1] [6, 4, 2, 3, 4, 5, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_114 : valid 0 [true, true, true, false, false, true, false] [true, true, true, false, false, true, false] [4, 6, 2, 3, 4, 5, 1, 3] [4, 6, 2, 3, 4, 5, 1, 3] 7 := by
  exact certify 0 [true, true, true, false, false, true, false] [true, true, true, false, false, true, false] [4, 6, 2, 3, 4, 5, 1, 3] [4, 6, 2, 3, 4, 5, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_115 : valid 0 [true, true, true, false, false, true, true] [true, true, true, false, false, true, true] [5, 5, 1, 4, 3, 6, 2, 2] [5, 5, 1, 4, 3, 6, 2, 2] 3 := by
  exact certify 0 [true, true, true, false, false, true, true] [true, true, true, false, false, true, true] [5, 5, 1, 4, 3, 6, 2, 2] [5, 5, 1, 4, 3, 6, 2, 2] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_116 : valid 0 [true, true, true, false, true, false, false] [true, true, true, false, true, false, false] [4, 4, 4, 1, 6, 3, 3, 3] [4, 4, 4, 1, 6, 3, 3, 3] 4 := by
  exact certify 0 [true, true, true, false, true, false, false] [true, true, true, false, true, false, false] [4, 4, 4, 1, 6, 3, 3, 3] [4, 4, 4, 1, 6, 3, 3, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_117 : valid 0 [true, true, true, false, true, false, true] [true, true, true, false, true, false, true] [5, 3, 3, 2, 5, 4, 4, 2] [5, 3, 3, 2, 5, 4, 4, 2] 0 := by
  exact certify 0 [true, true, true, false, true, false, true] [true, true, true, false, true, false, true] [5, 3, 3, 2, 5, 4, 4, 2] [5, 3, 3, 2, 5, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_118 : valid 0 [true, true, true, false, true, true, false] [true, true, true, false, true, true, false] [3, 5, 3, 2, 5, 4, 2, 4] [3, 5, 3, 2, 5, 4, 2, 4] 0 := by
  exact certify 0 [true, true, true, false, true, true, false] [true, true, true, false, true, true, false] [3, 5, 3, 2, 5, 4, 2, 4] [3, 5, 3, 2, 5, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_119 : valid 0 [true, true, true, false, true, true, true] [true, true, true, false, true, true, true] [4, 4, 2, 3, 4, 5, 3, 3] [4, 4, 2, 3, 4, 5, 3, 3] 0 := by
  exact certify 0 [true, true, true, false, true, true, true] [true, true, true, false, true, true, true] [4, 4, 2, 3, 4, 5, 3, 3] [4, 4, 2, 3, 4, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_120 : valid 0 [true, true, true, true, false, false, false] [true, true, true, true, false, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 3, 4, 3, 3, 3] 0 := by
  exact certify 0 [true, true, true, true, false, false, false] [true, true, true, true, false, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 3, 4, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_121 : valid 0 [true, true, true, true, false, false, true] [true, true, true, true, false, false, true] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 4, 3, 4, 4, 2] 0 := by
  exact certify 0 [true, true, true, true, false, false, true] [true, true, true, true, false, false, true] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 4, 3, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_122 : valid 0 [true, true, true, true, false, true, false] [true, true, true, true, false, true, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 4, 3, 4, 2, 4] 0 := by
  exact certify 0 [true, true, true, true, false, true, false] [true, true, true, true, false, true, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 4, 3, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_123 : valid 0 [true, true, true, true, false, true, true] [true, true, true, true, false, true, true] [4, 4, 2, 5, 2, 5, 3, 3] [4, 4, 2, 5, 2, 5, 3, 3] 0 := by
  exact certify 0 [true, true, true, true, false, true, true] [true, true, true, true, false, true, true] [4, 4, 2, 5, 2, 5, 3, 3] [4, 4, 2, 5, 2, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_124 : valid 0 [true, true, true, true, true, false, false] [true, true, true, true, true, false, false] [3, 3, 5, 2, 5, 2, 4, 4] [3, 3, 5, 2, 5, 2, 4, 4] 0 := by
  exact certify 0 [true, true, true, true, true, false, false] [true, true, true, true, true, false, false] [3, 3, 5, 2, 5, 2, 4, 4] [3, 3, 5, 2, 5, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_125 : valid 0 [true, true, true, true, true, false, true] [true, true, true, true, true, false, true] [4, 2, 4, 3, 4, 3, 5, 3] [4, 2, 4, 3, 4, 3, 5, 3] 0 := by
  exact certify 0 [true, true, true, true, true, false, true] [true, true, true, true, true, false, true] [4, 2, 4, 3, 4, 3, 5, 3] [4, 2, 4, 3, 4, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_126 : valid 0 [true, true, true, true, true, true, false] [true, true, true, true, true, true, false] [2, 4, 4, 3, 4, 3, 3, 5] [2, 4, 4, 3, 4, 3, 3, 5] 0 := by
  exact certify 0 [true, true, true, true, true, true, false] [true, true, true, true, true, true, false] [2, 4, 4, 3, 4, 3, 3, 5] [2, 4, 4, 3, 4, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_127 : valid 0 [true, true, true, true, true, true, true] [true, true, true, true, true, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [3, 3, 3, 4, 3, 4, 4, 4] 0 := by
  exact certify 0 [true, true, true, true, true, true, true] [true, true, true, true, true, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [3, 3, 3, 4, 3, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_128 : valid 1 [false, false, false, false, false, false, false, false] [false, false, false, false, false, false, false, false] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 1 [false, false, false, false, false, false, false, false] [false, false, false, false, false, false, false, false] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_129 : valid 1 [false, false, false, false, false, false, false, true] [false, false, false, false, false, false, false, true] [5, 5, 5, 3, 5, 3, 3, 3] [5, 5, 5, 3, 5, 3, 3, 3] 0 := by
  exact certify 1 [false, false, false, false, false, false, false, true] [false, false, false, false, false, false, false, true] [5, 5, 5, 3, 5, 3, 3, 3] [5, 5, 5, 3, 5, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_130 : valid 1 [false, false, false, false, false, false, true, false] [false, false, false, false, false, false, true, false] [5, 3, 3, 5, 3, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 := by
  exact certify 1 [false, false, false, false, false, false, true, false] [false, false, false, false, false, false, true, false] [5, 3, 3, 5, 3, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_131 : valid 1 [false, false, false, false, false, false, true, true] [false, false, false, false, false, false, true, true] [6, 4, 4, 4, 4, 4, 4, 2] [6, 4, 4, 4, 4, 4, 4, 2] 0 := by
  exact certify 1 [false, false, false, false, false, false, true, true] [false, false, false, false, false, false, true, true] [6, 4, 4, 4, 4, 4, 4, 2] [6, 4, 4, 4, 4, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_132 : valid 1 [false, false, false, false, false, true, false, false] [false, false, false, false, false, true, false, false] [3, 5, 3, 5, 3, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 := by
  exact certify 1 [false, false, false, false, false, true, false, false] [false, false, false, false, false, true, false, false] [3, 5, 3, 5, 3, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_133 : valid 1 [false, false, false, false, false, true, false, true] [false, false, false, false, false, true, false, true] [4, 6, 4, 4, 4, 4, 2, 4] [4, 6, 4, 4, 4, 4, 2, 4] 0 := by
  exact certify 1 [false, false, false, false, false, true, false, true] [false, false, false, false, false, true, false, true] [4, 6, 4, 4, 4, 4, 2, 4] [4, 6, 4, 4, 4, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_134 : valid 1 [false, false, false, false, false, true, true, false] [false, false, false, false, false, true, true, false] [4, 4, 2, 6, 2, 6, 4, 4] [4, 4, 2, 6, 2, 6, 4, 4] 0 := by
  exact certify 1 [false, false, false, false, false, true, true, false] [false, false, false, false, false, true, true, false] [4, 4, 2, 6, 2, 6, 4, 4] [4, 4, 2, 6, 2, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_135 : valid 1 [false, false, false, false, false, true, true, true] [false, false, false, false, false, true, true, true] [5, 5, 3, 5, 3, 5, 3, 3] [5, 5, 3, 5, 3, 5, 3, 3] 0 := by
  exact certify 1 [false, false, false, false, false, true, true, true] [false, false, false, false, false, true, true, true] [5, 5, 3, 5, 3, 5, 3, 3] [5, 5, 3, 5, 3, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_136 : valid 1 [false, false, false, false, true, false, false, false] [false, false, false, false, true, false, false, false] [3, 3, 5, 3, 5, 3, 5, 5] [3, 3, 5, 3, 5, 3, 5, 5] 0 := by
  exact certify 1 [false, false, false, false, true, false, false, false] [false, false, false, false, true, false, false, false] [3, 3, 5, 3, 5, 3, 5, 5] [3, 3, 5, 3, 5, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_137 : valid 1 [false, false, false, false, true, false, false, true] [false, false, false, false, true, false, false, true] [4, 4, 6, 2, 6, 2, 4, 4] [4, 4, 6, 2, 6, 2, 4, 4] 0 := by
  exact certify 1 [false, false, false, false, true, false, false, true] [false, false, false, false, true, false, false, true] [4, 4, 6, 2, 6, 2, 4, 4] [4, 4, 6, 2, 6, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_138 : valid 1 [false, false, false, false, true, false, true, false] [false, false, false, false, true, false, true, false] [4, 2, 4, 4, 4, 4, 6, 4] [4, 2, 4, 4, 4, 4, 6, 4] 0 := by
  exact certify 1 [false, false, false, false, true, false, true, false] [false, false, false, false, true, false, true, false] [4, 2, 4, 4, 4, 4, 6, 4] [4, 2, 4, 4, 4, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_139 : valid 1 [false, false, false, false, true, false, true, true] [false, false, false, false, true, false, true, true] [5, 3, 5, 3, 5, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 := by
  exact certify 1 [false, false, false, false, true, false, true, true] [false, false, false, false, true, false, true, true] [5, 3, 5, 3, 5, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_140 : valid 1 [false, false, false, false, true, true, false, false] [false, false, false, false, true, true, false, false] [2, 4, 4, 4, 4, 4, 4, 6] [2, 4, 4, 4, 4, 4, 4, 6] 0 := by
  exact certify 1 [false, false, false, false, true, true, false, false] [false, false, false, false, true, true, false, false] [2, 4, 4, 4, 4, 4, 4, 6] [2, 4, 4, 4, 4, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_141 : valid 1 [false, false, false, false, true, true, false, true] [false, false, false, false, true, true, false, true] [3, 5, 5, 3, 5, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 := by
  exact certify 1 [false, false, false, false, true, true, false, true] [false, false, false, false, true, true, false, true] [3, 5, 5, 3, 5, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_142 : valid 1 [false, false, false, false, true, true, true, false] [false, false, false, false, true, true, true, false] [3, 3, 3, 5, 3, 5, 5, 5] [3, 3, 3, 5, 3, 5, 5, 5] 0 := by
  exact certify 1 [false, false, false, false, true, true, true, false] [false, false, false, false, true, true, true, false] [3, 3, 3, 5, 3, 5, 5, 5] [3, 3, 3, 5, 3, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_143 : valid 1 [false, false, false, false, true, true, true, true] [false, false, false, false, true, true, true, true] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 1 [false, false, false, false, true, true, true, true] [false, false, false, false, true, true, true, true] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_144 : valid 1 [false, false, false, true, false, false, false, false] [false, false, false, true, false, false, false, false] [3, 3, 5, 5, 3, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 := by
  exact certify 1 [false, false, false, true, false, false, false, false] [false, false, false, true, false, false, false, false] [3, 3, 5, 5, 3, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_145 : valid 1 [false, false, false, true, false, false, false, true] [false, false, false, true, false, false, false, true] [4, 4, 6, 4, 4, 2, 4, 4] [4, 4, 6, 4, 4, 2, 4, 4] 0 := by
  exact certify 1 [false, false, false, true, false, false, false, true] [false, false, false, true, false, false, false, true] [4, 4, 6, 4, 4, 2, 4, 4] [4, 4, 6, 4, 4, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_146 : valid 1 [false, false, false, true, false, false, true, false] [false, false, false, true, false, false, true, false] [4, 2, 4, 6, 2, 4, 6, 4] [4, 2, 4, 6, 2, 4, 6, 4] 0 := by
  exact certify 1 [false, false, false, true, false, false, true, false] [false, false, false, true, false, false, true, false] [4, 2, 4, 6, 2, 4, 6, 4] [4, 2, 4, 6, 2, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_147 : valid 1 [false, false, false, true, false, false, true, true] [false, false, false, true, false, false, true, true] [5, 3, 5, 5, 3, 3, 5, 3] [5, 3, 5, 5, 3, 3, 5, 3] 0 := by
  exact certify 1 [false, false, false, true, false, false, true, true] [false, false, false, true, false, false, true, true] [5, 3, 5, 5, 3, 3, 5, 3] [5, 3, 5, 5, 3, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_148 : valid 1 [false, false, false, true, false, true, false, false] [false, false, false, true, false, true, false, false] [2, 4, 4, 6, 2, 4, 4, 6] [2, 4, 4, 6, 2, 4, 4, 6] 0 := by
  exact certify 1 [false, false, false, true, false, true, false, false] [false, false, false, true, false, true, false, false] [2, 4, 4, 6, 2, 4, 4, 6] [2, 4, 4, 6, 2, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_149 : valid 1 [false, false, false, true, false, true, false, true] [false, false, false, true, false, true, false, true] [3, 5, 5, 5, 3, 3, 3, 5] [3, 5, 5, 5, 3, 3, 3, 5] 0 := by
  exact certify 1 [false, false, false, true, false, true, false, true] [false, false, false, true, false, true, false, true] [3, 5, 5, 5, 3, 3, 3, 5] [3, 5, 5, 5, 3, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_150 : valid 1 [false, false, false, true, false, true, true, false] [false, false, false, true, false, true, true, false] [3, 3, 3, 7, 1, 5, 5, 5] [3, 3, 3, 7, 1, 5, 5, 5] 5 := by
  exact certify 1 [false, false, false, true, false, true, true, false] [false, false, false, true, false, true, true, false] [3, 3, 3, 7, 1, 5, 5, 5] [3, 3, 3, 7, 1, 5, 5, 5] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_151 : valid 1 [false, false, false, true, false, true, true, true] [false, false, false, true, false, true, true, true] [4, 4, 4, 6, 2, 4, 4, 4] [4, 4, 4, 6, 2, 4, 4, 4] 0 := by
  exact certify 1 [false, false, false, true, false, true, true, true] [false, false, false, true, false, true, true, true] [4, 4, 4, 6, 2, 4, 4, 4] [4, 4, 4, 6, 2, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_152 : valid 1 [false, false, false, true, true, false, false, false] [false, false, false, true, true, false, false, false] [2, 2, 6, 4, 4, 2, 6, 6] [2, 2, 6, 4, 4, 2, 6, 6] 0 := by
  exact certify 1 [false, false, false, true, true, false, false, false] [false, false, false, true, true, false, false, false] [2, 2, 6, 4, 4, 2, 6, 6] [2, 2, 6, 4, 4, 2, 6, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_153 : valid 1 [false, false, false, true, true, false, false, true] [false, false, false, true, true, false, false, true] [3, 3, 7, 3, 5, 1, 5, 5] [3, 3, 7, 3, 5, 1, 5, 5] 6 := by
  exact certify 1 [false, false, false, true, true, false, false, true] [false, false, false, true, true, false, false, true] [3, 3, 7, 3, 5, 1, 5, 5] [3, 3, 7, 3, 5, 1, 5, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_154 : valid 1 [false, false, false, true, true, false, true, false] [false, false, false, true, true, false, true, false] [3, 1, 5, 5, 3, 3, 7, 5] [3, 1, 5, 5, 3, 3, 7, 5] 2 := by
  exact certify 1 [false, false, false, true, true, false, true, false] [false, false, false, true, true, false, true, false] [3, 1, 5, 5, 3, 3, 7, 5] [3, 1, 5, 5, 3, 3, 7, 5] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_155 : valid 1 [false, false, false, true, true, false, true, true] [false, false, false, true, true, false, true, true] [4, 2, 6, 4, 4, 2, 6, 4] [4, 2, 6, 4, 4, 2, 6, 4] 0 := by
  exact certify 1 [false, false, false, true, true, false, true, true] [false, false, false, true, true, false, true, true] [4, 2, 6, 4, 4, 2, 6, 4] [4, 2, 6, 4, 4, 2, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_156 : valid 1 [false, false, false, true, true, true, false, false] [false, false, false, true, true, true, false, false] [1, 3, 5, 5, 3, 3, 5, 7] [1, 3, 5, 5, 3, 3, 5, 7] 1 := by
  exact certify 1 [false, false, false, true, true, true, false, false] [false, false, false, true, true, true, false, false] [1, 3, 5, 5, 3, 3, 5, 7] [1, 3, 5, 5, 3, 3, 5, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_157 : valid 1 [false, false, false, true, true, true, false, true] [false, false, false, true, true, true, false, true] [2, 4, 6, 4, 4, 2, 4, 6] [2, 4, 6, 4, 4, 2, 4, 6] 0 := by
  exact certify 1 [false, false, false, true, true, true, false, true] [false, false, false, true, true, true, false, true] [2, 4, 6, 4, 4, 2, 4, 6] [2, 4, 6, 4, 4, 2, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_158 : valid 1 [false, false, false, true, true, true, true, false] [false, false, false, true, true, true, true, false] [2, 2, 4, 6, 2, 4, 6, 6] [2, 2, 4, 6, 2, 4, 6, 6] 0 := by
  exact certify 1 [false, false, false, true, true, true, true, false] [false, false, false, true, true, true, true, false] [2, 2, 4, 6, 2, 4, 6, 6] [2, 2, 4, 6, 2, 4, 6, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_159 : valid 1 [false, false, false, true, true, true, true, true] [false, false, false, true, true, true, true, true] [3, 3, 5, 5, 3, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 := by
  exact certify 1 [false, false, false, true, true, true, true, true] [false, false, false, true, true, true, true, true] [3, 3, 5, 5, 3, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_160 : valid 1 [false, false, true, false, false, false, false, false] [false, false, true, false, false, false, false, false] [3, 5, 3, 3, 5, 5, 3, 5] [3, 5, 3, 3, 5, 5, 3, 5] 0 := by
  exact certify 1 [false, false, true, false, false, false, false, false] [false, false, true, false, false, false, false, false] [3, 5, 3, 3, 5, 5, 3, 5] [3, 5, 3, 3, 5, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_161 : valid 1 [false, false, true, false, false, false, false, true] [false, false, true, false, false, false, false, true] [4, 6, 4, 2, 6, 4, 2, 4] [4, 6, 4, 2, 6, 4, 2, 4] 0 := by
  exact certify 1 [false, false, true, false, false, false, false, true] [false, false, true, false, false, false, false, true] [4, 6, 4, 2, 6, 4, 2, 4] [4, 6, 4, 2, 6, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_162 : valid 1 [false, false, true, false, false, false, true, false] [false, false, true, false, false, false, true, false] [4, 4, 2, 4, 4, 6, 4, 4] [4, 4, 2, 4, 4, 6, 4, 4] 0 := by
  exact certify 1 [false, false, true, false, false, false, true, false] [false, false, true, false, false, false, true, false] [4, 4, 2, 4, 4, 6, 4, 4] [4, 4, 2, 4, 4, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_163 : valid 1 [false, false, true, false, false, false, true, true] [false, false, true, false, false, false, true, true] [5, 5, 3, 3, 5, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 := by
  exact certify 1 [false, false, true, false, false, false, true, true] [false, false, true, false, false, false, true, true] [5, 5, 3, 3, 5, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_164 : valid 1 [false, false, true, false, false, true, false, false] [false, false, true, false, false, true, false, false] [2, 6, 2, 4, 4, 6, 2, 6] [2, 6, 2, 4, 4, 6, 2, 6] 0 := by
  exact certify 1 [false, false, true, false, false, true, false, false] [false, false, true, false, false, true, false, false] [2, 6, 2, 4, 4, 6, 2, 6] [2, 6, 2, 4, 4, 6, 2, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_165 : valid 1 [false, false, true, false, false, true, false, true] [false, false, true, false, false, true, false, true] [3, 7, 3, 3, 5, 5, 1, 5] [3, 7, 3, 3, 5, 5, 1, 5] 7 := by
  exact certify 1 [false, false, true, false, false, true, false, true] [false, false, true, false, false, true, false, true] [3, 7, 3, 3, 5, 5, 1, 5] [3, 7, 3, 3, 5, 5, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_166 : valid 1 [false, false, true, false, false, true, true, false] [false, false, true, false, false, true, true, false] [3, 5, 1, 5, 3, 7, 3, 5] [3, 5, 1, 5, 3, 7, 3, 5] 3 := by
  exact certify 1 [false, false, true, false, false, true, true, false] [false, false, true, false, false, true, true, false] [3, 5, 1, 5, 3, 7, 3, 5] [3, 5, 1, 5, 3, 7, 3, 5] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_167 : valid 1 [false, false, true, false, false, true, true, true] [false, false, true, false, false, true, true, true] [4, 6, 2, 4, 4, 6, 2, 4] [4, 6, 2, 4, 4, 6, 2, 4] 0 := by
  exact certify 1 [false, false, true, false, false, true, true, true] [false, false, true, false, false, true, true, true] [4, 6, 2, 4, 4, 6, 2, 4] [4, 6, 2, 4, 4, 6, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_168 : valid 1 [false, false, true, false, true, false, false, false] [false, false, true, false, true, false, false, false] [2, 4, 4, 2, 6, 4, 4, 6] [2, 4, 4, 2, 6, 4, 4, 6] 0 := by
  exact certify 1 [false, false, true, false, true, false, false, false] [false, false, true, false, true, false, false, false] [2, 4, 4, 2, 6, 4, 4, 6] [2, 4, 4, 2, 6, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_169 : valid 1 [false, false, true, false, true, false, false, true] [false, false, true, false, true, false, false, true] [3, 5, 5, 1, 7, 3, 3, 5] [3, 5, 5, 1, 7, 3, 3, 5] 4 := by
  exact certify 1 [false, false, true, false, true, false, false, true] [false, false, true, false, true, false, false, true] [3, 5, 5, 1, 7, 3, 3, 5] [3, 5, 5, 1, 7, 3, 3, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_170 : valid 1 [false, false, true, false, true, false, true, false] [false, false, true, false, true, false, true, false] [3, 3, 3, 3, 5, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 := by
  exact certify 1 [false, false, true, false, true, false, true, false] [false, false, true, false, true, false, true, false] [3, 3, 3, 3, 5, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_171 : valid 1 [false, false, true, false, true, false, true, true] [false, false, true, false, true, false, true, true] [4, 4, 4, 2, 6, 4, 4, 4] [4, 4, 4, 2, 6, 4, 4, 4] 0 := by
  exact certify 1 [false, false, true, false, true, false, true, true] [false, false, true, false, true, false, true, true] [4, 4, 4, 2, 6, 4, 4, 4] [4, 4, 4, 2, 6, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_172 : valid 1 [false, false, true, false, true, true, false, false] [false, false, true, false, true, true, false, false] [1, 5, 3, 3, 5, 5, 3, 7] [1, 5, 3, 3, 5, 5, 3, 7] 1 := by
  exact certify 1 [false, false, true, false, true, true, false, false] [false, false, true, false, true, true, false, false] [1, 5, 3, 3, 5, 5, 3, 7] [1, 5, 3, 3, 5, 5, 3, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_173 : valid 1 [false, false, true, false, true, true, false, true] [false, false, true, false, true, true, false, true] [2, 6, 4, 2, 6, 4, 2, 6] [2, 6, 4, 2, 6, 4, 2, 6] 0 := by
  exact certify 1 [false, false, true, false, true, true, false, true] [false, false, true, false, true, true, false, true] [2, 6, 4, 2, 6, 4, 2, 6] [2, 6, 4, 2, 6, 4, 2, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_174 : valid 1 [false, false, true, false, true, true, true, false] [false, false, true, false, true, true, true, false] [2, 4, 2, 4, 4, 6, 4, 6] [2, 4, 2, 4, 4, 6, 4, 6] 0 := by
  exact certify 1 [false, false, true, false, true, true, true, false] [false, false, true, false, true, true, true, false] [2, 4, 2, 4, 4, 6, 4, 6] [2, 4, 2, 4, 4, 6, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_175 : valid 1 [false, false, true, false, true, true, true, true] [false, false, true, false, true, true, true, true] [3, 5, 3, 3, 5, 5, 3, 5] [3, 5, 3, 3, 5, 5, 3, 5] 0 := by
  exact certify 1 [false, false, true, false, true, true, true, true] [false, false, true, false, true, true, true, true] [3, 5, 3, 3, 5, 5, 3, 5] [3, 5, 3, 3, 5, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_176 : valid 1 [false, false, true, true, false, false, false, false] [false, false, true, true, false, false, false, false] [2, 4, 4, 4, 4, 4, 4, 6] [2, 4, 4, 4, 4, 4, 4, 6] 0 := by
  exact certify 1 [false, false, true, true, false, false, false, false] [false, false, true, true, false, false, false, false] [2, 4, 4, 4, 4, 4, 4, 6] [2, 4, 4, 4, 4, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_177 : valid 1 [false, false, true, true, false, false, false, true] [false, false, true, true, false, false, false, true] [3, 5, 5, 3, 5, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 := by
  exact certify 1 [false, false, true, true, false, false, false, true] [false, false, true, true, false, false, false, true] [3, 5, 5, 3, 5, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_178 : valid 1 [false, false, true, true, false, false, true, false] [false, false, true, true, false, false, true, false] [3, 3, 3, 5, 3, 5, 5, 5] [3, 3, 3, 5, 3, 5, 5, 5] 0 := by
  exact certify 1 [false, false, true, true, false, false, true, false] [false, false, true, true, false, false, true, false] [3, 3, 3, 5, 3, 5, 5, 5] [3, 3, 3, 5, 3, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_179 : valid 1 [false, false, true, true, false, false, true, true] [false, false, true, true, false, false, true, true] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 1 [false, false, true, true, false, false, true, true] [false, false, true, true, false, false, true, true] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_180 : valid 1 [false, false, true, true, false, true, false, false] [false, false, true, true, false, true, false, false] [1, 5, 3, 5, 3, 5, 3, 7] [1, 5, 3, 5, 3, 5, 3, 7] 1 := by
  exact certify 1 [false, false, true, true, false, true, false, false] [false, false, true, true, false, true, false, false] [1, 5, 3, 5, 3, 5, 3, 7] [1, 5, 3, 5, 3, 5, 3, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_181 : valid 1 [false, false, true, true, false, true, false, true] [false, false, true, true, false, true, false, true] [2, 6, 4, 4, 4, 4, 2, 6] [2, 6, 4, 4, 4, 4, 2, 6] 0 := by
  exact certify 1 [false, false, true, true, false, true, false, true] [false, false, true, true, false, true, false, true] [2, 6, 4, 4, 4, 4, 2, 6] [2, 6, 4, 4, 4, 4, 2, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_182 : valid 1 [false, false, true, true, false, true, true, false] [false, false, true, true, false, true, true, false] [2, 4, 2, 6, 2, 6, 4, 6] [2, 4, 2, 6, 2, 6, 4, 6] 0 := by
  exact certify 1 [false, false, true, true, false, true, true, false] [false, false, true, true, false, true, true, false] [2, 4, 2, 6, 2, 6, 4, 6] [2, 4, 2, 6, 2, 6, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_183 : valid 1 [false, false, true, true, false, true, true, true] [false, false, true, true, false, true, true, true] [3, 5, 3, 5, 3, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 := by
  exact certify 1 [false, false, true, true, false, true, true, true] [false, false, true, true, false, true, true, true] [3, 5, 3, 5, 3, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_184 : valid 1 [false, false, true, true, true, false, false, false] [false, false, true, true, true, false, false, false] [1, 3, 5, 3, 5, 3, 5, 7] [1, 3, 5, 3, 5, 3, 5, 7] 1 := by
  exact certify 1 [false, false, true, true, true, false, false, false] [false, false, true, true, true, false, false, false] [1, 3, 5, 3, 5, 3, 5, 7] [1, 3, 5, 3, 5, 3, 5, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_185 : valid 1 [false, false, true, true, true, false, false, true] [false, false, true, true, true, false, false, true] [2, 4, 6, 2, 6, 2, 4, 6] [2, 4, 6, 2, 6, 2, 4, 6] 0 := by
  exact certify 1 [false, false, true, true, true, false, false, true] [false, false, true, true, true, false, false, true] [2, 4, 6, 2, 6, 2, 4, 6] [2, 4, 6, 2, 6, 2, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_186 : valid 1 [false, false, true, true, true, false, true, false] [false, false, true, true, true, false, true, false] [2, 2, 4, 4, 4, 4, 6, 6] [2, 2, 4, 4, 4, 4, 6, 6] 0 := by
  exact certify 1 [false, false, true, true, true, false, true, false] [false, false, true, true, true, false, true, false] [2, 2, 4, 4, 4, 4, 6, 6] [2, 2, 4, 4, 4, 4, 6, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_187 : valid 1 [false, false, true, true, true, false, true, true] [false, false, true, true, true, false, true, true] [3, 3, 5, 3, 5, 3, 5, 5] [3, 3, 5, 3, 5, 3, 5, 5] 0 := by
  exact certify 1 [false, false, true, true, true, false, true, true] [false, false, true, true, true, false, true, true] [3, 3, 5, 3, 5, 3, 5, 5] [3, 3, 5, 3, 5, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_188 : valid 1 [false, false, true, true, true, true, false, false] [false, false, true, true, true, true, false, false] [0, 4, 4, 4, 4, 4, 4, 8] [0, 4, 4, 4, 4, 4, 4, 8] 1 := by
  exact certify 1 [false, false, true, true, true, true, false, false] [false, false, true, true, true, true, false, false] [0, 4, 4, 4, 4, 4, 4, 8] [0, 4, 4, 4, 4, 4, 4, 8] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_189 : valid 1 [false, false, true, true, true, true, false, true] [false, false, true, true, true, true, false, true] [1, 5, 5, 3, 5, 3, 3, 7] [1, 5, 5, 3, 5, 3, 3, 7] 1 := by
  exact certify 1 [false, false, true, true, true, true, false, true] [false, false, true, true, true, true, false, true] [1, 5, 5, 3, 5, 3, 3, 7] [1, 5, 5, 3, 5, 3, 3, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_190 : valid 1 [false, false, true, true, true, true, true, false] [false, false, true, true, true, true, true, false] [1, 3, 3, 5, 3, 5, 5, 7] [1, 3, 3, 5, 3, 5, 5, 7] 1 := by
  exact certify 1 [false, false, true, true, true, true, true, false] [false, false, true, true, true, true, true, false] [1, 3, 3, 5, 3, 5, 5, 7] [1, 3, 3, 5, 3, 5, 5, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_191 : valid 1 [false, false, true, true, true, true, true, true] [false, false, true, true, true, true, true, true] [2, 4, 4, 4, 4, 4, 4, 6] [2, 4, 4, 4, 4, 4, 4, 6] 0 := by
  exact certify 1 [false, false, true, true, true, true, true, true] [false, false, true, true, true, true, true, true] [2, 4, 4, 4, 4, 4, 4, 6] [2, 4, 4, 4, 4, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_192 : valid 1 [false, true, false, false, false, false, false, false] [false, true, false, false, false, false, false, false] [5, 3, 3, 3, 5, 5, 5, 3] [5, 3, 3, 3, 5, 5, 5, 3] 0 := by
  exact certify 1 [false, true, false, false, false, false, false, false] [false, true, false, false, false, false, false, false] [5, 3, 3, 3, 5, 5, 5, 3] [5, 3, 3, 3, 5, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_193 : valid 1 [false, true, false, false, false, false, false, true] [false, true, false, false, false, false, false, true] [6, 4, 4, 2, 6, 4, 4, 2] [6, 4, 4, 2, 6, 4, 4, 2] 0 := by
  exact certify 1 [false, true, false, false, false, false, false, true] [false, true, false, false, false, false, false, true] [6, 4, 4, 2, 6, 4, 4, 2] [6, 4, 4, 2, 6, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_194 : valid 1 [false, true, false, false, false, false, true, false] [false, true, false, false, false, false, true, false] [6, 2, 2, 4, 4, 6, 6, 2] [6, 2, 2, 4, 4, 6, 6, 2] 0 := by
  exact certify 1 [false, true, false, false, false, false, true, false] [false, true, false, false, false, false, true, false] [6, 2, 2, 4, 4, 6, 6, 2] [6, 2, 2, 4, 4, 6, 6, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_195 : valid 1 [false, true, false, false, false, false, true, true] [false, true, false, false, false, false, true, true] [7, 3, 3, 3, 5, 5, 5, 1] [7, 3, 3, 3, 5, 5, 5, 1] 8 := by
  exact certify 1 [false, true, false, false, false, false, true, true] [false, true, false, false, false, false, true, true] [7, 3, 3, 3, 5, 5, 5, 1] [7, 3, 3, 3, 5, 5, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_196 : valid 1 [false, true, false, false, false, true, false, false] [false, true, false, false, false, true, false, false] [4, 4, 2, 4, 4, 6, 4, 4] [4, 4, 2, 4, 4, 6, 4, 4] 0 := by
  exact certify 1 [false, true, false, false, false, true, false, false] [false, true, false, false, false, true, false, false] [4, 4, 2, 4, 4, 6, 4, 4] [4, 4, 2, 4, 4, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_197 : valid 1 [false, true, false, false, false, true, false, true] [false, true, false, false, false, true, false, true] [5, 5, 3, 3, 5, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 := by
  exact certify 1 [false, true, false, false, false, true, false, true] [false, true, false, false, false, true, false, true] [5, 5, 3, 3, 5, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_198 : valid 1 [false, true, false, false, false, true, true, false] [false, true, false, false, false, true, true, false] [5, 3, 1, 5, 3, 7, 5, 3] [5, 3, 1, 5, 3, 7, 5, 3] 3 := by
  exact certify 1 [false, true, false, false, false, true, true, false] [false, true, false, false, false, true, true, false] [5, 3, 1, 5, 3, 7, 5, 3] [5, 3, 1, 5, 3, 7, 5, 3] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_199 : valid 1 [false, true, false, false, false, true, true, true] [false, true, false, false, false, true, true, true] [6, 4, 2, 4, 4, 6, 4, 2] [6, 4, 2, 4, 4, 6, 4, 2] 0 := by
  exact certify 1 [false, true, false, false, false, true, true, true] [false, true, false, false, false, true, true, true] [6, 4, 2, 4, 4, 6, 4, 2] [6, 4, 2, 4, 4, 6, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_200 : valid 1 [false, true, false, false, true, false, false, false] [false, true, false, false, true, false, false, false] [4, 2, 4, 2, 6, 4, 6, 4] [4, 2, 4, 2, 6, 4, 6, 4] 0 := by
  exact certify 1 [false, true, false, false, true, false, false, false] [false, true, false, false, true, false, false, false] [4, 2, 4, 2, 6, 4, 6, 4] [4, 2, 4, 2, 6, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_201 : valid 1 [false, true, false, false, true, false, false, true] [false, true, false, false, true, false, false, true] [5, 3, 5, 1, 7, 3, 5, 3] [5, 3, 5, 1, 7, 3, 5, 3] 4 := by
  exact certify 1 [false, true, false, false, true, false, false, true] [false, true, false, false, true, false, false, true] [5, 3, 5, 1, 7, 3, 5, 3] [5, 3, 5, 1, 7, 3, 5, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_202 : valid 1 [false, true, false, false, true, false, true, false] [false, true, false, false, true, false, true, false] [5, 1, 3, 3, 5, 5, 7, 3] [5, 1, 3, 3, 5, 5, 7, 3] 2 := by
  exact certify 1 [false, true, false, false, true, false, true, false] [false, true, false, false, true, false, true, false] [5, 1, 3, 3, 5, 5, 7, 3] [5, 1, 3, 3, 5, 5, 7, 3] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_203 : valid 1 [false, true, false, false, true, false, true, true] [false, true, false, false, true, false, true, true] [6, 2, 4, 2, 6, 4, 6, 2] [6, 2, 4, 2, 6, 4, 6, 2] 0 := by
  exact certify 1 [false, true, false, false, true, false, true, true] [false, true, false, false, true, false, true, true] [6, 2, 4, 2, 6, 4, 6, 2] [6, 2, 4, 2, 6, 4, 6, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_204 : valid 1 [false, true, false, false, true, true, false, false] [false, true, false, false, true, true, false, false] [3, 3, 3, 3, 5, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 := by
  exact certify 1 [false, true, false, false, true, true, false, false] [false, true, false, false, true, true, false, false] [3, 3, 3, 3, 5, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_205 : valid 1 [false, true, false, false, true, true, false, true] [false, true, false, false, true, true, false, true] [4, 4, 4, 2, 6, 4, 4, 4] [4, 4, 4, 2, 6, 4, 4, 4] 0 := by
  exact certify 1 [false, true, false, false, true, true, false, true] [false, true, false, false, true, true, false, true] [4, 4, 4, 2, 6, 4, 4, 4] [4, 4, 4, 2, 6, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_206 : valid 1 [false, true, false, false, true, true, true, false] [false, true, false, false, true, true, true, false] [4, 2, 2, 4, 4, 6, 6, 4] [4, 2, 2, 4, 4, 6, 6, 4] 0 := by
  exact certify 1 [false, true, false, false, true, true, true, false] [false, true, false, false, true, true, true, false] [4, 2, 2, 4, 4, 6, 6, 4] [4, 2, 2, 4, 4, 6, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_207 : valid 1 [false, true, false, false, true, true, true, true] [false, true, false, false, true, true, true, true] [5, 3, 3, 3, 5, 5, 5, 3] [5, 3, 3, 3, 5, 5, 5, 3] 0 := by
  exact certify 1 [false, true, false, false, true, true, true, true] [false, true, false, false, true, true, true, true] [5, 3, 3, 3, 5, 5, 5, 3] [5, 3, 3, 3, 5, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_208 : valid 1 [false, true, false, true, false, false, false, false] [false, true, false, true, false, false, false, false] [4, 2, 4, 4, 4, 4, 6, 4] [4, 2, 4, 4, 4, 4, 6, 4] 0 := by
  exact certify 1 [false, true, false, true, false, false, false, false] [false, true, false, true, false, false, false, false] [4, 2, 4, 4, 4, 4, 6, 4] [4, 2, 4, 4, 4, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_209 : valid 1 [false, true, false, true, false, false, false, true] [false, true, false, true, false, false, false, true] [5, 3, 5, 3, 5, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 := by
  exact certify 1 [false, true, false, true, false, false, false, true] [false, true, false, true, false, false, false, true] [5, 3, 5, 3, 5, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_210 : valid 1 [false, true, false, true, false, false, true, false] [false, true, false, true, false, false, true, false] [5, 1, 3, 5, 3, 5, 7, 3] [5, 1, 3, 5, 3, 5, 7, 3] 2 := by
  exact certify 1 [false, true, false, true, false, false, true, false] [false, true, false, true, false, false, true, false] [5, 1, 3, 5, 3, 5, 7, 3] [5, 1, 3, 5, 3, 5, 7, 3] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_211 : valid 1 [false, true, false, true, false, false, true, true] [false, true, false, true, false, false, true, true] [6, 2, 4, 4, 4, 4, 6, 2] [6, 2, 4, 4, 4, 4, 6, 2] 0 := by
  exact certify 1 [false, true, false, true, false, false, true, true] [false, true, false, true, false, false, true, true] [6, 2, 4, 4, 4, 4, 6, 2] [6, 2, 4, 4, 4, 4, 6, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_212 : valid 1 [false, true, false, true, false, true, false, false] [false, true, false, true, false, true, false, false] [3, 3, 3, 5, 3, 5, 5, 5] [3, 3, 3, 5, 3, 5, 5, 5] 0 := by
  exact certify 1 [false, true, false, true, false, true, false, false] [false, true, false, true, false, true, false, false] [3, 3, 3, 5, 3, 5, 5, 5] [3, 3, 3, 5, 3, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_213 : valid 1 [false, true, false, true, false, true, false, true] [false, true, false, true, false, true, false, true] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 1 [false, true, false, true, false, true, false, true] [false, true, false, true, false, true, false, true] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_214 : valid 1 [false, true, false, true, false, true, true, false] [false, true, false, true, false, true, true, false] [4, 2, 2, 6, 2, 6, 6, 4] [4, 2, 2, 6, 2, 6, 6, 4] 0 := by
  exact certify 1 [false, true, false, true, false, true, true, false] [false, true, false, true, false, true, true, false] [4, 2, 2, 6, 2, 6, 6, 4] [4, 2, 2, 6, 2, 6, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_215 : valid 1 [false, true, false, true, false, true, true, true] [false, true, false, true, false, true, true, true] [5, 3, 3, 5, 3, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 := by
  exact certify 1 [false, true, false, true, false, true, true, true] [false, true, false, true, false, true, true, true] [5, 3, 3, 5, 3, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_216 : valid 1 [false, true, false, true, true, false, false, false] [false, true, false, true, true, false, false, false] [3, 1, 5, 3, 5, 3, 7, 5] [3, 1, 5, 3, 5, 3, 7, 5] 2 := by
  exact certify 1 [false, true, false, true, true, false, false, false] [false, true, false, true, true, false, false, false] [3, 1, 5, 3, 5, 3, 7, 5] [3, 1, 5, 3, 5, 3, 7, 5] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_217 : valid 1 [false, true, false, true, true, false, false, true] [false, true, false, true, true, false, false, true] [4, 2, 6, 2, 6, 2, 6, 4] [4, 2, 6, 2, 6, 2, 6, 4] 0 := by
  exact certify 1 [false, true, false, true, true, false, false, true] [false, true, false, true, true, false, false, true] [4, 2, 6, 2, 6, 2, 6, 4] [4, 2, 6, 2, 6, 2, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_218 : valid 1 [false, true, false, true, true, false, true, false] [false, true, false, true, true, false, true, false] [4, 0, 4, 4, 4, 4, 8, 4] [4, 0, 4, 4, 4, 4, 8, 4] 2 := by
  exact certify 1 [false, true, false, true, true, false, true, false] [false, true, false, true, true, false, true, false] [4, 0, 4, 4, 4, 4, 8, 4] [4, 0, 4, 4, 4, 4, 8, 4] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_219 : valid 1 [false, true, false, true, true, false, true, true] [false, true, false, true, true, false, true, true] [5, 1, 5, 3, 5, 3, 7, 3] [5, 1, 5, 3, 5, 3, 7, 3] 2 := by
  exact certify 1 [false, true, false, true, true, false, true, true] [false, true, false, true, true, false, true, true] [5, 1, 5, 3, 5, 3, 7, 3] [5, 1, 5, 3, 5, 3, 7, 3] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_220 : valid 1 [false, true, false, true, true, true, false, false] [false, true, false, true, true, true, false, false] [2, 2, 4, 4, 4, 4, 6, 6] [2, 2, 4, 4, 4, 4, 6, 6] 0 := by
  exact certify 1 [false, true, false, true, true, true, false, false] [false, true, false, true, true, true, false, false] [2, 2, 4, 4, 4, 4, 6, 6] [2, 2, 4, 4, 4, 4, 6, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_221 : valid 1 [false, true, false, true, true, true, false, true] [false, true, false, true, true, true, false, true] [3, 3, 5, 3, 5, 3, 5, 5] [3, 3, 5, 3, 5, 3, 5, 5] 0 := by
  exact certify 1 [false, true, false, true, true, true, false, true] [false, true, false, true, true, true, false, true] [3, 3, 5, 3, 5, 3, 5, 5] [3, 3, 5, 3, 5, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_222 : valid 1 [false, true, false, true, true, true, true, false] [false, true, false, true, true, true, true, false] [3, 1, 3, 5, 3, 5, 7, 5] [3, 1, 3, 5, 3, 5, 7, 5] 2 := by
  exact certify 1 [false, true, false, true, true, true, true, false] [false, true, false, true, true, true, true, false] [3, 1, 3, 5, 3, 5, 7, 5] [3, 1, 3, 5, 3, 5, 7, 5] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_223 : valid 1 [false, true, false, true, true, true, true, true] [false, true, false, true, true, true, true, true] [4, 2, 4, 4, 4, 4, 6, 4] [4, 2, 4, 4, 4, 4, 6, 4] 0 := by
  exact certify 1 [false, true, false, true, true, true, true, true] [false, true, false, true, true, true, true, true] [4, 2, 4, 4, 4, 4, 6, 4] [4, 2, 4, 4, 4, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_224 : valid 1 [false, true, true, false, false, false, false, false] [false, true, true, false, false, false, false, false] [4, 4, 2, 2, 6, 6, 4, 4] [4, 4, 2, 2, 6, 6, 4, 4] 0 := by
  exact certify 1 [false, true, true, false, false, false, false, false] [false, true, true, false, false, false, false, false] [4, 4, 2, 2, 6, 6, 4, 4] [4, 4, 2, 2, 6, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_225 : valid 1 [false, true, true, false, false, false, false, true] [false, true, true, false, false, false, false, true] [5, 5, 3, 1, 7, 5, 3, 3] [5, 5, 3, 1, 7, 5, 3, 3] 4 := by
  exact certify 1 [false, true, true, false, false, false, false, true] [false, true, true, false, false, false, false, true] [5, 5, 3, 1, 7, 5, 3, 3] [5, 5, 3, 1, 7, 5, 3, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_226 : valid 1 [false, true, true, false, false, false, true, false] [false, true, true, false, false, false, true, false] [5, 3, 1, 3, 5, 7, 5, 3] [5, 3, 1, 3, 5, 7, 5, 3] 3 := by
  exact certify 1 [false, true, true, false, false, false, true, false] [false, true, true, false, false, false, true, false] [5, 3, 1, 3, 5, 7, 5, 3] [5, 3, 1, 3, 5, 7, 5, 3] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_227 : valid 1 [false, true, true, false, false, false, true, true] [false, true, true, false, false, false, true, true] [6, 4, 2, 2, 6, 6, 4, 2] [6, 4, 2, 2, 6, 6, 4, 2] 0 := by
  exact certify 1 [false, true, true, false, false, false, true, true] [false, true, true, false, false, false, true, true] [6, 4, 2, 2, 6, 6, 4, 2] [6, 4, 2, 2, 6, 6, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_228 : valid 1 [false, true, true, false, false, true, false, false] [false, true, true, false, false, true, false, false] [3, 5, 1, 3, 5, 7, 3, 5] [3, 5, 1, 3, 5, 7, 3, 5] 3 := by
  exact certify 1 [false, true, true, false, false, true, false, false] [false, true, true, false, false, true, false, false] [3, 5, 1, 3, 5, 7, 3, 5] [3, 5, 1, 3, 5, 7, 3, 5] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_229 : valid 1 [false, true, true, false, false, true, false, true] [false, true, true, false, false, true, false, true] [4, 6, 2, 2, 6, 6, 2, 4] [4, 6, 2, 2, 6, 6, 2, 4] 0 := by
  exact certify 1 [false, true, true, false, false, true, false, true] [false, true, true, false, false, true, false, true] [4, 6, 2, 2, 6, 6, 2, 4] [4, 6, 2, 2, 6, 6, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_230 : valid 1 [false, true, true, false, false, true, true, false] [false, true, true, false, false, true, true, false] [4, 4, 0, 4, 4, 8, 4, 4] [4, 4, 0, 4, 4, 8, 4, 4] 3 := by
  exact certify 1 [false, true, true, false, false, true, true, false] [false, true, true, false, false, true, true, false] [4, 4, 0, 4, 4, 8, 4, 4] [4, 4, 0, 4, 4, 8, 4, 4] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_231 : valid 1 [false, true, true, false, false, true, true, true] [false, true, true, false, false, true, true, true] [5, 5, 1, 3, 5, 7, 3, 3] [5, 5, 1, 3, 5, 7, 3, 3] 3 := by
  exact certify 1 [false, true, true, false, false, true, true, true] [false, true, true, false, false, true, true, true] [5, 5, 1, 3, 5, 7, 3, 3] [5, 5, 1, 3, 5, 7, 3, 3] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_232 : valid 1 [false, true, true, false, true, false, false, false] [false, true, true, false, true, false, false, false] [3, 3, 3, 1, 7, 5, 5, 5] [3, 3, 3, 1, 7, 5, 5, 5] 4 := by
  exact certify 1 [false, true, true, false, true, false, false, false] [false, true, true, false, true, false, false, false] [3, 3, 3, 1, 7, 5, 5, 5] [3, 3, 3, 1, 7, 5, 5, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_233 : valid 1 [false, true, true, false, true, false, false, true] [false, true, true, false, true, false, false, true] [4, 4, 4, 0, 8, 4, 4, 4] [4, 4, 4, 0, 8, 4, 4, 4] 4 := by
  exact certify 1 [false, true, true, false, true, false, false, true] [false, true, true, false, true, false, false, true] [4, 4, 4, 0, 8, 4, 4, 4] [4, 4, 4, 0, 8, 4, 4, 4] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_234 : valid 1 [false, true, true, false, true, false, true, false] [false, true, true, false, true, false, true, false] [4, 2, 2, 2, 6, 6, 6, 4] [4, 2, 2, 2, 6, 6, 6, 4] 0 := by
  exact certify 1 [false, true, true, false, true, false, true, false] [false, true, true, false, true, false, true, false] [4, 2, 2, 2, 6, 6, 6, 4] [4, 2, 2, 2, 6, 6, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_235 : valid 1 [false, true, true, false, true, false, true, true] [false, true, true, false, true, false, true, true] [5, 3, 3, 1, 7, 5, 5, 3] [5, 3, 3, 1, 7, 5, 5, 3] 4 := by
  exact certify 1 [false, true, true, false, true, false, true, true] [false, true, true, false, true, false, true, true] [5, 3, 3, 1, 7, 5, 5, 3] [5, 3, 3, 1, 7, 5, 5, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_236 : valid 1 [false, true, true, false, true, true, false, false] [false, true, true, false, true, true, false, false] [2, 4, 2, 2, 6, 6, 4, 6] [2, 4, 2, 2, 6, 6, 4, 6] 0 := by
  exact certify 1 [false, true, true, false, true, true, false, false] [false, true, true, false, true, true, false, false] [2, 4, 2, 2, 6, 6, 4, 6] [2, 4, 2, 2, 6, 6, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_237 : valid 1 [false, true, true, false, true, true, false, true] [false, true, true, false, true, true, false, true] [3, 5, 3, 1, 7, 5, 3, 5] [3, 5, 3, 1, 7, 5, 3, 5] 4 := by
  exact certify 1 [false, true, true, false, true, true, false, true] [false, true, true, false, true, true, false, true] [3, 5, 3, 1, 7, 5, 3, 5] [3, 5, 3, 1, 7, 5, 3, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_238 : valid 1 [false, true, true, false, true, true, true, false] [false, true, true, false, true, true, true, false] [3, 3, 1, 3, 5, 7, 5, 5] [3, 3, 1, 3, 5, 7, 5, 5] 3 := by
  exact certify 1 [false, true, true, false, true, true, true, false] [false, true, true, false, true, true, true, false] [3, 3, 1, 3, 5, 7, 5, 5] [3, 3, 1, 3, 5, 7, 5, 5] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_239 : valid 1 [false, true, true, false, true, true, true, true] [false, true, true, false, true, true, true, true] [4, 4, 2, 2, 6, 6, 4, 4] [4, 4, 2, 2, 6, 6, 4, 4] 0 := by
  exact certify 1 [false, true, true, false, true, true, true, true] [false, true, true, false, true, true, true, true] [4, 4, 2, 2, 6, 6, 4, 4] [4, 4, 2, 2, 6, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_240 : valid 1 [false, true, true, true, false, false, false, false] [false, true, true, true, false, false, false, false] [3, 3, 3, 3, 5, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 := by
  exact certify 1 [false, true, true, true, false, false, false, false] [false, true, true, true, false, false, false, false] [3, 3, 3, 3, 5, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_241 : valid 1 [false, true, true, true, false, false, false, true] [false, true, true, true, false, false, false, true] [4, 4, 4, 2, 6, 4, 4, 4] [4, 4, 4, 2, 6, 4, 4, 4] 0 := by
  exact certify 1 [false, true, true, true, false, false, false, true] [false, true, true, true, false, false, false, true] [4, 4, 4, 2, 6, 4, 4, 4] [4, 4, 4, 2, 6, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_242 : valid 1 [false, true, true, true, false, false, true, false] [false, true, true, true, false, false, true, false] [4, 2, 2, 4, 4, 6, 6, 4] [4, 2, 2, 4, 4, 6, 6, 4] 0 := by
  exact certify 1 [false, true, true, true, false, false, true, false] [false, true, true, true, false, false, true, false] [4, 2, 2, 4, 4, 6, 6, 4] [4, 2, 2, 4, 4, 6, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_243 : valid 1 [false, true, true, true, false, false, true, true] [false, true, true, true, false, false, true, true] [5, 3, 3, 3, 5, 5, 5, 3] [5, 3, 3, 3, 5, 5, 5, 3] 0 := by
  exact certify 1 [false, true, true, true, false, false, true, true] [false, true, true, true, false, false, true, true] [5, 3, 3, 3, 5, 5, 5, 3] [5, 3, 3, 3, 5, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_244 : valid 1 [false, true, true, true, false, true, false, false] [false, true, true, true, false, true, false, false] [2, 4, 2, 4, 4, 6, 4, 6] [2, 4, 2, 4, 4, 6, 4, 6] 0 := by
  exact certify 1 [false, true, true, true, false, true, false, false] [false, true, true, true, false, true, false, false] [2, 4, 2, 4, 4, 6, 4, 6] [2, 4, 2, 4, 4, 6, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_245 : valid 1 [false, true, true, true, false, true, false, true] [false, true, true, true, false, true, false, true] [3, 5, 3, 3, 5, 5, 3, 5] [3, 5, 3, 3, 5, 5, 3, 5] 0 := by
  exact certify 1 [false, true, true, true, false, true, false, true] [false, true, true, true, false, true, false, true] [3, 5, 3, 3, 5, 5, 3, 5] [3, 5, 3, 3, 5, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_246 : valid 1 [false, true, true, true, false, true, true, false] [false, true, true, true, false, true, true, false] [3, 3, 1, 5, 3, 7, 5, 5] [3, 3, 1, 5, 3, 7, 5, 5] 3 := by
  exact certify 1 [false, true, true, true, false, true, true, false] [false, true, true, true, false, true, true, false] [3, 3, 1, 5, 3, 7, 5, 5] [3, 3, 1, 5, 3, 7, 5, 5] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_247 : valid 1 [false, true, true, true, false, true, true, true] [false, true, true, true, false, true, true, true] [4, 4, 2, 4, 4, 6, 4, 4] [4, 4, 2, 4, 4, 6, 4, 4] 0 := by
  exact certify 1 [false, true, true, true, false, true, true, true] [false, true, true, true, false, true, true, true] [4, 4, 2, 4, 4, 6, 4, 4] [4, 4, 2, 4, 4, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_248 : valid 1 [false, true, true, true, true, false, false, false] [false, true, true, true, true, false, false, false] [2, 2, 4, 2, 6, 4, 6, 6] [2, 2, 4, 2, 6, 4, 6, 6] 0 := by
  exact certify 1 [false, true, true, true, true, false, false, false] [false, true, true, true, true, false, false, false] [2, 2, 4, 2, 6, 4, 6, 6] [2, 2, 4, 2, 6, 4, 6, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_249 : valid 1 [false, true, true, true, true, false, false, true] [false, true, true, true, true, false, false, true] [3, 3, 5, 1, 7, 3, 5, 5] [3, 3, 5, 1, 7, 3, 5, 5] 4 := by
  exact certify 1 [false, true, true, true, true, false, false, true] [false, true, true, true, true, false, false, true] [3, 3, 5, 1, 7, 3, 5, 5] [3, 3, 5, 1, 7, 3, 5, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_250 : valid 1 [false, true, true, true, true, false, true, false] [false, true, true, true, true, false, true, false] [3, 1, 3, 3, 5, 5, 7, 5] [3, 1, 3, 3, 5, 5, 7, 5] 2 := by
  exact certify 1 [false, true, true, true, true, false, true, false] [false, true, true, true, true, false, true, false] [3, 1, 3, 3, 5, 5, 7, 5] [3, 1, 3, 3, 5, 5, 7, 5] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_251 : valid 1 [false, true, true, true, true, false, true, true] [false, true, true, true, true, false, true, true] [4, 2, 4, 2, 6, 4, 6, 4] [4, 2, 4, 2, 6, 4, 6, 4] 0 := by
  exact certify 1 [false, true, true, true, true, false, true, true] [false, true, true, true, true, false, true, true] [4, 2, 4, 2, 6, 4, 6, 4] [4, 2, 4, 2, 6, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_252 : valid 1 [false, true, true, true, true, true, false, false] [false, true, true, true, true, true, false, false] [1, 3, 3, 3, 5, 5, 5, 7] [1, 3, 3, 3, 5, 5, 5, 7] 1 := by
  exact certify 1 [false, true, true, true, true, true, false, false] [false, true, true, true, true, true, false, false] [1, 3, 3, 3, 5, 5, 5, 7] [1, 3, 3, 3, 5, 5, 5, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_253 : valid 1 [false, true, true, true, true, true, false, true] [false, true, true, true, true, true, false, true] [2, 4, 4, 2, 6, 4, 4, 6] [2, 4, 4, 2, 6, 4, 4, 6] 0 := by
  exact certify 1 [false, true, true, true, true, true, false, true] [false, true, true, true, true, true, false, true] [2, 4, 4, 2, 6, 4, 4, 6] [2, 4, 4, 2, 6, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_254 : valid 1 [false, true, true, true, true, true, true, false] [false, true, true, true, true, true, true, false] [2, 2, 2, 4, 4, 6, 6, 6] [2, 2, 2, 4, 4, 6, 6, 6] 0 := by
  exact certify 1 [false, true, true, true, true, true, true, false] [false, true, true, true, true, true, true, false] [2, 2, 2, 4, 4, 6, 6, 6] [2, 2, 2, 4, 4, 6, 6, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_255 : valid 1 [false, true, true, true, true, true, true, true] [false, true, true, true, true, true, true, true] [3, 3, 3, 3, 5, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 := by
  exact certify 1 [false, true, true, true, true, true, true, true] [false, true, true, true, true, true, true, true] [3, 3, 3, 3, 5, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_256 : valid 1 [true, false, false, false, false, false, false, false] [true, false, false, false, false, false, false, false] [5, 5, 5, 5, 3, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 := by
  exact certify 1 [true, false, false, false, false, false, false, false] [true, false, false, false, false, false, false, false] [5, 5, 5, 5, 3, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_257 : valid 1 [true, false, false, false, false, false, false, true] [true, false, false, false, false, false, false, true] [6, 6, 6, 4, 4, 2, 2, 2] [6, 6, 6, 4, 4, 2, 2, 2] 0 := by
  exact certify 1 [true, false, false, false, false, false, false, true] [true, false, false, false, false, false, false, true] [6, 6, 6, 4, 4, 2, 2, 2] [6, 6, 6, 4, 4, 2, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_258 : valid 1 [true, false, false, false, false, false, true, false] [true, false, false, false, false, false, true, false] [6, 4, 4, 6, 2, 4, 4, 2] [6, 4, 4, 6, 2, 4, 4, 2] 0 := by
  exact certify 1 [true, false, false, false, false, false, true, false] [true, false, false, false, false, false, true, false] [6, 4, 4, 6, 2, 4, 4, 2] [6, 4, 4, 6, 2, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_259 : valid 1 [true, false, false, false, false, false, true, true] [true, false, false, false, false, false, true, true] [7, 5, 5, 5, 3, 3, 3, 1] [7, 5, 5, 5, 3, 3, 3, 1] 8 := by
  exact certify 1 [true, false, false, false, false, false, true, true] [true, false, false, false, false, false, true, true] [7, 5, 5, 5, 3, 3, 3, 1] [7, 5, 5, 5, 3, 3, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_260 : valid 1 [true, false, false, false, false, true, false, false] [true, false, false, false, false, true, false, false] [4, 6, 4, 6, 2, 4, 2, 4] [4, 6, 4, 6, 2, 4, 2, 4] 0 := by
  exact certify 1 [true, false, false, false, false, true, false, false] [true, false, false, false, false, true, false, false] [4, 6, 4, 6, 2, 4, 2, 4] [4, 6, 4, 6, 2, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_261 : valid 1 [true, false, false, false, false, true, false, true] [true, false, false, false, false, true, false, true] [5, 7, 5, 5, 3, 3, 1, 3] [5, 7, 5, 5, 3, 3, 1, 3] 7 := by
  exact certify 1 [true, false, false, false, false, true, false, true] [true, false, false, false, false, true, false, true] [5, 7, 5, 5, 3, 3, 1, 3] [5, 7, 5, 5, 3, 3, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_262 : valid 1 [true, false, false, false, false, true, true, false] [true, false, false, false, false, true, true, false] [5, 5, 3, 7, 1, 5, 3, 3] [5, 5, 3, 7, 1, 5, 3, 3] 5 := by
  exact certify 1 [true, false, false, false, false, true, true, false] [true, false, false, false, false, true, true, false] [5, 5, 3, 7, 1, 5, 3, 3] [5, 5, 3, 7, 1, 5, 3, 3] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_263 : valid 1 [true, false, false, false, false, true, true, true] [true, false, false, false, false, true, true, true] [6, 6, 4, 6, 2, 4, 2, 2] [6, 6, 4, 6, 2, 4, 2, 2] 0 := by
  exact certify 1 [true, false, false, false, false, true, true, true] [true, false, false, false, false, true, true, true] [6, 6, 4, 6, 2, 4, 2, 2] [6, 6, 4, 6, 2, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_264 : valid 1 [true, false, false, false, true, false, false, false] [true, false, false, false, true, false, false, false] [4, 4, 6, 4, 4, 2, 4, 4] [4, 4, 6, 4, 4, 2, 4, 4] 0 := by
  exact certify 1 [true, false, false, false, true, false, false, false] [true, false, false, false, true, false, false, false] [4, 4, 6, 4, 4, 2, 4, 4] [4, 4, 6, 4, 4, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_265 : valid 1 [true, false, false, false, true, false, false, true] [true, false, false, false, true, false, false, true] [5, 5, 7, 3, 5, 1, 3, 3] [5, 5, 7, 3, 5, 1, 3, 3] 6 := by
  exact certify 1 [true, false, false, false, true, false, false, true] [true, false, false, false, true, false, false, true] [5, 5, 7, 3, 5, 1, 3, 3] [5, 5, 7, 3, 5, 1, 3, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_266 : valid 1 [true, false, false, false, true, false, true, false] [true, false, false, false, true, false, true, false] [5, 3, 5, 5, 3, 3, 5, 3] [5, 3, 5, 5, 3, 3, 5, 3] 0 := by
  exact certify 1 [true, false, false, false, true, false, true, false] [true, false, false, false, true, false, true, false] [5, 3, 5, 5, 3, 3, 5, 3] [5, 3, 5, 5, 3, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_267 : valid 1 [true, false, false, false, true, false, true, true] [true, false, false, false, true, false, true, true] [6, 4, 6, 4, 4, 2, 4, 2] [6, 4, 6, 4, 4, 2, 4, 2] 0 := by
  exact certify 1 [true, false, false, false, true, false, true, true] [true, false, false, false, true, false, true, true] [6, 4, 6, 4, 4, 2, 4, 2] [6, 4, 6, 4, 4, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_268 : valid 1 [true, false, false, false, true, true, false, false] [true, false, false, false, true, true, false, false] [3, 5, 5, 5, 3, 3, 3, 5] [3, 5, 5, 5, 3, 3, 3, 5] 0 := by
  exact certify 1 [true, false, false, false, true, true, false, false] [true, false, false, false, true, true, false, false] [3, 5, 5, 5, 3, 3, 3, 5] [3, 5, 5, 5, 3, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_269 : valid 1 [true, false, false, false, true, true, false, true] [true, false, false, false, true, true, false, true] [4, 6, 6, 4, 4, 2, 2, 4] [4, 6, 6, 4, 4, 2, 2, 4] 0 := by
  exact certify 1 [true, false, false, false, true, true, false, true] [true, false, false, false, true, true, false, true] [4, 6, 6, 4, 4, 2, 2, 4] [4, 6, 6, 4, 4, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_270 : valid 1 [true, false, false, false, true, true, true, false] [true, false, false, false, true, true, true, false] [4, 4, 4, 6, 2, 4, 4, 4] [4, 4, 4, 6, 2, 4, 4, 4] 0 := by
  exact certify 1 [true, false, false, false, true, true, true, false] [true, false, false, false, true, true, true, false] [4, 4, 4, 6, 2, 4, 4, 4] [4, 4, 4, 6, 2, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_271 : valid 1 [true, false, false, false, true, true, true, true] [true, false, false, false, true, true, true, true] [5, 5, 5, 5, 3, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 := by
  exact certify 1 [true, false, false, false, true, true, true, true] [true, false, false, false, true, true, true, true] [5, 5, 5, 5, 3, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_272 : valid 1 [true, false, false, true, false, false, false, false] [true, false, false, true, false, false, false, false] [4, 4, 6, 6, 2, 2, 4, 4] [4, 4, 6, 6, 2, 2, 4, 4] 0 := by
  exact certify 1 [true, false, false, true, false, false, false, false] [true, false, false, true, false, false, false, false] [4, 4, 6, 6, 2, 2, 4, 4] [4, 4, 6, 6, 2, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_273 : valid 1 [true, false, false, true, false, false, false, true] [true, false, false, true, false, false, false, true] [5, 5, 7, 5, 3, 1, 3, 3] [5, 5, 7, 5, 3, 1, 3, 3] 6 := by
  exact certify 1 [true, false, false, true, false, false, false, true] [true, false, false, true, false, false, false, true] [5, 5, 7, 5, 3, 1, 3, 3] [5, 5, 7, 5, 3, 1, 3, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_274 : valid 1 [true, false, false, true, false, false, true, false] [true, false, false, true, false, false, true, false] [5, 3, 5, 7, 1, 3, 5, 3] [5, 3, 5, 7, 1, 3, 5, 3] 5 := by
  exact certify 1 [true, false, false, true, false, false, true, false] [true, false, false, true, false, false, true, false] [5, 3, 5, 7, 1, 3, 5, 3] [5, 3, 5, 7, 1, 3, 5, 3] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_275 : valid 1 [true, false, false, true, false, false, true, true] [true, false, false, true, false, false, true, true] [6, 4, 6, 6, 2, 2, 4, 2] [6, 4, 6, 6, 2, 2, 4, 2] 0 := by
  exact certify 1 [true, false, false, true, false, false, true, true] [true, false, false, true, false, false, true, true] [6, 4, 6, 6, 2, 2, 4, 2] [6, 4, 6, 6, 2, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_276 : valid 1 [true, false, false, true, false, true, false, false] [true, false, false, true, false, true, false, false] [3, 5, 5, 7, 1, 3, 3, 5] [3, 5, 5, 7, 1, 3, 3, 5] 5 := by
  exact certify 1 [true, false, false, true, false, true, false, false] [true, false, false, true, false, true, false, false] [3, 5, 5, 7, 1, 3, 3, 5] [3, 5, 5, 7, 1, 3, 3, 5] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_277 : valid 1 [true, false, false, true, false, true, false, true] [true, false, false, true, false, true, false, true] [4, 6, 6, 6, 2, 2, 2, 4] [4, 6, 6, 6, 2, 2, 2, 4] 0 := by
  exact certify 1 [true, false, false, true, false, true, false, true] [true, false, false, true, false, true, false, true] [4, 6, 6, 6, 2, 2, 2, 4] [4, 6, 6, 6, 2, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_278 : valid 1 [true, false, false, true, false, true, true, false] [true, false, false, true, false, true, true, false] [4, 4, 4, 8, 0, 4, 4, 4] [4, 4, 4, 8, 0, 4, 4, 4] 5 := by
  exact certify 1 [true, false, false, true, false, true, true, false] [true, false, false, true, false, true, true, false] [4, 4, 4, 8, 0, 4, 4, 4] [4, 4, 4, 8, 0, 4, 4, 4] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_279 : valid 1 [true, false, false, true, false, true, true, true] [true, false, false, true, false, true, true, true] [5, 5, 5, 7, 1, 3, 3, 3] [5, 5, 5, 7, 1, 3, 3, 3] 5 := by
  exact certify 1 [true, false, false, true, false, true, true, true] [true, false, false, true, false, true, true, true] [5, 5, 5, 7, 1, 3, 3, 3] [5, 5, 5, 7, 1, 3, 3, 3] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_280 : valid 1 [true, false, false, true, true, false, false, false] [true, false, false, true, true, false, false, false] [3, 3, 7, 5, 3, 1, 5, 5] [3, 3, 7, 5, 3, 1, 5, 5] 6 := by
  exact certify 1 [true, false, false, true, true, false, false, false] [true, false, false, true, true, false, false, false] [3, 3, 7, 5, 3, 1, 5, 5] [3, 3, 7, 5, 3, 1, 5, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_281 : valid 1 [true, false, false, true, true, false, false, true] [true, false, false, true, true, false, false, true] [4, 4, 8, 4, 4, 0, 4, 4] [4, 4, 8, 4, 4, 0, 4, 4] 6 := by
  exact certify 1 [true, false, false, true, true, false, false, true] [true, false, false, true, true, false, false, true] [4, 4, 8, 4, 4, 0, 4, 4] [4, 4, 8, 4, 4, 0, 4, 4] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_282 : valid 1 [true, false, false, true, true, false, true, false] [true, false, false, true, true, false, true, false] [4, 2, 6, 6, 2, 2, 6, 4] [4, 2, 6, 6, 2, 2, 6, 4] 0 := by
  exact certify 1 [true, false, false, true, true, false, true, false] [true, false, false, true, true, false, true, false] [4, 2, 6, 6, 2, 2, 6, 4] [4, 2, 6, 6, 2, 2, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_283 : valid 1 [true, false, false, true, true, false, true, true] [true, false, false, true, true, false, true, true] [5, 3, 7, 5, 3, 1, 5, 3] [5, 3, 7, 5, 3, 1, 5, 3] 6 := by
  exact certify 1 [true, false, false, true, true, false, true, true] [true, false, false, true, true, false, true, true] [5, 3, 7, 5, 3, 1, 5, 3] [5, 3, 7, 5, 3, 1, 5, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_284 : valid 1 [true, false, false, true, true, true, false, false] [true, false, false, true, true, true, false, false] [2, 4, 6, 6, 2, 2, 4, 6] [2, 4, 6, 6, 2, 2, 4, 6] 0 := by
  exact certify 1 [true, false, false, true, true, true, false, false] [true, false, false, true, true, true, false, false] [2, 4, 6, 6, 2, 2, 4, 6] [2, 4, 6, 6, 2, 2, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_285 : valid 1 [true, false, false, true, true, true, false, true] [true, false, false, true, true, true, false, true] [3, 5, 7, 5, 3, 1, 3, 5] [3, 5, 7, 5, 3, 1, 3, 5] 6 := by
  exact certify 1 [true, false, false, true, true, true, false, true] [true, false, false, true, true, true, false, true] [3, 5, 7, 5, 3, 1, 3, 5] [3, 5, 7, 5, 3, 1, 3, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_286 : valid 1 [true, false, false, true, true, true, true, false] [true, false, false, true, true, true, true, false] [3, 3, 5, 7, 1, 3, 5, 5] [3, 3, 5, 7, 1, 3, 5, 5] 5 := by
  exact certify 1 [true, false, false, true, true, true, true, false] [true, false, false, true, true, true, true, false] [3, 3, 5, 7, 1, 3, 5, 5] [3, 3, 5, 7, 1, 3, 5, 5] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_287 : valid 1 [true, false, false, true, true, true, true, true] [true, false, false, true, true, true, true, true] [4, 4, 6, 6, 2, 2, 4, 4] [4, 4, 6, 6, 2, 2, 4, 4] 0 := by
  exact certify 1 [true, false, false, true, true, true, true, true] [true, false, false, true, true, true, true, true] [4, 4, 6, 6, 2, 2, 4, 4] [4, 4, 6, 6, 2, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_288 : valid 1 [true, false, true, false, false, false, false, false] [true, false, true, false, false, false, false, false] [4, 6, 4, 4, 4, 4, 2, 4] [4, 6, 4, 4, 4, 4, 2, 4] 0 := by
  exact certify 1 [true, false, true, false, false, false, false, false] [true, false, true, false, false, false, false, false] [4, 6, 4, 4, 4, 4, 2, 4] [4, 6, 4, 4, 4, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_289 : valid 1 [true, false, true, false, false, false, false, true] [true, false, true, false, false, false, false, true] [5, 7, 5, 3, 5, 3, 1, 3] [5, 7, 5, 3, 5, 3, 1, 3] 7 := by
  exact certify 1 [true, false, true, false, false, false, false, true] [true, false, true, false, false, false, false, true] [5, 7, 5, 3, 5, 3, 1, 3] [5, 7, 5, 3, 5, 3, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_290 : valid 1 [true, false, true, false, false, false, true, false] [true, false, true, false, false, false, true, false] [5, 5, 3, 5, 3, 5, 3, 3] [5, 5, 3, 5, 3, 5, 3, 3] 0 := by
  exact certify 1 [true, false, true, false, false, false, true, false] [true, false, true, false, false, false, true, false] [5, 5, 3, 5, 3, 5, 3, 3] [5, 5, 3, 5, 3, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_291 : valid 1 [true, false, true, false, false, false, true, true] [true, false, true, false, false, false, true, true] [6, 6, 4, 4, 4, 4, 2, 2] [6, 6, 4, 4, 4, 4, 2, 2] 0 := by
  exact certify 1 [true, false, true, false, false, false, true, true] [true, false, true, false, false, false, true, true] [6, 6, 4, 4, 4, 4, 2, 2] [6, 6, 4, 4, 4, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_292 : valid 1 [true, false, true, false, false, true, false, false] [true, false, true, false, false, true, false, false] [3, 7, 3, 5, 3, 5, 1, 5] [3, 7, 3, 5, 3, 5, 1, 5] 7 := by
  exact certify 1 [true, false, true, false, false, true, false, false] [true, false, true, false, false, true, false, false] [3, 7, 3, 5, 3, 5, 1, 5] [3, 7, 3, 5, 3, 5, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_293 : valid 1 [true, false, true, false, false, true, false, true] [true, false, true, false, false, true, false, true] [4, 8, 4, 4, 4, 4, 0, 4] [4, 8, 4, 4, 4, 4, 0, 4] 7 := by
  exact certify 1 [true, false, true, false, false, true, false, true] [true, false, true, false, false, true, false, true] [4, 8, 4, 4, 4, 4, 0, 4] [4, 8, 4, 4, 4, 4, 0, 4] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_294 : valid 1 [true, false, true, false, false, true, true, false] [true, false, true, false, false, true, true, false] [4, 6, 2, 6, 2, 6, 2, 4] [4, 6, 2, 6, 2, 6, 2, 4] 0 := by
  exact certify 1 [true, false, true, false, false, true, true, false] [true, false, true, false, false, true, true, false] [4, 6, 2, 6, 2, 6, 2, 4] [4, 6, 2, 6, 2, 6, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_295 : valid 1 [true, false, true, false, false, true, true, true] [true, false, true, false, false, true, true, true] [5, 7, 3, 5, 3, 5, 1, 3] [5, 7, 3, 5, 3, 5, 1, 3] 7 := by
  exact certify 1 [true, false, true, false, false, true, true, true] [true, false, true, false, false, true, true, true] [5, 7, 3, 5, 3, 5, 1, 3] [5, 7, 3, 5, 3, 5, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_296 : valid 1 [true, false, true, false, true, false, false, false] [true, false, true, false, true, false, false, false] [3, 5, 5, 3, 5, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 := by
  exact certify 1 [true, false, true, false, true, false, false, false] [true, false, true, false, true, false, false, false] [3, 5, 5, 3, 5, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_297 : valid 1 [true, false, true, false, true, false, false, true] [true, false, true, false, true, false, false, true] [4, 6, 6, 2, 6, 2, 2, 4] [4, 6, 6, 2, 6, 2, 2, 4] 0 := by
  exact certify 1 [true, false, true, false, true, false, false, true] [true, false, true, false, true, false, false, true] [4, 6, 6, 2, 6, 2, 2, 4] [4, 6, 6, 2, 6, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_298 : valid 1 [true, false, true, false, true, false, true, false] [true, false, true, false, true, false, true, false] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 1 [true, false, true, false, true, false, true, false] [true, false, true, false, true, false, true, false] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_299 : valid 1 [true, false, true, false, true, false, true, true] [true, false, true, false, true, false, true, true] [5, 5, 5, 3, 5, 3, 3, 3] [5, 5, 5, 3, 5, 3, 3, 3] 0 := by
  exact certify 1 [true, false, true, false, true, false, true, true] [true, false, true, false, true, false, true, true] [5, 5, 5, 3, 5, 3, 3, 3] [5, 5, 5, 3, 5, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_300 : valid 1 [true, false, true, false, true, true, false, false] [true, false, true, false, true, true, false, false] [2, 6, 4, 4, 4, 4, 2, 6] [2, 6, 4, 4, 4, 4, 2, 6] 0 := by
  exact certify 1 [true, false, true, false, true, true, false, false] [true, false, true, false, true, true, false, false] [2, 6, 4, 4, 4, 4, 2, 6] [2, 6, 4, 4, 4, 4, 2, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_301 : valid 1 [true, false, true, false, true, true, false, true] [true, false, true, false, true, true, false, true] [3, 7, 5, 3, 5, 3, 1, 5] [3, 7, 5, 3, 5, 3, 1, 5] 7 := by
  exact certify 1 [true, false, true, false, true, true, false, true] [true, false, true, false, true, true, false, true] [3, 7, 5, 3, 5, 3, 1, 5] [3, 7, 5, 3, 5, 3, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_302 : valid 1 [true, false, true, false, true, true, true, false] [true, false, true, false, true, true, true, false] [3, 5, 3, 5, 3, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 := by
  exact certify 1 [true, false, true, false, true, true, true, false] [true, false, true, false, true, true, true, false] [3, 5, 3, 5, 3, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_303 : valid 1 [true, false, true, false, true, true, true, true] [true, false, true, false, true, true, true, true] [4, 6, 4, 4, 4, 4, 2, 4] [4, 6, 4, 4, 4, 4, 2, 4] 0 := by
  exact certify 1 [true, false, true, false, true, true, true, true] [true, false, true, false, true, true, true, true] [4, 6, 4, 4, 4, 4, 2, 4] [4, 6, 4, 4, 4, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_304 : valid 1 [true, false, true, true, false, false, false, false] [true, false, true, true, false, false, false, false] [3, 5, 5, 5, 3, 3, 3, 5] [3, 5, 5, 5, 3, 3, 3, 5] 0 := by
  exact certify 1 [true, false, true, true, false, false, false, false] [true, false, true, true, false, false, false, false] [3, 5, 5, 5, 3, 3, 3, 5] [3, 5, 5, 5, 3, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_305 : valid 1 [true, false, true, true, false, false, false, true] [true, false, true, true, false, false, false, true] [4, 6, 6, 4, 4, 2, 2, 4] [4, 6, 6, 4, 4, 2, 2, 4] 0 := by
  exact certify 1 [true, false, true, true, false, false, false, true] [true, false, true, true, false, false, false, true] [4, 6, 6, 4, 4, 2, 2, 4] [4, 6, 6, 4, 4, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_306 : valid 1 [true, false, true, true, false, false, true, false] [true, false, true, true, false, false, true, false] [4, 4, 4, 6, 2, 4, 4, 4] [4, 4, 4, 6, 2, 4, 4, 4] 0 := by
  exact certify 1 [true, false, true, true, false, false, true, false] [true, false, true, true, false, false, true, false] [4, 4, 4, 6, 2, 4, 4, 4] [4, 4, 4, 6, 2, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_307 : valid 1 [true, false, true, true, false, false, true, true] [true, false, true, true, false, false, true, true] [5, 5, 5, 5, 3, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 := by
  exact certify 1 [true, false, true, true, false, false, true, true] [true, false, true, true, false, false, true, true] [5, 5, 5, 5, 3, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_308 : valid 1 [true, false, true, true, false, true, false, false] [true, false, true, true, false, true, false, false] [2, 6, 4, 6, 2, 4, 2, 6] [2, 6, 4, 6, 2, 4, 2, 6] 0 := by
  exact certify 1 [true, false, true, true, false, true, false, false] [true, false, true, true, false, true, false, false] [2, 6, 4, 6, 2, 4, 2, 6] [2, 6, 4, 6, 2, 4, 2, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_309 : valid 1 [true, false, true, true, false, true, false, true] [true, false, true, true, false, true, false, true] [3, 7, 5, 5, 3, 3, 1, 5] [3, 7, 5, 5, 3, 3, 1, 5] 7 := by
  exact certify 1 [true, false, true, true, false, true, false, true] [true, false, true, true, false, true, false, true] [3, 7, 5, 5, 3, 3, 1, 5] [3, 7, 5, 5, 3, 3, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_310 : valid 1 [true, false, true, true, false, true, true, false] [true, false, true, true, false, true, true, false] [3, 5, 3, 7, 1, 5, 3, 5] [3, 5, 3, 7, 1, 5, 3, 5] 5 := by
  exact certify 1 [true, false, true, true, false, true, true, false] [true, false, true, true, false, true, true, false] [3, 5, 3, 7, 1, 5, 3, 5] [3, 5, 3, 7, 1, 5, 3, 5] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_311 : valid 1 [true, false, true, true, false, true, true, true] [true, false, true, true, false, true, true, true] [4, 6, 4, 6, 2, 4, 2, 4] [4, 6, 4, 6, 2, 4, 2, 4] 0 := by
  exact certify 1 [true, false, true, true, false, true, true, true] [true, false, true, true, false, true, true, true] [4, 6, 4, 6, 2, 4, 2, 4] [4, 6, 4, 6, 2, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_312 : valid 1 [true, false, true, true, true, false, false, false] [true, false, true, true, true, false, false, false] [2, 4, 6, 4, 4, 2, 4, 6] [2, 4, 6, 4, 4, 2, 4, 6] 0 := by
  exact certify 1 [true, false, true, true, true, false, false, false] [true, false, true, true, true, false, false, false] [2, 4, 6, 4, 4, 2, 4, 6] [2, 4, 6, 4, 4, 2, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_313 : valid 1 [true, false, true, true, true, false, false, true] [true, false, true, true, true, false, false, true] [3, 5, 7, 3, 5, 1, 3, 5] [3, 5, 7, 3, 5, 1, 3, 5] 6 := by
  exact certify 1 [true, false, true, true, true, false, false, true] [true, false, true, true, true, false, false, true] [3, 5, 7, 3, 5, 1, 3, 5] [3, 5, 7, 3, 5, 1, 3, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_314 : valid 1 [true, false, true, true, true, false, true, false] [true, false, true, true, true, false, true, false] [3, 3, 5, 5, 3, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 := by
  exact certify 1 [true, false, true, true, true, false, true, false] [true, false, true, true, true, false, true, false] [3, 3, 5, 5, 3, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_315 : valid 1 [true, false, true, true, true, false, true, true] [true, false, true, true, true, false, true, true] [4, 4, 6, 4, 4, 2, 4, 4] [4, 4, 6, 4, 4, 2, 4, 4] 0 := by
  exact certify 1 [true, false, true, true, true, false, true, true] [true, false, true, true, true, false, true, true] [4, 4, 6, 4, 4, 2, 4, 4] [4, 4, 6, 4, 4, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_316 : valid 1 [true, false, true, true, true, true, false, false] [true, false, true, true, true, true, false, false] [1, 5, 5, 5, 3, 3, 3, 7] [1, 5, 5, 5, 3, 3, 3, 7] 1 := by
  exact certify 1 [true, false, true, true, true, true, false, false] [true, false, true, true, true, true, false, false] [1, 5, 5, 5, 3, 3, 3, 7] [1, 5, 5, 5, 3, 3, 3, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_317 : valid 1 [true, false, true, true, true, true, false, true] [true, false, true, true, true, true, false, true] [2, 6, 6, 4, 4, 2, 2, 6] [2, 6, 6, 4, 4, 2, 2, 6] 0 := by
  exact certify 1 [true, false, true, true, true, true, false, true] [true, false, true, true, true, true, false, true] [2, 6, 6, 4, 4, 2, 2, 6] [2, 6, 6, 4, 4, 2, 2, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_318 : valid 1 [true, false, true, true, true, true, true, false] [true, false, true, true, true, true, true, false] [2, 4, 4, 6, 2, 4, 4, 6] [2, 4, 4, 6, 2, 4, 4, 6] 0 := by
  exact certify 1 [true, false, true, true, true, true, true, false] [true, false, true, true, true, true, true, false] [2, 4, 4, 6, 2, 4, 4, 6] [2, 4, 4, 6, 2, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_319 : valid 1 [true, false, true, true, true, true, true, true] [true, false, true, true, true, true, true, true] [3, 5, 5, 5, 3, 3, 3, 5] [3, 5, 5, 5, 3, 3, 3, 5] 0 := by
  exact certify 1 [true, false, true, true, true, true, true, true] [true, false, true, true, true, true, true, true] [3, 5, 5, 5, 3, 3, 3, 5] [3, 5, 5, 5, 3, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_320 : valid 1 [true, true, false, false, false, false, false, false] [true, true, false, false, false, false, false, false] [6, 4, 4, 4, 4, 4, 4, 2] [6, 4, 4, 4, 4, 4, 4, 2] 0 := by
  exact certify 1 [true, true, false, false, false, false, false, false] [true, true, false, false, false, false, false, false] [6, 4, 4, 4, 4, 4, 4, 2] [6, 4, 4, 4, 4, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_321 : valid 1 [true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, true] [7, 5, 5, 3, 5, 3, 3, 1] [7, 5, 5, 3, 5, 3, 3, 1] 8 := by
  exact certify 1 [true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, true] [7, 5, 5, 3, 5, 3, 3, 1] [7, 5, 5, 3, 5, 3, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_322 : valid 1 [true, true, false, false, false, false, true, false] [true, true, false, false, false, false, true, false] [7, 3, 3, 5, 3, 5, 5, 1] [7, 3, 3, 5, 3, 5, 5, 1] 8 := by
  exact certify 1 [true, true, false, false, false, false, true, false] [true, true, false, false, false, false, true, false] [7, 3, 3, 5, 3, 5, 5, 1] [7, 3, 3, 5, 3, 5, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_323 : valid 1 [true, true, false, false, false, false, true, true] [true, true, false, false, false, false, true, true] [8, 4, 4, 4, 4, 4, 4, 0] [8, 4, 4, 4, 4, 4, 4, 0] 8 := by
  exact certify 1 [true, true, false, false, false, false, true, true] [true, true, false, false, false, false, true, true] [8, 4, 4, 4, 4, 4, 4, 0] [8, 4, 4, 4, 4, 4, 4, 0] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_324 : valid 1 [true, true, false, false, false, true, false, false] [true, true, false, false, false, true, false, false] [5, 5, 3, 5, 3, 5, 3, 3] [5, 5, 3, 5, 3, 5, 3, 3] 0 := by
  exact certify 1 [true, true, false, false, false, true, false, false] [true, true, false, false, false, true, false, false] [5, 5, 3, 5, 3, 5, 3, 3] [5, 5, 3, 5, 3, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_325 : valid 1 [true, true, false, false, false, true, false, true] [true, true, false, false, false, true, false, true] [6, 6, 4, 4, 4, 4, 2, 2] [6, 6, 4, 4, 4, 4, 2, 2] 0 := by
  exact certify 1 [true, true, false, false, false, true, false, true] [true, true, false, false, false, true, false, true] [6, 6, 4, 4, 4, 4, 2, 2] [6, 6, 4, 4, 4, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_326 : valid 1 [true, true, false, false, false, true, true, false] [true, true, false, false, false, true, true, false] [6, 4, 2, 6, 2, 6, 4, 2] [6, 4, 2, 6, 2, 6, 4, 2] 0 := by
  exact certify 1 [true, true, false, false, false, true, true, false] [true, true, false, false, false, true, true, false] [6, 4, 2, 6, 2, 6, 4, 2] [6, 4, 2, 6, 2, 6, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_327 : valid 1 [true, true, false, false, false, true, true, true] [true, true, false, false, false, true, true, true] [7, 5, 3, 5, 3, 5, 3, 1] [7, 5, 3, 5, 3, 5, 3, 1] 8 := by
  exact certify 1 [true, true, false, false, false, true, true, true] [true, true, false, false, false, true, true, true] [7, 5, 3, 5, 3, 5, 3, 1] [7, 5, 3, 5, 3, 5, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_328 : valid 1 [true, true, false, false, true, false, false, false] [true, true, false, false, true, false, false, false] [5, 3, 5, 3, 5, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 := by
  exact certify 1 [true, true, false, false, true, false, false, false] [true, true, false, false, true, false, false, false] [5, 3, 5, 3, 5, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_329 : valid 1 [true, true, false, false, true, false, false, true] [true, true, false, false, true, false, false, true] [6, 4, 6, 2, 6, 2, 4, 2] [6, 4, 6, 2, 6, 2, 4, 2] 0 := by
  exact certify 1 [true, true, false, false, true, false, false, true] [true, true, false, false, true, false, false, true] [6, 4, 6, 2, 6, 2, 4, 2] [6, 4, 6, 2, 6, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_330 : valid 1 [true, true, false, false, true, false, true, false] [true, true, false, false, true, false, true, false] [6, 2, 4, 4, 4, 4, 6, 2] [6, 2, 4, 4, 4, 4, 6, 2] 0 := by
  exact certify 1 [true, true, false, false, true, false, true, false] [true, true, false, false, true, false, true, false] [6, 2, 4, 4, 4, 4, 6, 2] [6, 2, 4, 4, 4, 4, 6, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_331 : valid 1 [true, true, false, false, true, false, true, true] [true, true, false, false, true, false, true, true] [7, 3, 5, 3, 5, 3, 5, 1] [7, 3, 5, 3, 5, 3, 5, 1] 8 := by
  exact certify 1 [true, true, false, false, true, false, true, true] [true, true, false, false, true, false, true, true] [7, 3, 5, 3, 5, 3, 5, 1] [7, 3, 5, 3, 5, 3, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_332 : valid 1 [true, true, false, false, true, true, false, false] [true, true, false, false, true, true, false, false] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 1 [true, true, false, false, true, true, false, false] [true, true, false, false, true, true, false, false] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_333 : valid 1 [true, true, false, false, true, true, false, true] [true, true, false, false, true, true, false, true] [5, 5, 5, 3, 5, 3, 3, 3] [5, 5, 5, 3, 5, 3, 3, 3] 0 := by
  exact certify 1 [true, true, false, false, true, true, false, true] [true, true, false, false, true, true, false, true] [5, 5, 5, 3, 5, 3, 3, 3] [5, 5, 5, 3, 5, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_334 : valid 1 [true, true, false, false, true, true, true, false] [true, true, false, false, true, true, true, false] [5, 3, 3, 5, 3, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 := by
  exact certify 1 [true, true, false, false, true, true, true, false] [true, true, false, false, true, true, true, false] [5, 3, 3, 5, 3, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_335 : valid 1 [true, true, false, false, true, true, true, true] [true, true, false, false, true, true, true, true] [6, 4, 4, 4, 4, 4, 4, 2] [6, 4, 4, 4, 4, 4, 4, 2] 0 := by
  exact certify 1 [true, true, false, false, true, true, true, true] [true, true, false, false, true, true, true, true] [6, 4, 4, 4, 4, 4, 4, 2] [6, 4, 4, 4, 4, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_336 : valid 1 [true, true, false, true, false, false, false, false] [true, true, false, true, false, false, false, false] [5, 3, 5, 5, 3, 3, 5, 3] [5, 3, 5, 5, 3, 3, 5, 3] 0 := by
  exact certify 1 [true, true, false, true, false, false, false, false] [true, true, false, true, false, false, false, false] [5, 3, 5, 5, 3, 3, 5, 3] [5, 3, 5, 5, 3, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_337 : valid 1 [true, true, false, true, false, false, false, true] [true, true, false, true, false, false, false, true] [6, 4, 6, 4, 4, 2, 4, 2] [6, 4, 6, 4, 4, 2, 4, 2] 0 := by
  exact certify 1 [true, true, false, true, false, false, false, true] [true, true, false, true, false, false, false, true] [6, 4, 6, 4, 4, 2, 4, 2] [6, 4, 6, 4, 4, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_338 : valid 1 [true, true, false, true, false, false, true, false] [true, true, false, true, false, false, true, false] [6, 2, 4, 6, 2, 4, 6, 2] [6, 2, 4, 6, 2, 4, 6, 2] 0 := by
  exact certify 1 [true, true, false, true, false, false, true, false] [true, true, false, true, false, false, true, false] [6, 2, 4, 6, 2, 4, 6, 2] [6, 2, 4, 6, 2, 4, 6, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_339 : valid 1 [true, true, false, true, false, false, true, true] [true, true, false, true, false, false, true, true] [7, 3, 5, 5, 3, 3, 5, 1] [7, 3, 5, 5, 3, 3, 5, 1] 8 := by
  exact certify 1 [true, true, false, true, false, false, true, true] [true, true, false, true, false, false, true, true] [7, 3, 5, 5, 3, 3, 5, 1] [7, 3, 5, 5, 3, 3, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_340 : valid 1 [true, true, false, true, false, true, false, false] [true, true, false, true, false, true, false, false] [4, 4, 4, 6, 2, 4, 4, 4] [4, 4, 4, 6, 2, 4, 4, 4] 0 := by
  exact certify 1 [true, true, false, true, false, true, false, false] [true, true, false, true, false, true, false, false] [4, 4, 4, 6, 2, 4, 4, 4] [4, 4, 4, 6, 2, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_341 : valid 1 [true, true, false, true, false, true, false, true] [true, true, false, true, false, true, false, true] [5, 5, 5, 5, 3, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 := by
  exact certify 1 [true, true, false, true, false, true, false, true] [true, true, false, true, false, true, false, true] [5, 5, 5, 5, 3, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_342 : valid 1 [true, true, false, true, false, true, true, false] [true, true, false, true, false, true, true, false] [5, 3, 3, 7, 1, 5, 5, 3] [5, 3, 3, 7, 1, 5, 5, 3] 5 := by
  exact certify 1 [true, true, false, true, false, true, true, false] [true, true, false, true, false, true, true, false] [5, 3, 3, 7, 1, 5, 5, 3] [5, 3, 3, 7, 1, 5, 5, 3] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_343 : valid 1 [true, true, false, true, false, true, true, true] [true, true, false, true, false, true, true, true] [6, 4, 4, 6, 2, 4, 4, 2] [6, 4, 4, 6, 2, 4, 4, 2] 0 := by
  exact certify 1 [true, true, false, true, false, true, true, true] [true, true, false, true, false, true, true, true] [6, 4, 4, 6, 2, 4, 4, 2] [6, 4, 4, 6, 2, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_344 : valid 1 [true, true, false, true, true, false, false, false] [true, true, false, true, true, false, false, false] [4, 2, 6, 4, 4, 2, 6, 4] [4, 2, 6, 4, 4, 2, 6, 4] 0 := by
  exact certify 1 [true, true, false, true, true, false, false, false] [true, true, false, true, true, false, false, false] [4, 2, 6, 4, 4, 2, 6, 4] [4, 2, 6, 4, 4, 2, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_345 : valid 1 [true, true, false, true, true, false, false, true] [true, true, false, true, true, false, false, true] [5, 3, 7, 3, 5, 1, 5, 3] [5, 3, 7, 3, 5, 1, 5, 3] 6 := by
  exact certify 1 [true, true, false, true, true, false, false, true] [true, true, false, true, true, false, false, true] [5, 3, 7, 3, 5, 1, 5, 3] [5, 3, 7, 3, 5, 1, 5, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_346 : valid 1 [true, true, false, true, true, false, true, false] [true, true, false, true, true, false, true, false] [5, 1, 5, 5, 3, 3, 7, 3] [5, 1, 5, 5, 3, 3, 7, 3] 2 := by
  exact certify 1 [true, true, false, true, true, false, true, false] [true, true, false, true, true, false, true, false] [5, 1, 5, 5, 3, 3, 7, 3] [5, 1, 5, 5, 3, 3, 7, 3] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_347 : valid 1 [true, true, false, true, true, false, true, true] [true, true, false, true, true, false, true, true] [6, 2, 6, 4, 4, 2, 6, 2] [6, 2, 6, 4, 4, 2, 6, 2] 0 := by
  exact certify 1 [true, true, false, true, true, false, true, true] [true, true, false, true, true, false, true, true] [6, 2, 6, 4, 4, 2, 6, 2] [6, 2, 6, 4, 4, 2, 6, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_348 : valid 1 [true, true, false, true, true, true, false, false] [true, true, false, true, true, true, false, false] [3, 3, 5, 5, 3, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 := by
  exact certify 1 [true, true, false, true, true, true, false, false] [true, true, false, true, true, true, false, false] [3, 3, 5, 5, 3, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_349 : valid 1 [true, true, false, true, true, true, false, true] [true, true, false, true, true, true, false, true] [4, 4, 6, 4, 4, 2, 4, 4] [4, 4, 6, 4, 4, 2, 4, 4] 0 := by
  exact certify 1 [true, true, false, true, true, true, false, true] [true, true, false, true, true, true, false, true] [4, 4, 6, 4, 4, 2, 4, 4] [4, 4, 6, 4, 4, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_350 : valid 1 [true, true, false, true, true, true, true, false] [true, true, false, true, true, true, true, false] [4, 2, 4, 6, 2, 4, 6, 4] [4, 2, 4, 6, 2, 4, 6, 4] 0 := by
  exact certify 1 [true, true, false, true, true, true, true, false] [true, true, false, true, true, true, true, false] [4, 2, 4, 6, 2, 4, 6, 4] [4, 2, 4, 6, 2, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_351 : valid 1 [true, true, false, true, true, true, true, true] [true, true, false, true, true, true, true, true] [5, 3, 5, 5, 3, 3, 5, 3] [5, 3, 5, 5, 3, 3, 5, 3] 0 := by
  exact certify 1 [true, true, false, true, true, true, true, true] [true, true, false, true, true, true, true, true] [5, 3, 5, 5, 3, 3, 5, 3] [5, 3, 5, 5, 3, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_352 : valid 1 [true, true, true, false, false, false, false, false] [true, true, true, false, false, false, false, false] [5, 5, 3, 3, 5, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 := by
  exact certify 1 [true, true, true, false, false, false, false, false] [true, true, true, false, false, false, false, false] [5, 5, 3, 3, 5, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_353 : valid 1 [true, true, true, false, false, false, false, true] [true, true, true, false, false, false, false, true] [6, 6, 4, 2, 6, 4, 2, 2] [6, 6, 4, 2, 6, 4, 2, 2] 0 := by
  exact certify 1 [true, true, true, false, false, false, false, true] [true, true, true, false, false, false, false, true] [6, 6, 4, 2, 6, 4, 2, 2] [6, 6, 4, 2, 6, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_354 : valid 1 [true, true, true, false, false, false, true, false] [true, true, true, false, false, false, true, false] [6, 4, 2, 4, 4, 6, 4, 2] [6, 4, 2, 4, 4, 6, 4, 2] 0 := by
  exact certify 1 [true, true, true, false, false, false, true, false] [true, true, true, false, false, false, true, false] [6, 4, 2, 4, 4, 6, 4, 2] [6, 4, 2, 4, 4, 6, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_355 : valid 1 [true, true, true, false, false, false, true, true] [true, true, true, false, false, false, true, true] [7, 5, 3, 3, 5, 5, 3, 1] [7, 5, 3, 3, 5, 5, 3, 1] 8 := by
  exact certify 1 [true, true, true, false, false, false, true, true] [true, true, true, false, false, false, true, true] [7, 5, 3, 3, 5, 5, 3, 1] [7, 5, 3, 3, 5, 5, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_356 : valid 1 [true, true, true, false, false, true, false, false] [true, true, true, false, false, true, false, false] [4, 6, 2, 4, 4, 6, 2, 4] [4, 6, 2, 4, 4, 6, 2, 4] 0 := by
  exact certify 1 [true, true, true, false, false, true, false, false] [true, true, true, false, false, true, false, false] [4, 6, 2, 4, 4, 6, 2, 4] [4, 6, 2, 4, 4, 6, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_357 : valid 1 [true, true, true, false, false, true, false, true] [true, true, true, false, false, true, false, true] [5, 7, 3, 3, 5, 5, 1, 3] [5, 7, 3, 3, 5, 5, 1, 3] 7 := by
  exact certify 1 [true, true, true, false, false, true, false, true] [true, true, true, false, false, true, false, true] [5, 7, 3, 3, 5, 5, 1, 3] [5, 7, 3, 3, 5, 5, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_358 : valid 1 [true, true, true, false, false, true, true, false] [true, true, true, false, false, true, true, false] [5, 5, 1, 5, 3, 7, 3, 3] [5, 5, 1, 5, 3, 7, 3, 3] 3 := by
  exact certify 1 [true, true, true, false, false, true, true, false] [true, true, true, false, false, true, true, false] [5, 5, 1, 5, 3, 7, 3, 3] [5, 5, 1, 5, 3, 7, 3, 3] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_359 : valid 1 [true, true, true, false, false, true, true, true] [true, true, true, false, false, true, true, true] [6, 6, 2, 4, 4, 6, 2, 2] [6, 6, 2, 4, 4, 6, 2, 2] 0 := by
  exact certify 1 [true, true, true, false, false, true, true, true] [true, true, true, false, false, true, true, true] [6, 6, 2, 4, 4, 6, 2, 2] [6, 6, 2, 4, 4, 6, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_360 : valid 1 [true, true, true, false, true, false, false, false] [true, true, true, false, true, false, false, false] [4, 4, 4, 2, 6, 4, 4, 4] [4, 4, 4, 2, 6, 4, 4, 4] 0 := by
  exact certify 1 [true, true, true, false, true, false, false, false] [true, true, true, false, true, false, false, false] [4, 4, 4, 2, 6, 4, 4, 4] [4, 4, 4, 2, 6, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_361 : valid 1 [true, true, true, false, true, false, false, true] [true, true, true, false, true, false, false, true] [5, 5, 5, 1, 7, 3, 3, 3] [5, 5, 5, 1, 7, 3, 3, 3] 4 := by
  exact certify 1 [true, true, true, false, true, false, false, true] [true, true, true, false, true, false, false, true] [5, 5, 5, 1, 7, 3, 3, 3] [5, 5, 5, 1, 7, 3, 3, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_362 : valid 1 [true, true, true, false, true, false, true, false] [true, true, true, false, true, false, true, false] [5, 3, 3, 3, 5, 5, 5, 3] [5, 3, 3, 3, 5, 5, 5, 3] 0 := by
  exact certify 1 [true, true, true, false, true, false, true, false] [true, true, true, false, true, false, true, false] [5, 3, 3, 3, 5, 5, 5, 3] [5, 3, 3, 3, 5, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_363 : valid 1 [true, true, true, false, true, false, true, true] [true, true, true, false, true, false, true, true] [6, 4, 4, 2, 6, 4, 4, 2] [6, 4, 4, 2, 6, 4, 4, 2] 0 := by
  exact certify 1 [true, true, true, false, true, false, true, true] [true, true, true, false, true, false, true, true] [6, 4, 4, 2, 6, 4, 4, 2] [6, 4, 4, 2, 6, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_364 : valid 1 [true, true, true, false, true, true, false, false] [true, true, true, false, true, true, false, false] [3, 5, 3, 3, 5, 5, 3, 5] [3, 5, 3, 3, 5, 5, 3, 5] 0 := by
  exact certify 1 [true, true, true, false, true, true, false, false] [true, true, true, false, true, true, false, false] [3, 5, 3, 3, 5, 5, 3, 5] [3, 5, 3, 3, 5, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_365 : valid 1 [true, true, true, false, true, true, false, true] [true, true, true, false, true, true, false, true] [4, 6, 4, 2, 6, 4, 2, 4] [4, 6, 4, 2, 6, 4, 2, 4] 0 := by
  exact certify 1 [true, true, true, false, true, true, false, true] [true, true, true, false, true, true, false, true] [4, 6, 4, 2, 6, 4, 2, 4] [4, 6, 4, 2, 6, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_366 : valid 1 [true, true, true, false, true, true, true, false] [true, true, true, false, true, true, true, false] [4, 4, 2, 4, 4, 6, 4, 4] [4, 4, 2, 4, 4, 6, 4, 4] 0 := by
  exact certify 1 [true, true, true, false, true, true, true, false] [true, true, true, false, true, true, true, false] [4, 4, 2, 4, 4, 6, 4, 4] [4, 4, 2, 4, 4, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_367 : valid 1 [true, true, true, false, true, true, true, true] [true, true, true, false, true, true, true, true] [5, 5, 3, 3, 5, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 := by
  exact certify 1 [true, true, true, false, true, true, true, true] [true, true, true, false, true, true, true, true] [5, 5, 3, 3, 5, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_368 : valid 1 [true, true, true, true, false, false, false, false] [true, true, true, true, false, false, false, false] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 1 [true, true, true, true, false, false, false, false] [true, true, true, true, false, false, false, false] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_369 : valid 1 [true, true, true, true, false, false, false, true] [true, true, true, true, false, false, false, true] [5, 5, 5, 3, 5, 3, 3, 3] [5, 5, 5, 3, 5, 3, 3, 3] 0 := by
  exact certify 1 [true, true, true, true, false, false, false, true] [true, true, true, true, false, false, false, true] [5, 5, 5, 3, 5, 3, 3, 3] [5, 5, 5, 3, 5, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_370 : valid 1 [true, true, true, true, false, false, true, false] [true, true, true, true, false, false, true, false] [5, 3, 3, 5, 3, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 := by
  exact certify 1 [true, true, true, true, false, false, true, false] [true, true, true, true, false, false, true, false] [5, 3, 3, 5, 3, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_371 : valid 1 [true, true, true, true, false, false, true, true] [true, true, true, true, false, false, true, true] [6, 4, 4, 4, 4, 4, 4, 2] [6, 4, 4, 4, 4, 4, 4, 2] 0 := by
  exact certify 1 [true, true, true, true, false, false, true, true] [true, true, true, true, false, false, true, true] [6, 4, 4, 4, 4, 4, 4, 2] [6, 4, 4, 4, 4, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_372 : valid 1 [true, true, true, true, false, true, false, false] [true, true, true, true, false, true, false, false] [3, 5, 3, 5, 3, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 := by
  exact certify 1 [true, true, true, true, false, true, false, false] [true, true, true, true, false, true, false, false] [3, 5, 3, 5, 3, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_373 : valid 1 [true, true, true, true, false, true, false, true] [true, true, true, true, false, true, false, true] [4, 6, 4, 4, 4, 4, 2, 4] [4, 6, 4, 4, 4, 4, 2, 4] 0 := by
  exact certify 1 [true, true, true, true, false, true, false, true] [true, true, true, true, false, true, false, true] [4, 6, 4, 4, 4, 4, 2, 4] [4, 6, 4, 4, 4, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_374 : valid 1 [true, true, true, true, false, true, true, false] [true, true, true, true, false, true, true, false] [4, 4, 2, 6, 2, 6, 4, 4] [4, 4, 2, 6, 2, 6, 4, 4] 0 := by
  exact certify 1 [true, true, true, true, false, true, true, false] [true, true, true, true, false, true, true, false] [4, 4, 2, 6, 2, 6, 4, 4] [4, 4, 2, 6, 2, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_375 : valid 1 [true, true, true, true, false, true, true, true] [true, true, true, true, false, true, true, true] [5, 5, 3, 5, 3, 5, 3, 3] [5, 5, 3, 5, 3, 5, 3, 3] 0 := by
  exact certify 1 [true, true, true, true, false, true, true, true] [true, true, true, true, false, true, true, true] [5, 5, 3, 5, 3, 5, 3, 3] [5, 5, 3, 5, 3, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_376 : valid 1 [true, true, true, true, true, false, false, false] [true, true, true, true, true, false, false, false] [3, 3, 5, 3, 5, 3, 5, 5] [3, 3, 5, 3, 5, 3, 5, 5] 0 := by
  exact certify 1 [true, true, true, true, true, false, false, false] [true, true, true, true, true, false, false, false] [3, 3, 5, 3, 5, 3, 5, 5] [3, 3, 5, 3, 5, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_377 : valid 1 [true, true, true, true, true, false, false, true] [true, true, true, true, true, false, false, true] [4, 4, 6, 2, 6, 2, 4, 4] [4, 4, 6, 2, 6, 2, 4, 4] 0 := by
  exact certify 1 [true, true, true, true, true, false, false, true] [true, true, true, true, true, false, false, true] [4, 4, 6, 2, 6, 2, 4, 4] [4, 4, 6, 2, 6, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_378 : valid 1 [true, true, true, true, true, false, true, false] [true, true, true, true, true, false, true, false] [4, 2, 4, 4, 4, 4, 6, 4] [4, 2, 4, 4, 4, 4, 6, 4] 0 := by
  exact certify 1 [true, true, true, true, true, false, true, false] [true, true, true, true, true, false, true, false] [4, 2, 4, 4, 4, 4, 6, 4] [4, 2, 4, 4, 4, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_379 : valid 1 [true, true, true, true, true, false, true, true] [true, true, true, true, true, false, true, true] [5, 3, 5, 3, 5, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 := by
  exact certify 1 [true, true, true, true, true, false, true, true] [true, true, true, true, true, false, true, true] [5, 3, 5, 3, 5, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_380 : valid 1 [true, true, true, true, true, true, false, false] [true, true, true, true, true, true, false, false] [2, 4, 4, 4, 4, 4, 4, 6] [2, 4, 4, 4, 4, 4, 4, 6] 0 := by
  exact certify 1 [true, true, true, true, true, true, false, false] [true, true, true, true, true, true, false, false] [2, 4, 4, 4, 4, 4, 4, 6] [2, 4, 4, 4, 4, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_381 : valid 1 [true, true, true, true, true, true, false, true] [true, true, true, true, true, true, false, true] [3, 5, 5, 3, 5, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 := by
  exact certify 1 [true, true, true, true, true, true, false, true] [true, true, true, true, true, true, false, true] [3, 5, 5, 3, 5, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_382 : valid 1 [true, true, true, true, true, true, true, false] [true, true, true, true, true, true, true, false] [3, 3, 3, 5, 3, 5, 5, 5] [3, 3, 3, 5, 3, 5, 5, 5] 0 := by
  exact certify 1 [true, true, true, true, true, true, true, false] [true, true, true, true, true, true, true, false] [3, 3, 3, 5, 3, 5, 5, 5] [3, 3, 3, 5, 3, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_383 : valid 1 [true, true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 1 [true, true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true] [4, 4, 4, 4, 4, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_384 : valid 2 [false, false, false, false, false, false, false] [false, false, false, false, false, false, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 2 [false, false, false, false, false, false, false] [false, false, false, false, false, false, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_385 : valid 2 [false, false, false, false, false, false, true] [false, false, false, false, false, false, true, false] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 5, 3, 5, 5, 3] 0 := by
  exact certify 2 [false, false, false, false, false, false, true] [false, false, false, false, false, false, true, false] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 5, 3, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_386 : valid 2 [false, false, false, false, false, true, false] [false, false, false, false, false, true, false, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 5, 3, 5, 3, 5] 0 := by
  exact certify 2 [false, false, false, false, false, true, false] [false, false, false, false, false, true, false, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 5, 3, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_387 : valid 2 [false, false, false, false, false, true, true] [false, false, false, false, false, true, true, false] [4, 4, 2, 5, 2, 5, 3, 3] [4, 4, 2, 6, 2, 6, 4, 4] 0 := by
  exact certify 2 [false, false, false, false, false, true, true] [false, false, false, false, false, true, true, false] [4, 4, 2, 5, 2, 5, 3, 3] [4, 4, 2, 6, 2, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_388 : valid 2 [false, false, false, false, true, false, false] [false, false, false, false, true, false, false, true] [3, 3, 5, 2, 5, 2, 4, 4] [4, 4, 6, 2, 6, 2, 4, 4] 0 := by
  exact certify 2 [false, false, false, false, true, false, false] [false, false, false, false, true, false, false, true] [3, 3, 5, 2, 5, 2, 4, 4] [4, 4, 6, 2, 6, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_389 : valid 2 [false, false, false, false, true, false, true] [false, false, false, false, true, false, true, true] [4, 2, 4, 3, 4, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 := by
  exact certify 2 [false, false, false, false, true, false, true] [false, false, false, false, true, false, true, true] [4, 2, 4, 3, 4, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_390 : valid 2 [false, false, false, false, true, true, false] [false, false, false, false, true, true, false, true] [2, 4, 4, 3, 4, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 := by
  exact certify 2 [false, false, false, false, true, true, false] [false, false, false, false, true, true, false, true] [2, 4, 4, 3, 4, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_391 : valid 2 [false, false, false, false, true, true, true] [false, false, false, false, true, true, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 2 [false, false, false, false, true, true, true] [false, false, false, false, true, true, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_392 : valid 2 [false, false, false, true, false, false, false] [false, false, false, true, false, false, false, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 5, 3, 3, 5, 5] 0 := by
  exact certify 2 [false, false, false, true, false, false, false] [false, false, false, true, false, false, false, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 5, 3, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_393 : valid 2 [false, false, false, true, false, false, true] [false, false, false, true, false, false, true, false] [4, 2, 4, 5, 2, 3, 5, 3] [4, 2, 4, 6, 2, 4, 6, 4] 0 := by
  exact certify 2 [false, false, false, true, false, false, true] [false, false, false, true, false, false, true, false] [4, 2, 4, 5, 2, 3, 5, 3] [4, 2, 4, 6, 2, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_394 : valid 2 [false, false, false, true, false, true, false] [false, false, false, true, false, true, false, false] [2, 4, 4, 5, 2, 3, 3, 5] [2, 4, 4, 6, 2, 4, 4, 6] 0 := by
  exact certify 2 [false, false, false, true, false, true, false] [false, false, false, true, false, true, false, false] [2, 4, 4, 5, 2, 3, 3, 5] [2, 4, 4, 6, 2, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_395 : valid 2 [false, false, false, true, false, true, true] [false, false, false, true, false, true, true, false] [3, 3, 3, 6, 1, 4, 4, 4] [3, 3, 3, 7, 1, 5, 5, 5] 5 := by
  exact certify 2 [false, false, false, true, false, true, true] [false, false, false, true, false, true, true, false] [3, 3, 3, 6, 1, 4, 4, 4] [3, 3, 3, 7, 1, 5, 5, 5] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_396 : valid 2 [false, false, false, true, true, false, false] [false, false, false, true, true, false, false, true] [2, 2, 6, 3, 4, 1, 5, 5] [3, 3, 7, 3, 5, 1, 5, 5] 6 := by
  exact certify 2 [false, false, false, true, true, false, false] [false, false, false, true, true, false, false, true] [2, 2, 6, 3, 4, 1, 5, 5] [3, 3, 7, 3, 5, 1, 5, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_397 : valid 2 [false, false, false, true, true, false, true] [false, false, false, true, true, false, true, true] [3, 1, 5, 4, 3, 2, 6, 4] [4, 2, 6, 4, 4, 2, 6, 4] 0 := by
  exact certify 2 [false, false, false, true, true, false, true] [false, false, false, true, true, false, true, true] [3, 1, 5, 4, 3, 2, 6, 4] [4, 2, 6, 4, 4, 2, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_398 : valid 2 [false, false, false, true, true, true, false] [false, false, false, true, true, true, false, true] [1, 3, 5, 4, 3, 2, 4, 6] [2, 4, 6, 4, 4, 2, 4, 6] 0 := by
  exact certify 2 [false, false, false, true, true, true, false] [false, false, false, true, true, true, false, true] [1, 3, 5, 4, 3, 2, 4, 6] [2, 4, 6, 4, 4, 2, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_399 : valid 2 [false, false, false, true, true, true, true] [false, false, false, true, true, true, true, true] [2, 2, 4, 5, 2, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 := by
  exact certify 2 [false, false, false, true, true, true, true] [false, false, false, true, true, true, true, true] [2, 2, 4, 5, 2, 3, 5, 5] [3, 3, 5, 5, 3, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_400 : valid 2 [false, false, true, false, false, false, false] [false, false, true, false, false, false, false, true] [3, 5, 3, 2, 5, 4, 2, 4] [4, 6, 4, 2, 6, 4, 2, 4] 0 := by
  exact certify 2 [false, false, true, false, false, false, false] [false, false, true, false, false, false, false, true] [3, 5, 3, 2, 5, 4, 2, 4] [4, 6, 4, 2, 6, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_401 : valid 2 [false, false, true, false, false, false, true] [false, false, true, false, false, false, true, true] [4, 4, 2, 3, 4, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 := by
  exact certify 2 [false, false, true, false, false, false, true] [false, false, true, false, false, false, true, true] [4, 4, 2, 3, 4, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_402 : valid 2 [false, false, true, false, false, true, false] [false, false, true, false, false, true, false, true] [2, 6, 2, 3, 4, 5, 1, 5] [3, 7, 3, 3, 5, 5, 1, 5] 7 := by
  exact certify 2 [false, false, true, false, false, true, false] [false, false, true, false, false, true, false, true] [2, 6, 2, 3, 4, 5, 1, 5] [3, 7, 3, 3, 5, 5, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_403 : valid 2 [false, false, true, false, false, true, true] [false, false, true, false, false, true, true, true] [3, 5, 1, 4, 3, 6, 2, 4] [4, 6, 2, 4, 4, 6, 2, 4] 0 := by
  exact certify 2 [false, false, true, false, false, true, true] [false, false, true, false, false, true, true, true] [3, 5, 1, 4, 3, 6, 2, 4] [4, 6, 2, 4, 4, 6, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_404 : valid 2 [false, false, true, false, true, false, false] [false, false, true, false, true, false, false, false] [2, 4, 4, 1, 6, 3, 3, 5] [2, 4, 4, 2, 6, 4, 4, 6] 0 := by
  exact certify 2 [false, false, true, false, true, false, false] [false, false, true, false, true, false, false, false] [2, 4, 4, 1, 6, 3, 3, 5] [2, 4, 4, 2, 6, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_405 : valid 2 [false, false, true, false, true, false, true] [false, false, true, false, true, false, true, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 3, 5, 5, 5, 5] 0 := by
  exact certify 2 [false, false, true, false, true, false, true] [false, false, true, false, true, false, true, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 3, 5, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_406 : valid 2 [false, false, true, false, true, true, false] [false, false, true, false, true, true, false, false] [1, 5, 3, 2, 5, 4, 2, 6] [1, 5, 3, 3, 5, 5, 3, 7] 1 := by
  exact certify 2 [false, false, true, false, true, true, false] [false, false, true, false, true, true, false, false] [1, 5, 3, 2, 5, 4, 2, 6] [1, 5, 3, 3, 5, 5, 3, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_407 : valid 2 [false, false, true, false, true, true, true] [false, false, true, false, true, true, true, false] [2, 4, 2, 3, 4, 5, 3, 5] [2, 4, 2, 4, 4, 6, 4, 6] 0 := by
  exact certify 2 [false, false, true, false, true, true, true] [false, false, true, false, true, true, true, false] [2, 4, 2, 3, 4, 5, 3, 5] [2, 4, 2, 4, 4, 6, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_408 : valid 2 [false, false, true, true, false, false, false] [false, false, true, true, false, false, false, true] [2, 4, 4, 3, 4, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 := by
  exact certify 2 [false, false, true, true, false, false, false] [false, false, true, true, false, false, false, true] [2, 4, 4, 3, 4, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_409 : valid 2 [false, false, true, true, false, false, true] [false, false, true, true, false, false, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 2 [false, false, true, true, false, false, true] [false, false, true, true, false, false, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_410 : valid 2 [false, false, true, true, false, true, false] [false, false, true, true, false, true, false, true] [1, 5, 3, 4, 3, 4, 2, 6] [2, 6, 4, 4, 4, 4, 2, 6] 0 := by
  exact certify 2 [false, false, true, true, false, true, false] [false, false, true, true, false, true, false, true] [1, 5, 3, 4, 3, 4, 2, 6] [2, 6, 4, 4, 4, 4, 2, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_411 : valid 2 [false, false, true, true, false, true, true] [false, false, true, true, false, true, true, true] [2, 4, 2, 5, 2, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 := by
  exact certify 2 [false, false, true, true, false, true, true] [false, false, true, true, false, true, true, true] [2, 4, 2, 5, 2, 5, 3, 5] [3, 5, 3, 5, 3, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_412 : valid 2 [false, false, true, true, true, false, false] [false, false, true, true, true, false, false, false] [1, 3, 5, 2, 5, 2, 4, 6] [1, 3, 5, 3, 5, 3, 5, 7] 1 := by
  exact certify 2 [false, false, true, true, true, false, false] [false, false, true, true, true, false, false, false] [1, 3, 5, 2, 5, 2, 4, 6] [1, 3, 5, 3, 5, 3, 5, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_413 : valid 2 [false, false, true, true, true, false, true] [false, false, true, true, true, false, true, false] [2, 2, 4, 3, 4, 3, 5, 5] [2, 2, 4, 4, 4, 4, 6, 6] 0 := by
  exact certify 2 [false, false, true, true, true, false, true] [false, false, true, true, true, false, true, false] [2, 2, 4, 3, 4, 3, 5, 5] [2, 2, 4, 4, 4, 4, 6, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_414 : valid 2 [false, false, true, true, true, true, false] [false, false, true, true, true, true, false, false] [0, 4, 4, 3, 4, 3, 3, 7] [0, 4, 4, 4, 4, 4, 4, 8] 1 := by
  exact certify 2 [false, false, true, true, true, true, false] [false, false, true, true, true, true, false, false] [0, 4, 4, 3, 4, 3, 3, 7] [0, 4, 4, 4, 4, 4, 4, 8] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_415 : valid 2 [false, false, true, true, true, true, true] [false, false, true, true, true, true, true, false] [1, 3, 3, 4, 3, 4, 4, 6] [1, 3, 3, 5, 3, 5, 5, 7] 1 := by
  exact certify 2 [false, false, true, true, true, true, true] [false, false, true, true, true, true, true, false] [1, 3, 3, 4, 3, 4, 4, 6] [1, 3, 3, 5, 3, 5, 5, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_416 : valid 2 [false, true, false, false, false, false, false] [false, true, false, false, false, false, false, true] [5, 3, 3, 2, 5, 4, 4, 2] [6, 4, 4, 2, 6, 4, 4, 2] 0 := by
  exact certify 2 [false, true, false, false, false, false, false] [false, true, false, false, false, false, false, true] [5, 3, 3, 2, 5, 4, 4, 2] [6, 4, 4, 2, 6, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_417 : valid 2 [false, true, false, false, false, false, true] [false, true, false, false, false, false, true, true] [6, 2, 2, 3, 4, 5, 5, 1] [7, 3, 3, 3, 5, 5, 5, 1] 8 := by
  exact certify 2 [false, true, false, false, false, false, true] [false, true, false, false, false, false, true, true] [6, 2, 2, 3, 4, 5, 5, 1] [7, 3, 3, 3, 5, 5, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_418 : valid 2 [false, true, false, false, false, true, false] [false, true, false, false, false, true, false, true] [4, 4, 2, 3, 4, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 := by
  exact certify 2 [false, true, false, false, false, true, false] [false, true, false, false, false, true, false, true] [4, 4, 2, 3, 4, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_419 : valid 2 [false, true, false, false, false, true, true] [false, true, false, false, false, true, true, true] [5, 3, 1, 4, 3, 6, 4, 2] [6, 4, 2, 4, 4, 6, 4, 2] 0 := by
  exact certify 2 [false, true, false, false, false, true, true] [false, true, false, false, false, true, true, true] [5, 3, 1, 4, 3, 6, 4, 2] [6, 4, 2, 4, 4, 6, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_420 : valid 2 [false, true, false, false, true, false, false] [false, true, false, false, true, false, false, false] [4, 2, 4, 1, 6, 3, 5, 3] [4, 2, 4, 2, 6, 4, 6, 4] 0 := by
  exact certify 2 [false, true, false, false, true, false, false] [false, true, false, false, true, false, false, false] [4, 2, 4, 1, 6, 3, 5, 3] [4, 2, 4, 2, 6, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_421 : valid 2 [false, true, false, false, true, false, true] [false, true, false, false, true, false, true, false] [5, 1, 3, 2, 5, 4, 6, 2] [5, 1, 3, 3, 5, 5, 7, 3] 2 := by
  exact certify 2 [false, true, false, false, true, false, true] [false, true, false, false, true, false, true, false] [5, 1, 3, 2, 5, 4, 6, 2] [5, 1, 3, 3, 5, 5, 7, 3] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_422 : valid 2 [false, true, false, false, true, true, false] [false, true, false, false, true, true, false, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 3, 5, 5, 5, 5] 0 := by
  exact certify 2 [false, true, false, false, true, true, false] [false, true, false, false, true, true, false, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 3, 5, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_423 : valid 2 [false, true, false, false, true, true, true] [false, true, false, false, true, true, true, false] [4, 2, 2, 3, 4, 5, 5, 3] [4, 2, 2, 4, 4, 6, 6, 4] 0 := by
  exact certify 2 [false, true, false, false, true, true, true] [false, true, false, false, true, true, true, false] [4, 2, 2, 3, 4, 5, 5, 3] [4, 2, 2, 4, 4, 6, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_424 : valid 2 [false, true, false, true, false, false, false] [false, true, false, true, false, false, false, true] [4, 2, 4, 3, 4, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 := by
  exact certify 2 [false, true, false, true, false, false, false] [false, true, false, true, false, false, false, true] [4, 2, 4, 3, 4, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_425 : valid 2 [false, true, false, true, false, false, true] [false, true, false, true, false, false, true, true] [5, 1, 3, 4, 3, 4, 6, 2] [6, 2, 4, 4, 4, 4, 6, 2] 0 := by
  exact certify 2 [false, true, false, true, false, false, true] [false, true, false, true, false, false, true, true] [5, 1, 3, 4, 3, 4, 6, 2] [6, 2, 4, 4, 4, 4, 6, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_426 : valid 2 [false, true, false, true, false, true, false] [false, true, false, true, false, true, false, true] [3, 3, 3, 4, 3, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 2 [false, true, false, true, false, true, false] [false, true, false, true, false, true, false, true] [3, 3, 3, 4, 3, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_427 : valid 2 [false, true, false, true, false, true, true] [false, true, false, true, false, true, true, true] [4, 2, 2, 5, 2, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 := by
  exact certify 2 [false, true, false, true, false, true, true] [false, true, false, true, false, true, true, true] [4, 2, 2, 5, 2, 5, 5, 3] [5, 3, 3, 5, 3, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_428 : valid 2 [false, true, false, true, true, false, false] [false, true, false, true, true, false, false, false] [3, 1, 5, 2, 5, 2, 6, 4] [3, 1, 5, 3, 5, 3, 7, 5] 2 := by
  exact certify 2 [false, true, false, true, true, false, false] [false, true, false, true, true, false, false, false] [3, 1, 5, 2, 5, 2, 6, 4] [3, 1, 5, 3, 5, 3, 7, 5] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_429 : valid 2 [false, true, false, true, true, false, true] [false, true, false, true, true, false, true, false] [4, 0, 4, 3, 4, 3, 7, 3] [4, 0, 4, 4, 4, 4, 8, 4] 2 := by
  exact certify 2 [false, true, false, true, true, false, true] [false, true, false, true, true, false, true, false] [4, 0, 4, 3, 4, 3, 7, 3] [4, 0, 4, 4, 4, 4, 8, 4] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_430 : valid 2 [false, true, false, true, true, true, false] [false, true, false, true, true, true, false, false] [2, 2, 4, 3, 4, 3, 5, 5] [2, 2, 4, 4, 4, 4, 6, 6] 0 := by
  exact certify 2 [false, true, false, true, true, true, false] [false, true, false, true, true, true, false, false] [2, 2, 4, 3, 4, 3, 5, 5] [2, 2, 4, 4, 4, 4, 6, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_431 : valid 2 [false, true, false, true, true, true, true] [false, true, false, true, true, true, true, false] [3, 1, 3, 4, 3, 4, 6, 4] [3, 1, 3, 5, 3, 5, 7, 5] 2 := by
  exact certify 2 [false, true, false, true, true, true, true] [false, true, false, true, true, true, true, false] [3, 1, 3, 4, 3, 4, 6, 4] [3, 1, 3, 5, 3, 5, 7, 5] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_432 : valid 2 [false, true, true, false, false, false, false] [false, true, true, false, false, false, false, false] [4, 4, 2, 1, 6, 5, 3, 3] [4, 4, 2, 2, 6, 6, 4, 4] 0 := by
  exact certify 2 [false, true, true, false, false, false, false] [false, true, true, false, false, false, false, false] [4, 4, 2, 1, 6, 5, 3, 3] [4, 4, 2, 2, 6, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_433 : valid 2 [false, true, true, false, false, false, true] [false, true, true, false, false, false, true, false] [5, 3, 1, 2, 5, 6, 4, 2] [5, 3, 1, 3, 5, 7, 5, 3] 3 := by
  exact certify 2 [false, true, true, false, false, false, true] [false, true, true, false, false, false, true, false] [5, 3, 1, 2, 5, 6, 4, 2] [5, 3, 1, 3, 5, 7, 5, 3] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_434 : valid 2 [false, true, true, false, false, true, false] [false, true, true, false, false, true, false, false] [3, 5, 1, 2, 5, 6, 2, 4] [3, 5, 1, 3, 5, 7, 3, 5] 3 := by
  exact certify 2 [false, true, true, false, false, true, false] [false, true, true, false, false, true, false, false] [3, 5, 1, 2, 5, 6, 2, 4] [3, 5, 1, 3, 5, 7, 3, 5] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_435 : valid 2 [false, true, true, false, false, true, true] [false, true, true, false, false, true, true, false] [4, 4, 0, 3, 4, 7, 3, 3] [4, 4, 0, 4, 4, 8, 4, 4] 3 := by
  exact certify 2 [false, true, true, false, false, true, true] [false, true, true, false, false, true, true, false] [4, 4, 0, 3, 4, 7, 3, 3] [4, 4, 0, 4, 4, 8, 4, 4] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_436 : valid 2 [false, true, true, false, true, false, false] [false, true, true, false, true, false, false, true] [3, 3, 3, 0, 7, 4, 4, 4] [4, 4, 4, 0, 8, 4, 4, 4] 4 := by
  exact certify 2 [false, true, true, false, true, false, false] [false, true, true, false, true, false, false, true] [3, 3, 3, 0, 7, 4, 4, 4] [4, 4, 4, 0, 8, 4, 4, 4] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_437 : valid 2 [false, true, true, false, true, false, true] [false, true, true, false, true, false, true, true] [4, 2, 2, 1, 6, 5, 5, 3] [5, 3, 3, 1, 7, 5, 5, 3] 4 := by
  exact certify 2 [false, true, true, false, true, false, true] [false, true, true, false, true, false, true, true] [4, 2, 2, 1, 6, 5, 5, 3] [5, 3, 3, 1, 7, 5, 5, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_438 : valid 2 [false, true, true, false, true, true, false] [false, true, true, false, true, true, false, true] [2, 4, 2, 1, 6, 5, 3, 5] [3, 5, 3, 1, 7, 5, 3, 5] 4 := by
  exact certify 2 [false, true, true, false, true, true, false] [false, true, true, false, true, true, false, true] [2, 4, 2, 1, 6, 5, 3, 5] [3, 5, 3, 1, 7, 5, 3, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_439 : valid 2 [false, true, true, false, true, true, true] [false, true, true, false, true, true, true, true] [3, 3, 1, 2, 5, 6, 4, 4] [4, 4, 2, 2, 6, 6, 4, 4] 0 := by
  exact certify 2 [false, true, true, false, true, true, true] [false, true, true, false, true, true, true, true] [3, 3, 1, 2, 5, 6, 4, 4] [4, 4, 2, 2, 6, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_440 : valid 2 [false, true, true, true, false, false, false] [false, true, true, true, false, false, false, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 3, 5, 5, 5, 5] 0 := by
  exact certify 2 [false, true, true, true, false, false, false] [false, true, true, true, false, false, false, false] [3, 3, 3, 2, 5, 4, 4, 4] [3, 3, 3, 3, 5, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_441 : valid 2 [false, true, true, true, false, false, true] [false, true, true, true, false, false, true, false] [4, 2, 2, 3, 4, 5, 5, 3] [4, 2, 2, 4, 4, 6, 6, 4] 0 := by
  exact certify 2 [false, true, true, true, false, false, true] [false, true, true, true, false, false, true, false] [4, 2, 2, 3, 4, 5, 5, 3] [4, 2, 2, 4, 4, 6, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_442 : valid 2 [false, true, true, true, false, true, false] [false, true, true, true, false, true, false, false] [2, 4, 2, 3, 4, 5, 3, 5] [2, 4, 2, 4, 4, 6, 4, 6] 0 := by
  exact certify 2 [false, true, true, true, false, true, false] [false, true, true, true, false, true, false, false] [2, 4, 2, 3, 4, 5, 3, 5] [2, 4, 2, 4, 4, 6, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_443 : valid 2 [false, true, true, true, false, true, true] [false, true, true, true, false, true, true, false] [3, 3, 1, 4, 3, 6, 4, 4] [3, 3, 1, 5, 3, 7, 5, 5] 3 := by
  exact certify 2 [false, true, true, true, false, true, true] [false, true, true, true, false, true, true, false] [3, 3, 1, 4, 3, 6, 4, 4] [3, 3, 1, 5, 3, 7, 5, 5] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_444 : valid 2 [false, true, true, true, true, false, false] [false, true, true, true, true, false, false, true] [2, 2, 4, 1, 6, 3, 5, 5] [3, 3, 5, 1, 7, 3, 5, 5] 4 := by
  exact certify 2 [false, true, true, true, true, false, false] [false, true, true, true, true, false, false, true] [2, 2, 4, 1, 6, 3, 5, 5] [3, 3, 5, 1, 7, 3, 5, 5] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_445 : valid 2 [false, true, true, true, true, false, true] [false, true, true, true, true, false, true, true] [3, 1, 3, 2, 5, 4, 6, 4] [4, 2, 4, 2, 6, 4, 6, 4] 0 := by
  exact certify 2 [false, true, true, true, true, false, true] [false, true, true, true, true, false, true, true] [3, 1, 3, 2, 5, 4, 6, 4] [4, 2, 4, 2, 6, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_446 : valid 2 [false, true, true, true, true, true, false] [false, true, true, true, true, true, false, true] [1, 3, 3, 2, 5, 4, 4, 6] [2, 4, 4, 2, 6, 4, 4, 6] 0 := by
  exact certify 2 [false, true, true, true, true, true, false] [false, true, true, true, true, true, false, true] [1, 3, 3, 2, 5, 4, 4, 6] [2, 4, 4, 2, 6, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_447 : valid 2 [false, true, true, true, true, true, true] [false, true, true, true, true, true, true, true] [2, 2, 2, 3, 4, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 := by
  exact certify 2 [false, true, true, true, true, true, true] [false, true, true, true, true, true, true, true] [2, 2, 2, 3, 4, 5, 5, 5] [3, 3, 3, 3, 5, 5, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_448 : valid 2 [true, false, false, false, false, false, false] [true, false, false, false, false, false, false, false] [5, 5, 5, 4, 3, 2, 2, 2] [5, 5, 5, 5, 3, 3, 3, 3] 0 := by
  exact certify 2 [true, false, false, false, false, false, false] [true, false, false, false, false, false, false, false] [5, 5, 5, 4, 3, 2, 2, 2] [5, 5, 5, 5, 3, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_449 : valid 2 [true, false, false, false, false, false, true] [true, false, false, false, false, false, true, false] [6, 4, 4, 5, 2, 3, 3, 1] [6, 4, 4, 6, 2, 4, 4, 2] 0 := by
  exact certify 2 [true, false, false, false, false, false, true] [true, false, false, false, false, false, true, false] [6, 4, 4, 5, 2, 3, 3, 1] [6, 4, 4, 6, 2, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_450 : valid 2 [true, false, false, false, false, true, false] [true, false, false, false, false, true, false, false] [4, 6, 4, 5, 2, 3, 1, 3] [4, 6, 4, 6, 2, 4, 2, 4] 0 := by
  exact certify 2 [true, false, false, false, false, true, false] [true, false, false, false, false, true, false, false] [4, 6, 4, 5, 2, 3, 1, 3] [4, 6, 4, 6, 2, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_451 : valid 2 [true, false, false, false, false, true, true] [true, false, false, false, false, true, true, false] [5, 5, 3, 6, 1, 4, 2, 2] [5, 5, 3, 7, 1, 5, 3, 3] 5 := by
  exact certify 2 [true, false, false, false, false, true, true] [true, false, false, false, false, true, true, false] [5, 5, 3, 6, 1, 4, 2, 2] [5, 5, 3, 7, 1, 5, 3, 3] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_452 : valid 2 [true, false, false, false, true, false, false] [true, false, false, false, true, false, false, true] [4, 4, 6, 3, 4, 1, 3, 3] [5, 5, 7, 3, 5, 1, 3, 3] 6 := by
  exact certify 2 [true, false, false, false, true, false, false] [true, false, false, false, true, false, false, true] [4, 4, 6, 3, 4, 1, 3, 3] [5, 5, 7, 3, 5, 1, 3, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_453 : valid 2 [true, false, false, false, true, false, true] [true, false, false, false, true, false, true, true] [5, 3, 5, 4, 3, 2, 4, 2] [6, 4, 6, 4, 4, 2, 4, 2] 0 := by
  exact certify 2 [true, false, false, false, true, false, true] [true, false, false, false, true, false, true, true] [5, 3, 5, 4, 3, 2, 4, 2] [6, 4, 6, 4, 4, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_454 : valid 2 [true, false, false, false, true, true, false] [true, false, false, false, true, true, false, true] [3, 5, 5, 4, 3, 2, 2, 4] [4, 6, 6, 4, 4, 2, 2, 4] 0 := by
  exact certify 2 [true, false, false, false, true, true, false] [true, false, false, false, true, true, false, true] [3, 5, 5, 4, 3, 2, 2, 4] [4, 6, 6, 4, 4, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_455 : valid 2 [true, false, false, false, true, true, true] [true, false, false, false, true, true, true, true] [4, 4, 4, 5, 2, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 := by
  exact certify 2 [true, false, false, false, true, true, true] [true, false, false, false, true, true, true, true] [4, 4, 4, 5, 2, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_456 : valid 2 [true, false, false, true, false, false, false] [true, false, false, true, false, false, false, false] [4, 4, 6, 5, 2, 1, 3, 3] [4, 4, 6, 6, 2, 2, 4, 4] 0 := by
  exact certify 2 [true, false, false, true, false, false, false] [true, false, false, true, false, false, false, false] [4, 4, 6, 5, 2, 1, 3, 3] [4, 4, 6, 6, 2, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_457 : valid 2 [true, false, false, true, false, false, true] [true, false, false, true, false, false, true, false] [5, 3, 5, 6, 1, 2, 4, 2] [5, 3, 5, 7, 1, 3, 5, 3] 5 := by
  exact certify 2 [true, false, false, true, false, false, true] [true, false, false, true, false, false, true, false] [5, 3, 5, 6, 1, 2, 4, 2] [5, 3, 5, 7, 1, 3, 5, 3] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_458 : valid 2 [true, false, false, true, false, true, false] [true, false, false, true, false, true, false, false] [3, 5, 5, 6, 1, 2, 2, 4] [3, 5, 5, 7, 1, 3, 3, 5] 5 := by
  exact certify 2 [true, false, false, true, false, true, false] [true, false, false, true, false, true, false, false] [3, 5, 5, 6, 1, 2, 2, 4] [3, 5, 5, 7, 1, 3, 3, 5] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_459 : valid 2 [true, false, false, true, false, true, true] [true, false, false, true, false, true, true, false] [4, 4, 4, 7, 0, 3, 3, 3] [4, 4, 4, 8, 0, 4, 4, 4] 5 := by
  exact certify 2 [true, false, false, true, false, true, true] [true, false, false, true, false, true, true, false] [4, 4, 4, 7, 0, 3, 3, 3] [4, 4, 4, 8, 0, 4, 4, 4] 5 rfl rfl rfl rfl rfl rfl rfl
theorem case_460 : valid 2 [true, false, false, true, true, false, false] [true, false, false, true, true, false, false, true] [3, 3, 7, 4, 3, 0, 4, 4] [4, 4, 8, 4, 4, 0, 4, 4] 6 := by
  exact certify 2 [true, false, false, true, true, false, false] [true, false, false, true, true, false, false, true] [3, 3, 7, 4, 3, 0, 4, 4] [4, 4, 8, 4, 4, 0, 4, 4] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_461 : valid 2 [true, false, false, true, true, false, true] [true, false, false, true, true, false, true, true] [4, 2, 6, 5, 2, 1, 5, 3] [5, 3, 7, 5, 3, 1, 5, 3] 6 := by
  exact certify 2 [true, false, false, true, true, false, true] [true, false, false, true, true, false, true, true] [4, 2, 6, 5, 2, 1, 5, 3] [5, 3, 7, 5, 3, 1, 5, 3] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_462 : valid 2 [true, false, false, true, true, true, false] [true, false, false, true, true, true, false, true] [2, 4, 6, 5, 2, 1, 3, 5] [3, 5, 7, 5, 3, 1, 3, 5] 6 := by
  exact certify 2 [true, false, false, true, true, true, false] [true, false, false, true, true, true, false, true] [2, 4, 6, 5, 2, 1, 3, 5] [3, 5, 7, 5, 3, 1, 3, 5] 6 rfl rfl rfl rfl rfl rfl rfl
theorem case_463 : valid 2 [true, false, false, true, true, true, true] [true, false, false, true, true, true, true, true] [3, 3, 5, 6, 1, 2, 4, 4] [4, 4, 6, 6, 2, 2, 4, 4] 0 := by
  exact certify 2 [true, false, false, true, true, true, true] [true, false, false, true, true, true, true, true] [3, 3, 5, 6, 1, 2, 4, 4] [4, 4, 6, 6, 2, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_464 : valid 2 [true, false, true, false, false, false, false] [true, false, true, false, false, false, false, true] [4, 6, 4, 3, 4, 3, 1, 3] [5, 7, 5, 3, 5, 3, 1, 3] 7 := by
  exact certify 2 [true, false, true, false, false, false, false] [true, false, true, false, false, false, false, true] [4, 6, 4, 3, 4, 3, 1, 3] [5, 7, 5, 3, 5, 3, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_465 : valid 2 [true, false, true, false, false, false, true] [true, false, true, false, false, false, true, true] [5, 5, 3, 4, 3, 4, 2, 2] [6, 6, 4, 4, 4, 4, 2, 2] 0 := by
  exact certify 2 [true, false, true, false, false, false, true] [true, false, true, false, false, false, true, true] [5, 5, 3, 4, 3, 4, 2, 2] [6, 6, 4, 4, 4, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_466 : valid 2 [true, false, true, false, false, true, false] [true, false, true, false, false, true, false, true] [3, 7, 3, 4, 3, 4, 0, 4] [4, 8, 4, 4, 4, 4, 0, 4] 7 := by
  exact certify 2 [true, false, true, false, false, true, false] [true, false, true, false, false, true, false, true] [3, 7, 3, 4, 3, 4, 0, 4] [4, 8, 4, 4, 4, 4, 0, 4] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_467 : valid 2 [true, false, true, false, false, true, true] [true, false, true, false, false, true, true, true] [4, 6, 2, 5, 2, 5, 1, 3] [5, 7, 3, 5, 3, 5, 1, 3] 7 := by
  exact certify 2 [true, false, true, false, false, true, true] [true, false, true, false, false, true, true, true] [4, 6, 2, 5, 2, 5, 1, 3] [5, 7, 3, 5, 3, 5, 1, 3] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_468 : valid 2 [true, false, true, false, true, false, false] [true, false, true, false, true, false, false, false] [3, 5, 5, 2, 5, 2, 2, 4] [3, 5, 5, 3, 5, 3, 3, 5] 0 := by
  exact certify 2 [true, false, true, false, true, false, false] [true, false, true, false, true, false, false, false] [3, 5, 5, 2, 5, 2, 2, 4] [3, 5, 5, 3, 5, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_469 : valid 2 [true, false, true, false, true, false, true] [true, false, true, false, true, false, true, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 2 [true, false, true, false, true, false, true] [true, false, true, false, true, false, true, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_470 : valid 2 [true, false, true, false, true, true, false] [true, false, true, false, true, true, false, false] [2, 6, 4, 3, 4, 3, 1, 5] [2, 6, 4, 4, 4, 4, 2, 6] 0 := by
  exact certify 2 [true, false, true, false, true, true, false] [true, false, true, false, true, true, false, false] [2, 6, 4, 3, 4, 3, 1, 5] [2, 6, 4, 4, 4, 4, 2, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_471 : valid 2 [true, false, true, false, true, true, true] [true, false, true, false, true, true, true, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 5, 3, 5, 3, 5] 0 := by
  exact certify 2 [true, false, true, false, true, true, true] [true, false, true, false, true, true, true, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 5, 3, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_472 : valid 2 [true, false, true, true, false, false, false] [true, false, true, true, false, false, false, true] [3, 5, 5, 4, 3, 2, 2, 4] [4, 6, 6, 4, 4, 2, 2, 4] 0 := by
  exact certify 2 [true, false, true, true, false, false, false] [true, false, true, true, false, false, false, true] [3, 5, 5, 4, 3, 2, 2, 4] [4, 6, 6, 4, 4, 2, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_473 : valid 2 [true, false, true, true, false, false, true] [true, false, true, true, false, false, true, true] [4, 4, 4, 5, 2, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 := by
  exact certify 2 [true, false, true, true, false, false, true] [true, false, true, true, false, false, true, true] [4, 4, 4, 5, 2, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_474 : valid 2 [true, false, true, true, false, true, false] [true, false, true, true, false, true, false, true] [2, 6, 4, 5, 2, 3, 1, 5] [3, 7, 5, 5, 3, 3, 1, 5] 7 := by
  exact certify 2 [true, false, true, true, false, true, false] [true, false, true, true, false, true, false, true] [2, 6, 4, 5, 2, 3, 1, 5] [3, 7, 5, 5, 3, 3, 1, 5] 7 rfl rfl rfl rfl rfl rfl rfl
theorem case_475 : valid 2 [true, false, true, true, false, true, true] [true, false, true, true, false, true, true, true] [3, 5, 3, 6, 1, 4, 2, 4] [4, 6, 4, 6, 2, 4, 2, 4] 0 := by
  exact certify 2 [true, false, true, true, false, true, true] [true, false, true, true, false, true, true, true] [3, 5, 3, 6, 1, 4, 2, 4] [4, 6, 4, 6, 2, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_476 : valid 2 [true, false, true, true, true, false, false] [true, false, true, true, true, false, false, false] [2, 4, 6, 3, 4, 1, 3, 5] [2, 4, 6, 4, 4, 2, 4, 6] 0 := by
  exact certify 2 [true, false, true, true, true, false, false] [true, false, true, true, true, false, false, false] [2, 4, 6, 3, 4, 1, 3, 5] [2, 4, 6, 4, 4, 2, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_477 : valid 2 [true, false, true, true, true, false, true] [true, false, true, true, true, false, true, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 5, 3, 3, 5, 5] 0 := by
  exact certify 2 [true, false, true, true, true, false, true] [true, false, true, true, true, false, true, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 5, 3, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_478 : valid 2 [true, false, true, true, true, true, false] [true, false, true, true, true, true, false, false] [1, 5, 5, 4, 3, 2, 2, 6] [1, 5, 5, 5, 3, 3, 3, 7] 1 := by
  exact certify 2 [true, false, true, true, true, true, false] [true, false, true, true, true, true, false, false] [1, 5, 5, 4, 3, 2, 2, 6] [1, 5, 5, 5, 3, 3, 3, 7] 1 rfl rfl rfl rfl rfl rfl rfl
theorem case_479 : valid 2 [true, false, true, true, true, true, true] [true, false, true, true, true, true, true, false] [2, 4, 4, 5, 2, 3, 3, 5] [2, 4, 4, 6, 2, 4, 4, 6] 0 := by
  exact certify 2 [true, false, true, true, true, true, true] [true, false, true, true, true, true, true, false] [2, 4, 4, 5, 2, 3, 3, 5] [2, 4, 4, 6, 2, 4, 4, 6] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_480 : valid 2 [true, true, false, false, false, false, false] [true, true, false, false, false, false, false, true] [6, 4, 4, 3, 4, 3, 3, 1] [7, 5, 5, 3, 5, 3, 3, 1] 8 := by
  exact certify 2 [true, true, false, false, false, false, false] [true, true, false, false, false, false, false, true] [6, 4, 4, 3, 4, 3, 3, 1] [7, 5, 5, 3, 5, 3, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_481 : valid 2 [true, true, false, false, false, false, true] [true, true, false, false, false, false, true, true] [7, 3, 3, 4, 3, 4, 4, 0] [8, 4, 4, 4, 4, 4, 4, 0] 8 := by
  exact certify 2 [true, true, false, false, false, false, true] [true, true, false, false, false, false, true, true] [7, 3, 3, 4, 3, 4, 4, 0] [8, 4, 4, 4, 4, 4, 4, 0] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_482 : valid 2 [true, true, false, false, false, true, false] [true, true, false, false, false, true, false, true] [5, 5, 3, 4, 3, 4, 2, 2] [6, 6, 4, 4, 4, 4, 2, 2] 0 := by
  exact certify 2 [true, true, false, false, false, true, false] [true, true, false, false, false, true, false, true] [5, 5, 3, 4, 3, 4, 2, 2] [6, 6, 4, 4, 4, 4, 2, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_483 : valid 2 [true, true, false, false, false, true, true] [true, true, false, false, false, true, true, true] [6, 4, 2, 5, 2, 5, 3, 1] [7, 5, 3, 5, 3, 5, 3, 1] 8 := by
  exact certify 2 [true, true, false, false, false, true, true] [true, true, false, false, false, true, true, true] [6, 4, 2, 5, 2, 5, 3, 1] [7, 5, 3, 5, 3, 5, 3, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_484 : valid 2 [true, true, false, false, true, false, false] [true, true, false, false, true, false, false, false] [5, 3, 5, 2, 5, 2, 4, 2] [5, 3, 5, 3, 5, 3, 5, 3] 0 := by
  exact certify 2 [true, true, false, false, true, false, false] [true, true, false, false, true, false, false, false] [5, 3, 5, 2, 5, 2, 4, 2] [5, 3, 5, 3, 5, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_485 : valid 2 [true, true, false, false, true, false, true] [true, true, false, false, true, false, true, false] [6, 2, 4, 3, 4, 3, 5, 1] [6, 2, 4, 4, 4, 4, 6, 2] 0 := by
  exact certify 2 [true, true, false, false, true, false, true] [true, true, false, false, true, false, true, false] [6, 2, 4, 3, 4, 3, 5, 1] [6, 2, 4, 4, 4, 4, 6, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_486 : valid 2 [true, true, false, false, true, true, false] [true, true, false, false, true, true, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 2 [true, true, false, false, true, true, false] [true, true, false, false, true, true, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_487 : valid 2 [true, true, false, false, true, true, true] [true, true, false, false, true, true, true, false] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 5, 3, 5, 5, 3] 0 := by
  exact certify 2 [true, true, false, false, true, true, true] [true, true, false, false, true, true, true, false] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 5, 3, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_488 : valid 2 [true, true, false, true, false, false, false] [true, true, false, true, false, false, false, true] [5, 3, 5, 4, 3, 2, 4, 2] [6, 4, 6, 4, 4, 2, 4, 2] 0 := by
  exact certify 2 [true, true, false, true, false, false, false] [true, true, false, true, false, false, false, true] [5, 3, 5, 4, 3, 2, 4, 2] [6, 4, 6, 4, 4, 2, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_489 : valid 2 [true, true, false, true, false, false, true] [true, true, false, true, false, false, true, true] [6, 2, 4, 5, 2, 3, 5, 1] [7, 3, 5, 5, 3, 3, 5, 1] 8 := by
  exact certify 2 [true, true, false, true, false, false, true] [true, true, false, true, false, false, true, true] [6, 2, 4, 5, 2, 3, 5, 1] [7, 3, 5, 5, 3, 3, 5, 1] 8 rfl rfl rfl rfl rfl rfl rfl
theorem case_490 : valid 2 [true, true, false, true, false, true, false] [true, true, false, true, false, true, false, true] [4, 4, 4, 5, 2, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 := by
  exact certify 2 [true, true, false, true, false, true, false] [true, true, false, true, false, true, false, true] [4, 4, 4, 5, 2, 3, 3, 3] [5, 5, 5, 5, 3, 3, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_491 : valid 2 [true, true, false, true, false, true, true] [true, true, false, true, false, true, true, true] [5, 3, 3, 6, 1, 4, 4, 2] [6, 4, 4, 6, 2, 4, 4, 2] 0 := by
  exact certify 2 [true, true, false, true, false, true, true] [true, true, false, true, false, true, true, true] [5, 3, 3, 6, 1, 4, 4, 2] [6, 4, 4, 6, 2, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_492 : valid 2 [true, true, false, true, true, false, false] [true, true, false, true, true, false, false, false] [4, 2, 6, 3, 4, 1, 5, 3] [4, 2, 6, 4, 4, 2, 6, 4] 0 := by
  exact certify 2 [true, true, false, true, true, false, false] [true, true, false, true, true, false, false, false] [4, 2, 6, 3, 4, 1, 5, 3] [4, 2, 6, 4, 4, 2, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_493 : valid 2 [true, true, false, true, true, false, true] [true, true, false, true, true, false, true, false] [5, 1, 5, 4, 3, 2, 6, 2] [5, 1, 5, 5, 3, 3, 7, 3] 2 := by
  exact certify 2 [true, true, false, true, true, false, true] [true, true, false, true, true, false, true, false] [5, 1, 5, 4, 3, 2, 6, 2] [5, 1, 5, 5, 3, 3, 7, 3] 2 rfl rfl rfl rfl rfl rfl rfl
theorem case_494 : valid 2 [true, true, false, true, true, true, false] [true, true, false, true, true, true, false, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 5, 3, 3, 5, 5] 0 := by
  exact certify 2 [true, true, false, true, true, true, false] [true, true, false, true, true, true, false, false] [3, 3, 5, 4, 3, 2, 4, 4] [3, 3, 5, 5, 3, 3, 5, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_495 : valid 2 [true, true, false, true, true, true, true] [true, true, false, true, true, true, true, false] [4, 2, 4, 5, 2, 3, 5, 3] [4, 2, 4, 6, 2, 4, 6, 4] 0 := by
  exact certify 2 [true, true, false, true, true, true, true] [true, true, false, true, true, true, true, false] [4, 2, 4, 5, 2, 3, 5, 3] [4, 2, 4, 6, 2, 4, 6, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_496 : valid 2 [true, true, true, false, false, false, false] [true, true, true, false, false, false, false, false] [5, 5, 3, 2, 5, 4, 2, 2] [5, 5, 3, 3, 5, 5, 3, 3] 0 := by
  exact certify 2 [true, true, true, false, false, false, false] [true, true, true, false, false, false, false, false] [5, 5, 3, 2, 5, 4, 2, 2] [5, 5, 3, 3, 5, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_497 : valid 2 [true, true, true, false, false, false, true] [true, true, true, false, false, false, true, false] [6, 4, 2, 3, 4, 5, 3, 1] [6, 4, 2, 4, 4, 6, 4, 2] 0 := by
  exact certify 2 [true, true, true, false, false, false, true] [true, true, true, false, false, false, true, false] [6, 4, 2, 3, 4, 5, 3, 1] [6, 4, 2, 4, 4, 6, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_498 : valid 2 [true, true, true, false, false, true, false] [true, true, true, false, false, true, false, false] [4, 6, 2, 3, 4, 5, 1, 3] [4, 6, 2, 4, 4, 6, 2, 4] 0 := by
  exact certify 2 [true, true, true, false, false, true, false] [true, true, true, false, false, true, false, false] [4, 6, 2, 3, 4, 5, 1, 3] [4, 6, 2, 4, 4, 6, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_499 : valid 2 [true, true, true, false, false, true, true] [true, true, true, false, false, true, true, false] [5, 5, 1, 4, 3, 6, 2, 2] [5, 5, 1, 5, 3, 7, 3, 3] 3 := by
  exact certify 2 [true, true, true, false, false, true, true] [true, true, true, false, false, true, true, false] [5, 5, 1, 4, 3, 6, 2, 2] [5, 5, 1, 5, 3, 7, 3, 3] 3 rfl rfl rfl rfl rfl rfl rfl
theorem case_500 : valid 2 [true, true, true, false, true, false, false] [true, true, true, false, true, false, false, true] [4, 4, 4, 1, 6, 3, 3, 3] [5, 5, 5, 1, 7, 3, 3, 3] 4 := by
  exact certify 2 [true, true, true, false, true, false, false] [true, true, true, false, true, false, false, true] [4, 4, 4, 1, 6, 3, 3, 3] [5, 5, 5, 1, 7, 3, 3, 3] 4 rfl rfl rfl rfl rfl rfl rfl
theorem case_501 : valid 2 [true, true, true, false, true, false, true] [true, true, true, false, true, false, true, true] [5, 3, 3, 2, 5, 4, 4, 2] [6, 4, 4, 2, 6, 4, 4, 2] 0 := by
  exact certify 2 [true, true, true, false, true, false, true] [true, true, true, false, true, false, true, true] [5, 3, 3, 2, 5, 4, 4, 2] [6, 4, 4, 2, 6, 4, 4, 2] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_502 : valid 2 [true, true, true, false, true, true, false] [true, true, true, false, true, true, false, true] [3, 5, 3, 2, 5, 4, 2, 4] [4, 6, 4, 2, 6, 4, 2, 4] 0 := by
  exact certify 2 [true, true, true, false, true, true, false] [true, true, true, false, true, true, false, true] [3, 5, 3, 2, 5, 4, 2, 4] [4, 6, 4, 2, 6, 4, 2, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_503 : valid 2 [true, true, true, false, true, true, true] [true, true, true, false, true, true, true, true] [4, 4, 2, 3, 4, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 := by
  exact certify 2 [true, true, true, false, true, true, true] [true, true, true, false, true, true, true, true] [4, 4, 2, 3, 4, 5, 3, 3] [5, 5, 3, 3, 5, 5, 3, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_504 : valid 2 [true, true, true, true, false, false, false] [true, true, true, true, false, false, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 2 [true, true, true, true, false, false, false] [true, true, true, true, false, false, false, false] [4, 4, 4, 3, 4, 3, 3, 3] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_505 : valid 2 [true, true, true, true, false, false, true] [true, true, true, true, false, false, true, false] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 5, 3, 5, 5, 3] 0 := by
  exact certify 2 [true, true, true, true, false, false, true] [true, true, true, true, false, false, true, false] [5, 3, 3, 4, 3, 4, 4, 2] [5, 3, 3, 5, 3, 5, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_506 : valid 2 [true, true, true, true, false, true, false] [true, true, true, true, false, true, false, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 5, 3, 5, 3, 5] 0 := by
  exact certify 2 [true, true, true, true, false, true, false] [true, true, true, true, false, true, false, false] [3, 5, 3, 4, 3, 4, 2, 4] [3, 5, 3, 5, 3, 5, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_507 : valid 2 [true, true, true, true, false, true, true] [true, true, true, true, false, true, true, false] [4, 4, 2, 5, 2, 5, 3, 3] [4, 4, 2, 6, 2, 6, 4, 4] 0 := by
  exact certify 2 [true, true, true, true, false, true, true] [true, true, true, true, false, true, true, false] [4, 4, 2, 5, 2, 5, 3, 3] [4, 4, 2, 6, 2, 6, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_508 : valid 2 [true, true, true, true, true, false, false] [true, true, true, true, true, false, false, true] [3, 3, 5, 2, 5, 2, 4, 4] [4, 4, 6, 2, 6, 2, 4, 4] 0 := by
  exact certify 2 [true, true, true, true, true, false, false] [true, true, true, true, true, false, false, true] [3, 3, 5, 2, 5, 2, 4, 4] [4, 4, 6, 2, 6, 2, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_509 : valid 2 [true, true, true, true, true, false, true] [true, true, true, true, true, false, true, true] [4, 2, 4, 3, 4, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 := by
  exact certify 2 [true, true, true, true, true, false, true] [true, true, true, true, true, false, true, true] [4, 2, 4, 3, 4, 3, 5, 3] [5, 3, 5, 3, 5, 3, 5, 3] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_510 : valid 2 [true, true, true, true, true, true, false] [true, true, true, true, true, true, false, true] [2, 4, 4, 3, 4, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 := by
  exact certify 2 [true, true, true, true, true, true, false] [true, true, true, true, true, true, false, true] [2, 4, 4, 3, 4, 3, 3, 5] [3, 5, 5, 3, 5, 3, 3, 5] 0 rfl rfl rfl rfl rfl rfl rfl
theorem case_511 : valid 2 [true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 := by
  exact certify 2 [true, true, true, true, true, true, true] [true, true, true, true, true, true, true, true] [3, 3, 3, 4, 3, 4, 4, 4] [4, 4, 4, 4, 4, 4, 4, 4] 0 rfl rfl rfl rfl rfl rfl rfl
