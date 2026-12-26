import LineItems
open RunNames LineItems

def diff0 (i b : Nat) : Bool := ([[true, false, false, false], [false, true, false, false], [false, false, true, false]][i]?.getD [])[b]?.getD false
def view0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def reply0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem claim_0 : both (deny (Whole 4 3 diff0)) (both (Exposes 4 3 3 diff0 view0)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view0 a) 4) (both (ltN (reply0 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 3 diff0 view0 := by
    intro x hx; change x<3 at hx
    refine ⟨slot0 x,?_⟩
    iterate 3
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<3 at ha
    iterate 3
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<3 at hb
        iterate 3
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega

def diff1 (i b : Nat) : Bool := ([[true, false, false, false], [false, false, false, false], [false, false, true, false]][i]?.getD [])[b]?.getD false
theorem claim_1 : Whole 4 3 diff1 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<4 at h
  iterate 4
    cases b
    case zero => rfl
    rename_i b
  omega

def diff2 (i b : Nat) : Bool := ([[true, true, false], [true, false, true]][i]?.getD [])[b]?.getD false
def view2 (a : Nat) : Nat := [0][a]?.getD 0
def reply2 (a : Nat) : Nat := [0][a]?.getD 0
def slot2 (a : Nat) : Nat := [0, 0][a]?.getD 0
theorem claim_2 : both (deny (Whole 3 2 diff2)) (both (Exposes 3 2 1 diff2 view2)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view2 a) 3) (both (ltN (reply2 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff2 (reply2 a) (view2 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 2 1 diff2 view2 := by
    intro x hx; change x<2 at hx
    refine ⟨slot2 x,?_⟩
    iterate 2
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<1 at ha
    iterate 1
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<1 at hb
        iterate 1
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega

def diff3 (i b : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[b]?.getD false
def view3 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply3 (a : Nat) : Nat := [1, 2][a]?.getD 0
def slot3 (a : Nat) : Nat := [0, 0, 1][a]?.getD 0
theorem claim_3 : both (deny (Whole 3 3 diff3)) (both (Exposes 3 3 2 diff3 view3)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view3 a) 3) (both (ltN (reply3 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 3 2 diff3 view3 := by
    intro x hx; change x<3 at hx
    refine ⟨slot3 x,?_⟩
    iterate 3
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<2 at ha
    iterate 2
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<2 at hb
        iterate 2
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega

def diff4 (i b : Nat) : Bool := ([[true, true, false, false], [false, false, true, false], [false, false, false, true]][i]?.getD [])[b]?.getD false
def view4 (a : Nat) : Nat := [0, 2, 3][a]?.getD 0
def reply4 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot4 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem claim_4 : both (deny (Whole 4 3 diff4)) (both (Exposes 4 3 3 diff4 view4)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view4 a) 4) (both (ltN (reply4 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff4 (reply4 a) (view4 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 3 diff4 view4 := by
    intro x hx; change x<3 at hx
    refine ⟨slot4 x,?_⟩
    iterate 3
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<3 at ha
    iterate 3
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<3 at hb
        iterate 3
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega

def diff5 (i b : Nat) : Bool := ([][i]?.getD [])[b]?.getD false
def view5 (a : Nat) : Nat := [][a]?.getD 0
def reply5 (a : Nat) : Nat := [][a]?.getD 0
def slot5 (a : Nat) : Nat := [][a]?.getD 0
theorem claim_5 : both (deny (Whole 0 0 diff5)) (both (Exposes 0 0 0 diff5 view5)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view5 a) 0) (both (ltN (reply5 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff5 (reply5 a) (view5 b)) (sameN a b))))))))) := by
  have fail : Exposes 0 0 0 diff5 view5 := by
    intro x hx; change x<0 at hx
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<0 at ha
    omega

def diff6 (i b : Nat) : Bool := ([[]][i]?.getD [])[b]?.getD false
theorem claim_6 : Whole 0 1 diff6 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<0 at h
  omega

def diff7 (i b : Nat) : Bool := ([][i]?.getD [])[b]?.getD false
def view7 (a : Nat) : Nat := [][a]?.getD 0
def reply7 (a : Nat) : Nat := [][a]?.getD 0
def slot7 (a : Nat) : Nat := [][a]?.getD 0
theorem claim_7 : both (deny (Whole 3 0 diff7)) (both (Exposes 3 0 0 diff7 view7)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view7 a) 3) (both (ltN (reply7 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff7 (reply7 a) (view7 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 0 0 diff7 view7 := by
    intro x hx; change x<0 at hx
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<0 at ha
    omega

def diff8 (i b : Nat) : Bool := ([[false, false], [false, false]][i]?.getD [])[b]?.getD false
theorem claim_8 : Whole 2 2 diff8 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<2 at h
  iterate 2
    cases b
    case zero => rfl
    rename_i b
  omega

def diff9 (i b : Nat) : Bool := ([[true, true], [true, true]][i]?.getD [])[b]?.getD false
def view9 (a : Nat) : Nat := [0][a]?.getD 0
def reply9 (a : Nat) : Nat := [0][a]?.getD 0
def slot9 (a : Nat) : Nat := [0, 0][a]?.getD 0
theorem claim_9 : both (deny (Whole 2 2 diff9)) (both (Exposes 2 2 1 diff9 view9)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view9 a) 2) (both (ltN (reply9 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff9 (reply9 a) (view9 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 2 1 diff9 view9 := by
    intro x hx; change x<2 at hx
    refine ⟨slot9 x,?_⟩
    iterate 2
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<1 at ha
    iterate 1
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<1 at hb
        iterate 1
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega

def diff10 (i b : Nat) : Bool := ([[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]][i]?.getD [])[b]?.getD false
def view10 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def reply10 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def slot10 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
theorem claim_10 : both (deny (Whole 17 17 diff10)) (both (Exposes 17 17 17 diff10 view10)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view10 a) 17) (both (ltN (reply10 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff10 (reply10 a) (view10 b)) (sameN a b))))))))) := by
  have fail : Exposes 17 17 17 diff10 view10 := by
    intro x hx; change x<17 at hx
    refine ⟨slot10 x,?_⟩
    iterate 17
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<17 at ha
    iterate 17
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<17 at hb
        iterate 17
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega
