import Shortest
open RunNames LineItems Shortest
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def diff0 (i b : Nat) : Bool := ([[true, false, false, false], [false, true, false, false], [false, false, true, false]][i]?.getD [])[b]?.getD false
def view0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def reply0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_0 : both (deny (Whole 4 3 diff0)) (both (Exposes 4 3 3 diff0 view0)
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
def pool0_1 : Pool := After diff0 Start 0
def pool0_3 : Pool := After diff0 pool0_1 1
private theorem lower0_3 : Safe 4 3 0 diff0 pool0_3 := by
  apply (base_law 4 3 diff0 pool0_3).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower0_1 : Safe 4 3 1 diff0 pool0_1 := by
  apply (choice_law 4 3 0 diff0 pool0_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower0_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower0_0 : Safe 4 3 2 diff0 Start := by
  apply (choice_law 4 3 1 diff0 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact lower0_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_0 : Minimum 4 3 3 diff0 view0 := by
  exact (positive_law 4 3 2 diff0 view0).mpr ⟨exhibit_0.2.1,lower0_0⟩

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
theorem exhibit_2 : both (deny (Whole 3 2 diff2)) (both (Exposes 3 2 1 diff2 view2)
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
private theorem lower2_0 : Safe 3 2 0 diff2 Start := by
  apply (base_law 3 2 diff2 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_2 : Minimum 3 2 1 diff2 view2 := by
  exact (positive_law 3 2 0 diff2 view2).mpr ⟨exhibit_2.2.1,lower2_0⟩

def diff3 (i b : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[b]?.getD false
def view3 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply3 (a : Nat) : Nat := [1, 2][a]?.getD 0
def slot3 (a : Nat) : Nat := [0, 0, 1][a]?.getD 0
theorem exhibit_3 : both (deny (Whole 3 3 diff3)) (both (Exposes 3 3 2 diff3 view3)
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
def pool3_1 : Pool := After diff3 Start 0
def pool3_2 : Pool := After diff3 Start 1
private theorem lower3_2 : Safe 3 3 0 diff3 pool3_2 := by
  apply (base_law 3 3 diff3 pool3_2).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower3_1 : Safe 3 3 0 diff3 pool3_1 := by
  apply (base_law 3 3 diff3 pool3_1).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower3_0 : Safe 3 3 1 diff3 Start := by
  apply (choice_law 3 3 0 diff3 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower3_1
  rename_i x
  cases x
  case zero => exact lower3_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_3 : Minimum 3 3 2 diff3 view3 := by
  exact (positive_law 3 3 1 diff3 view3).mpr ⟨exhibit_3.2.1,lower3_0⟩

def diff4 (i b : Nat) : Bool := ([[true, true, false, false], [false, false, true, false], [false, false, false, true]][i]?.getD [])[b]?.getD false
def view4 (a : Nat) : Nat := [0, 2, 3][a]?.getD 0
def reply4 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot4 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_4 : both (deny (Whole 4 3 diff4)) (both (Exposes 4 3 3 diff4 view4)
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
def pool4_1 : Pool := After diff4 Start 0
def pool4_2 : Pool := After diff4 Start 1
def pool4_5 : Pool := After diff4 pool4_1 2
def pool4_6 : Pool := After diff4 pool4_2 2
private theorem lower4_6 : Safe 4 3 0 diff4 pool4_6 := by
  apply (base_law 4 3 diff4 pool4_6).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower4_5 : Safe 4 3 0 diff4 pool4_5 := by
  apply (base_law 4 3 diff4 pool4_5).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower4_2 : Safe 4 3 1 diff4 pool4_2 := by
  apply (choice_law 4 3 0 diff4 pool4_2).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower4_6
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower4_1 : Safe 4 3 1 diff4 pool4_1 := by
  apply (choice_law 4 3 0 diff4 pool4_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower4_5
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower4_0 : Safe 4 3 2 diff4 Start := by
  apply (choice_law 4 3 1 diff4 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact lower4_1
  rename_i x
  cases x
  case zero => exact lower4_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_4 : Minimum 4 3 3 diff4 view4 := by
  exact (positive_law 4 3 2 diff4 view4).mpr ⟨exhibit_4.2.1,lower4_0⟩

def diff5 (i b : Nat) : Bool := ([][i]?.getD [])[b]?.getD false
def view5 (a : Nat) : Nat := [][a]?.getD 0
def reply5 (a : Nat) : Nat := [][a]?.getD 0
def slot5 (a : Nat) : Nat := [][a]?.getD 0
theorem exhibit_5 : both (deny (Whole 0 0 diff5)) (both (Exposes 0 0 0 diff5 view5)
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
theorem claim_5 : Minimum 0 0 0 diff5 view5 := by
  exact (empty_law 0 0 diff5 view5).mpr rfl

def diff6 (i b : Nat) : Bool := ([[]][i]?.getD [])[b]?.getD false
theorem claim_6 : Whole 0 1 diff6 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<0 at h
  omega

def diff7 (i b : Nat) : Bool := ([][i]?.getD [])[b]?.getD false
def view7 (a : Nat) : Nat := [][a]?.getD 0
def reply7 (a : Nat) : Nat := [][a]?.getD 0
def slot7 (a : Nat) : Nat := [][a]?.getD 0
theorem exhibit_7 : both (deny (Whole 3 0 diff7)) (both (Exposes 3 0 0 diff7 view7)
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
theorem claim_7 : Minimum 3 0 0 diff7 view7 := by
  exact (empty_law 3 0 diff7 view7).mpr rfl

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
theorem exhibit_9 : both (deny (Whole 2 2 diff9)) (both (Exposes 2 2 1 diff9 view9)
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
private theorem lower9_0 : Safe 2 2 0 diff9 Start := by
  apply (base_law 2 2 diff9 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_9 : Minimum 2 2 1 diff9 view9 := by
  exact (positive_law 2 2 0 diff9 view9).mpr ⟨exhibit_9.2.1,lower9_0⟩

def diff10 (i b : Nat) : Bool := ([[true, true, false], [false, true, false], [true, false, false], [false, false, true]][i]?.getD [])[b]?.getD false
def view10 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def reply10 (a : Nat) : Nat := [2, 1, 3][a]?.getD 0
def slot10 (a : Nat) : Nat := [0, 1, 0, 2][a]?.getD 0
theorem exhibit_10 : both (deny (Whole 3 4 diff10)) (both (Exposes 3 4 3 diff10 view10)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view10 a) 3) (both (ltN (reply10 a) 4)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff10 (reply10 a) (view10 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 4 3 diff10 view10 := by
    intro x hx; change x<4 at hx
    refine ⟨slot10 x,?_⟩
    iterate 4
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
def pool10_1 : Pool := After diff10 Start 0
def pool10_2 : Pool := After diff10 Start 1
def pool10_3 : Pool := After diff10 pool10_2 0
private theorem lower10_3 : Safe 3 4 0 diff10 pool10_3 := by
  apply (base_law 3 4 diff10 pool10_3).mpr
  exact ⟨3,by unfold ltN;decide,rfl⟩
private theorem lower10_2 : Safe 3 4 1 diff10 pool10_2 := by
  apply (choice_law 3 4 0 diff10 pool10_2).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower10_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower10_1 : Safe 3 4 1 diff10 pool10_1 := by
  apply (choice_law 3 4 0 diff10 pool10_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero =>
    refine change_pool ?_ lower10_3
    intro b hb
    iterate 4
      cases b
      case zero => rfl
      rename_i b
    omega
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower10_0 : Safe 3 4 2 diff10 Start := by
  apply (choice_law 3 4 1 diff10 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower10_1
  rename_i x
  cases x
  case zero => exact lower10_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_10 : Minimum 3 4 3 diff10 view10 := by
  exact (positive_law 3 4 2 diff10 view10).mpr ⟨exhibit_10.2.1,lower10_0⟩

def diff11 (i b : Nat) : Bool := ([[true, true, false, false], [false, true, true, false], [false, false, true, true], [true, false, false, true]][i]?.getD [])[b]?.getD false
def view11 (a : Nat) : Nat := [0, 2][a]?.getD 0
def reply11 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot11 (a : Nat) : Nat := [0, 1, 1, 0][a]?.getD 0
theorem exhibit_11 : both (deny (Whole 4 4 diff11)) (both (Exposes 4 4 2 diff11 view11)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view11 a) 4) (both (ltN (reply11 a) 4)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff11 (reply11 a) (view11 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 4 2 diff11 view11 := by
    intro x hx; change x<4 at hx
    refine ⟨slot11 x,?_⟩
    iterate 4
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
def pool11_1 : Pool := After diff11 Start 0
def pool11_2 : Pool := After diff11 Start 1
private theorem lower11_2 : Safe 4 4 0 diff11 pool11_2 := by
  apply (base_law 4 4 diff11 pool11_2).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower11_1 : Safe 4 4 0 diff11 pool11_1 := by
  apply (base_law 4 4 diff11 pool11_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower11_0 : Safe 4 4 1 diff11 Start := by
  apply (choice_law 4 4 0 diff11 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact lower11_1
  rename_i x
  cases x
  case zero => exact lower11_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_11 : Minimum 4 4 2 diff11 view11 := by
  exact (positive_law 4 4 1 diff11 view11).mpr ⟨exhibit_11.2.1,lower11_0⟩

def diff12 (i b : Nat) : Bool := ([[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]][i]?.getD [])[b]?.getD false
def view12 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def reply12 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def slot12 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
theorem exhibit_12 : both (deny (Whole 17 17 diff12)) (both (Exposes 17 17 17 diff12 view12)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view12 a) 17) (both (ltN (reply12 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff12 (reply12 a) (view12 b)) (sameN a b))))))))) := by
  have fail : Exposes 17 17 17 diff12 view12 := by
    intro x hx; change x<17 at hx
    refine ⟨slot12 x,?_⟩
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
def pool12_1 : Pool := After diff12 Start 0
def pool12_3 : Pool := After diff12 pool12_1 1
def pool12_7 : Pool := After diff12 pool12_3 2
def pool12_15 : Pool := After diff12 pool12_7 3
def pool12_31 : Pool := After diff12 pool12_15 4
def pool12_63 : Pool := After diff12 pool12_31 5
def pool12_127 : Pool := After diff12 pool12_63 6
def pool12_255 : Pool := After diff12 pool12_127 7
def pool12_511 : Pool := After diff12 pool12_255 8
def pool12_1023 : Pool := After diff12 pool12_511 9
def pool12_2047 : Pool := After diff12 pool12_1023 10
def pool12_4095 : Pool := After diff12 pool12_2047 11
def pool12_8191 : Pool := After diff12 pool12_4095 12
def pool12_16383 : Pool := After diff12 pool12_8191 13
def pool12_32767 : Pool := After diff12 pool12_16383 14
def pool12_65535 : Pool := After diff12 pool12_32767 15
private theorem lower12_65535 : Safe 17 17 0 diff12 pool12_65535 := by
  apply (base_law 17 17 diff12 pool12_65535).mpr
  exact ⟨16,by unfold ltN;decide,rfl⟩
private theorem lower12_32767 : Safe 17 17 1 diff12 pool12_32767 := by
  apply (choice_law 17 17 0 diff12 pool12_32767).mpr
  refine ⟨15,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_65535
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_16383 : Safe 17 17 2 diff12 pool12_16383 := by
  apply (choice_law 17 17 1 diff12 pool12_16383).mpr
  refine ⟨14,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_32767
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_8191 : Safe 17 17 3 diff12 pool12_8191 := by
  apply (choice_law 17 17 2 diff12 pool12_8191).mpr
  refine ⟨13,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_16383
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_4095 : Safe 17 17 4 diff12 pool12_4095 := by
  apply (choice_law 17 17 3 diff12 pool12_4095).mpr
  refine ⟨12,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_8191
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_2047 : Safe 17 17 5 diff12 pool12_2047 := by
  apply (choice_law 17 17 4 diff12 pool12_2047).mpr
  refine ⟨11,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_4095
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_1023 : Safe 17 17 6 diff12 pool12_1023 := by
  apply (choice_law 17 17 5 diff12 pool12_1023).mpr
  refine ⟨10,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_2047
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_511 : Safe 17 17 7 diff12 pool12_511 := by
  apply (choice_law 17 17 6 diff12 pool12_511).mpr
  refine ⟨9,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_1023
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_255 : Safe 17 17 8 diff12 pool12_255 := by
  apply (choice_law 17 17 7 diff12 pool12_255).mpr
  refine ⟨8,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_511
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_127 : Safe 17 17 9 diff12 pool12_127 := by
  apply (choice_law 17 17 8 diff12 pool12_127).mpr
  refine ⟨7,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_255
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_63 : Safe 17 17 10 diff12 pool12_63 := by
  apply (choice_law 17 17 9 diff12 pool12_63).mpr
  refine ⟨6,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_127
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_31 : Safe 17 17 11 diff12 pool12_31 := by
  apply (choice_law 17 17 10 diff12 pool12_31).mpr
  refine ⟨5,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_63
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_15 : Safe 17 17 12 diff12 pool12_15 := by
  apply (choice_law 17 17 11 diff12 pool12_15).mpr
  refine ⟨4,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_31
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_7 : Safe 17 17 13 diff12 pool12_7 := by
  apply (choice_law 17 17 12 diff12 pool12_7).mpr
  refine ⟨3,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_15
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_3 : Safe 17 17 14 diff12 pool12_3 := by
  apply (choice_law 17 17 13 diff12 pool12_3).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_7
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_1 : Safe 17 17 15 diff12 pool12_1 := by
  apply (choice_law 17 17 14 diff12 pool12_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower12_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower12_0 : Safe 17 17 16 diff12 Start := by
  apply (choice_law 17 17 15 diff12 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact lower12_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_12 : Minimum 17 17 17 diff12 view12 := by
  exact (positive_law 17 17 16 diff12 view12).mpr ⟨exhibit_12.2.1,lower12_0⟩
