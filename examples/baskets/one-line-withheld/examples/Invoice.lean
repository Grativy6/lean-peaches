import Withheld
open RunNames LineItems Shortest Withheld
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def given0 (i b : Nat) : Bool := ([[false, true, false, false], [false, false, true, false], [false, false, false, true], [false, false, false, false]][i]?.getD [])[b]?.getD false
def diff0 : Menu := Public zero given0
theorem claim_0 : Whole 4 4 diff0 := by
  refine ⟨3,by unfold ltN;decide,?_⟩
  intro b h; change b<4 at h
  iterate 4
    cases b
    case zero => rfl
    rename_i b
  omega

def diff1 : Menu := Peak 4 zero given0
def view1 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0
def reply1 (a : Nat) : Nat := [3, 0, 1, 2][a]?.getD 0
def slot1 (a : Nat) : Nat := [1, 2, 3, 0][a]?.getD 0
theorem exhibit_1 : both (deny (Whole 4 4 diff1)) (both (Exposes 4 4 4 diff1 view1)
    (allN (fun a => implies (ltN a 4)
      (both (ltN (view1 a) 4) (both (ltN (reply1 a) 4)
        (allN (fun b => implies (ltN b 4)
          (eqB (diff1 (reply1 a) (view1 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 4 4 diff1 view1 := by
    intro x hx; change x<4 at hx
    refine ⟨slot1 x,?_⟩
    iterate 4
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<4 at ha
    iterate 4
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<4 at hb
        iterate 4
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega
def pool1_2 : Pool := After diff1 Start 1
def pool1_6 : Pool := After diff1 pool1_2 2
def pool1_14 : Pool := After diff1 pool1_6 3
private theorem lower1_14 : Safe 4 4 0 diff1 pool1_14 := by
  apply (base_law 4 4 diff1 pool1_14).mpr
  exact ⟨3,by unfold ltN;decide,rfl⟩
private theorem lower1_6 : Safe 4 4 1 diff1 pool1_6 := by
  apply (choice_law 4 4 0 diff1 pool1_6).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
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
  case zero => exact lower1_14
  rename_i x
  omega
private theorem lower1_2 : Safe 4 4 2 diff1 pool1_2 := by
  apply (choice_law 4 4 1 diff1 pool1_2).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower1_6
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower1_0 : Safe 4 4 3 diff1 Start := by
  apply (choice_law 4 4 2 diff1 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower1_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_1 : Minimum 4 4 4 diff1 view1 := by
  exact (positive_law 4 4 3 diff1 view1).mpr ⟨exhibit_1.2.1,lower1_0⟩
theorem report_0 : both (MayMatch 4 4 zero given0) (allN (fun r => iffP (Possible 4 4 zero given0 r) (both (ltN zero r) (leN r 4)))) := by
  constructor
  · exact (match_law _ _ _ _).mpr claim_0
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 4 4 zero given0 (show 0<4 by decide) (show 0<4 by decide)
    have e : u=4 := unique_law _ _ _ _ _ _ _ opt claim_1
    subst u;exact span

def given1 (i b : Nat) : Bool := ([[false, true, false, false], [false, false, true, false], [false, false, false, true]][i]?.getD [])[b]?.getD false
def diff2 : Menu := Public zero given1
def view2 (a : Nat) : Nat := [1, 2, 3][a]?.getD 0
def reply2 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot2 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_2 : both (deny (Whole 4 3 diff2)) (both (Exposes 4 3 3 diff2 view2)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view2 a) 4) (both (ltN (reply2 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff2 (reply2 a) (view2 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 3 diff2 view2 := by
    intro x hx; change x<3 at hx
    refine ⟨slot2 x,?_⟩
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
def pool2_2 : Pool := After diff2 Start 1
def pool2_6 : Pool := After diff2 pool2_2 2
private theorem lower2_6 : Safe 4 3 0 diff2 pool2_6 := by
  apply (base_law 4 3 diff2 pool2_6).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower2_2 : Safe 4 3 1 diff2 pool2_2 := by
  apply (choice_law 4 3 0 diff2 pool2_2).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower2_6
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower2_0 : Safe 4 3 2 diff2 Start := by
  apply (choice_law 4 3 1 diff2 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower2_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_2 : Minimum 4 3 3 diff2 view2 := by
  exact (positive_law 4 3 2 diff2 view2).mpr ⟨exhibit_2.2.1,lower2_0⟩

def diff3 : Menu := Peak 4 zero given1
def view3 (a : Nat) : Nat := [1, 2, 3][a]?.getD 0
def reply3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_3 : both (deny (Whole 4 3 diff3)) (both (Exposes 4 3 3 diff3 view3)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view3 a) 4) (both (ltN (reply3 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 3 diff3 view3 := by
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
def pool3_2 : Pool := After diff3 Start 1
def pool3_6 : Pool := After diff3 pool3_2 2
private theorem lower3_6 : Safe 4 3 0 diff3 pool3_6 := by
  apply (base_law 4 3 diff3 pool3_6).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower3_2 : Safe 4 3 1 diff3 pool3_2 := by
  apply (choice_law 4 3 0 diff3 pool3_2).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower3_6
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower3_0 : Safe 4 3 2 diff3 Start := by
  apply (choice_law 4 3 1 diff3 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower3_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_3 : Minimum 4 3 3 diff3 view3 := by
  exact (positive_law 4 3 2 diff3 view3).mpr ⟨exhibit_3.2.1,lower3_0⟩
theorem report_1 : both (deny (MayMatch 4 3 zero given1)) (allN (fun r => iffP (Possible 4 3 zero given1 r) (both (ltN zero r) (leN r 3)))) := by
  constructor
  · intro h
    have b := (match_law _ _ _ _).mp h
    exact (find_law _ _ _).mpr ⟨3,view2,claim_2⟩ b
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 4 3 zero given1 (show 0<4 by decide) (show 0<3 by decide)
    have e : u=3 := unique_law _ _ _ _ _ _ _ opt claim_3
    subst u;exact span

def given2 (i b : Nat) : Bool := ([[false, true, true, false], [false, true, false, true], [false, false, true, true]][i]?.getD [])[b]?.getD false
def diff4 : Menu := Public zero given2
def view4 (a : Nat) : Nat := [1, 2][a]?.getD 0
def reply4 (a : Nat) : Nat := [1, 2][a]?.getD 0
def slot4 (a : Nat) : Nat := [0, 0, 1][a]?.getD 0
theorem exhibit_4 : both (deny (Whole 4 3 diff4)) (both (Exposes 4 3 2 diff4 view4)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view4 a) 4) (both (ltN (reply4 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff4 (reply4 a) (view4 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 2 diff4 view4 := by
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
def pool4_2 : Pool := After diff4 Start 1
def pool4_4 : Pool := After diff4 Start 2
private theorem lower4_4 : Safe 4 3 0 diff4 pool4_4 := by
  apply (base_law 4 3 diff4 pool4_4).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower4_2 : Safe 4 3 0 diff4 pool4_2 := by
  apply (base_law 4 3 diff4 pool4_2).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower4_0 : Safe 4 3 1 diff4 Start := by
  apply (choice_law 4 3 0 diff4 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower4_2
  rename_i x
  cases x
  case zero => exact lower4_4
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_4 : Minimum 4 3 2 diff4 view4 := by
  exact (positive_law 4 3 1 diff4 view4).mpr ⟨exhibit_4.2.1,lower4_0⟩

def diff5 : Menu := Peak 4 zero given2
def view5 (a : Nat) : Nat := [1, 2][a]?.getD 0
def reply5 (a : Nat) : Nat := [1, 2][a]?.getD 0
def slot5 (a : Nat) : Nat := [0, 0, 1][a]?.getD 0
theorem exhibit_5 : both (deny (Whole 4 3 diff5)) (both (Exposes 4 3 2 diff5 view5)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view5 a) 4) (both (ltN (reply5 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff5 (reply5 a) (view5 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 2 diff5 view5 := by
    intro x hx; change x<3 at hx
    refine ⟨slot5 x,?_⟩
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
def pool5_2 : Pool := After diff5 Start 1
def pool5_4 : Pool := After diff5 Start 2
private theorem lower5_4 : Safe 4 3 0 diff5 pool5_4 := by
  apply (base_law 4 3 diff5 pool5_4).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower5_2 : Safe 4 3 0 diff5 pool5_2 := by
  apply (base_law 4 3 diff5 pool5_2).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower5_0 : Safe 4 3 1 diff5 Start := by
  apply (choice_law 4 3 0 diff5 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower5_2
  rename_i x
  cases x
  case zero => exact lower5_4
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_5 : Minimum 4 3 2 diff5 view5 := by
  exact (positive_law 4 3 1 diff5 view5).mpr ⟨exhibit_5.2.1,lower5_0⟩
theorem report_2 : both (deny (MayMatch 4 3 zero given2)) (allN (fun r => iffP (Possible 4 3 zero given2 r) (both (ltN zero r) (leN r 2)))) := by
  constructor
  · intro h
    have b := (match_law _ _ _ _).mp h
    exact (find_law _ _ _).mpr ⟨2,view4,claim_4⟩ b
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 4 3 zero given2 (show 0<4 by decide) (show 0<3 by decide)
    have e : u=2 := unique_law _ _ _ _ _ _ _ opt claim_5
    subst u;exact span

def given3 (i b : Nat) : Bool := ([[false, true, true, false], [false, true, false, true]][i]?.getD [])[b]?.getD false
def diff6 : Menu := Public zero given3
def view6 (a : Nat) : Nat := [1][a]?.getD 0
def reply6 (a : Nat) : Nat := [0][a]?.getD 0
def slot6 (a : Nat) : Nat := [0, 0][a]?.getD 0
theorem exhibit_6 : both (deny (Whole 4 2 diff6)) (both (Exposes 4 2 1 diff6 view6)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view6 a) 4) (both (ltN (reply6 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff6 (reply6 a) (view6 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 2 1 diff6 view6 := by
    intro x hx; change x<2 at hx
    refine ⟨slot6 x,?_⟩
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
private theorem lower6_0 : Safe 4 2 0 diff6 Start := by
  apply (base_law 4 2 diff6 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_6 : Minimum 4 2 1 diff6 view6 := by
  exact (positive_law 4 2 0 diff6 view6).mpr ⟨exhibit_6.2.1,lower6_0⟩

def diff7 : Menu := Peak 4 zero given3
def view7 (a : Nat) : Nat := [1][a]?.getD 0
def reply7 (a : Nat) : Nat := [0][a]?.getD 0
def slot7 (a : Nat) : Nat := [0, 0][a]?.getD 0
theorem exhibit_7 : both (deny (Whole 4 2 diff7)) (both (Exposes 4 2 1 diff7 view7)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view7 a) 4) (both (ltN (reply7 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff7 (reply7 a) (view7 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 2 1 diff7 view7 := by
    intro x hx; change x<2 at hx
    refine ⟨slot7 x,?_⟩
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
private theorem lower7_0 : Safe 4 2 0 diff7 Start := by
  apply (base_law 4 2 diff7 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_7 : Minimum 4 2 1 diff7 view7 := by
  exact (positive_law 4 2 0 diff7 view7).mpr ⟨exhibit_7.2.1,lower7_0⟩
theorem report_3 : both (deny (MayMatch 4 2 zero given3)) (allN (fun r => iffP (Possible 4 2 zero given3 r) (both (ltN zero r) (leN r 1)))) := by
  constructor
  · intro h
    have b := (match_law _ _ _ _).mp h
    exact (find_law _ _ _).mpr ⟨1,view6,claim_6⟩ b
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 4 2 zero given3 (show 0<4 by decide) (show 0<2 by decide)
    have e : u=1 := unique_law _ _ _ _ _ _ _ opt claim_7
    subst u;exact span

def given4 (i b : Nat) : Bool := ([[false, true]][i]?.getD [])[b]?.getD false
def diff8 : Menu := Public zero given4
def view8 (a : Nat) : Nat := [1][a]?.getD 0
def reply8 (a : Nat) : Nat := [0][a]?.getD 0
def slot8 (a : Nat) : Nat := [0][a]?.getD 0
theorem exhibit_8 : both (deny (Whole 2 1 diff8)) (both (Exposes 2 1 1 diff8 view8)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view8 a) 2) (both (ltN (reply8 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff8 (reply8 a) (view8 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 1 1 diff8 view8 := by
    intro x hx; change x<1 at hx
    refine ⟨slot8 x,?_⟩
    iterate 1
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
private theorem lower8_0 : Safe 2 1 0 diff8 Start := by
  apply (base_law 2 1 diff8 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_8 : Minimum 2 1 1 diff8 view8 := by
  exact (positive_law 2 1 0 diff8 view8).mpr ⟨exhibit_8.2.1,lower8_0⟩

def diff9 : Menu := Peak 2 zero given4
def view9 (a : Nat) : Nat := [1][a]?.getD 0
def reply9 (a : Nat) : Nat := [0][a]?.getD 0
def slot9 (a : Nat) : Nat := [0][a]?.getD 0
theorem exhibit_9 : both (deny (Whole 2 1 diff9)) (both (Exposes 2 1 1 diff9 view9)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view9 a) 2) (both (ltN (reply9 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff9 (reply9 a) (view9 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 1 1 diff9 view9 := by
    intro x hx; change x<1 at hx
    refine ⟨slot9 x,?_⟩
    iterate 1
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
private theorem lower9_0 : Safe 2 1 0 diff9 Start := by
  apply (base_law 2 1 diff9 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_9 : Minimum 2 1 1 diff9 view9 := by
  exact (positive_law 2 1 0 diff9 view9).mpr ⟨exhibit_9.2.1,lower9_0⟩
theorem report_4 : both (deny (MayMatch 2 1 zero given4)) (allN (fun r => iffP (Possible 2 1 zero given4 r) (both (ltN zero r) (leN r 1)))) := by
  constructor
  · intro h
    have b := (match_law _ _ _ _).mp h
    exact (find_law _ _ _).mpr ⟨1,view8,claim_8⟩ b
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 2 1 zero given4 (show 0<2 by decide) (show 0<1 by decide)
    have e : u=1 := unique_law _ _ _ _ _ _ _ opt claim_9
    subst u;exact span

def given5 (i b : Nat) : Bool := ([[false]][i]?.getD [])[b]?.getD false
def diff10 : Menu := Public zero given5
theorem claim_10 : Whole 1 1 diff10 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<1 at h
  iterate 1
    cases b
    case zero => rfl
    rename_i b
  omega

def diff11 : Menu := Peak 1 zero given5
def view11 (a : Nat) : Nat := [0][a]?.getD 0
def reply11 (a : Nat) : Nat := [0][a]?.getD 0
def slot11 (a : Nat) : Nat := [0][a]?.getD 0
theorem exhibit_11 : both (deny (Whole 1 1 diff11)) (both (Exposes 1 1 1 diff11 view11)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view11 a) 1) (both (ltN (reply11 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff11 (reply11 a) (view11 b)) (sameN a b))))))))) := by
  have fail : Exposes 1 1 1 diff11 view11 := by
    intro x hx; change x<1 at hx
    refine ⟨slot11 x,?_⟩
    iterate 1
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
private theorem lower11_0 : Safe 1 1 0 diff11 Start := by
  apply (base_law 1 1 diff11 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_11 : Minimum 1 1 1 diff11 view11 := by
  exact (positive_law 1 1 0 diff11 view11).mpr ⟨exhibit_11.2.1,lower11_0⟩
theorem report_5 : both (MayMatch 1 1 zero given5) (allN (fun r => iffP (Possible 1 1 zero given5 r) (both (ltN zero r) (leN r 1)))) := by
  constructor
  · exact (match_law _ _ _ _).mpr claim_10
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 1 1 zero given5 (show 0<1 by decide) (show 0<1 by decide)
    have e : u=1 := unique_law _ _ _ _ _ _ _ opt claim_11
    subst u;exact span

def given6 (i b : Nat) : Bool := ([[false], [false], [false]][i]?.getD [])[b]?.getD false
def diff12 : Menu := Public zero given6
theorem claim_12 : Whole 1 3 diff12 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<1 at h
  iterate 1
    cases b
    case zero => rfl
    rename_i b
  omega

def diff13 : Menu := Peak 1 zero given6
def view13 (a : Nat) : Nat := [0][a]?.getD 0
def reply13 (a : Nat) : Nat := [0][a]?.getD 0
def slot13 (a : Nat) : Nat := [0, 0, 0][a]?.getD 0
theorem exhibit_13 : both (deny (Whole 1 3 diff13)) (both (Exposes 1 3 1 diff13 view13)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view13 a) 1) (both (ltN (reply13 a) 3)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff13 (reply13 a) (view13 b)) (sameN a b))))))))) := by
  have fail : Exposes 1 3 1 diff13 view13 := by
    intro x hx; change x<3 at hx
    refine ⟨slot13 x,?_⟩
    iterate 3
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
private theorem lower13_0 : Safe 1 3 0 diff13 Start := by
  apply (base_law 1 3 diff13 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_13 : Minimum 1 3 1 diff13 view13 := by
  exact (positive_law 1 3 0 diff13 view13).mpr ⟨exhibit_13.2.1,lower13_0⟩
theorem report_6 : both (MayMatch 1 3 zero given6) (allN (fun r => iffP (Possible 1 3 zero given6 r) (both (ltN zero r) (leN r 1)))) := by
  constructor
  · exact (match_law _ _ _ _).mpr claim_12
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 1 3 zero given6 (show 0<1 by decide) (show 0<3 by decide)
    have e : u=1 := unique_law _ _ _ _ _ _ _ opt claim_13
    subst u;exact span

def given7 (i b : Nat) : Bool := ([[false, false], [false, true]][i]?.getD [])[b]?.getD false
def diff14 : Menu := Public zero given7
theorem claim_14 : Whole 2 2 diff14 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<2 at h
  iterate 2
    cases b
    case zero => rfl
    rename_i b
  omega

def diff15 : Menu := Peak 2 zero given7
def view15 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply15 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot15 (a : Nat) : Nat := [0, 1][a]?.getD 0
theorem exhibit_15 : both (deny (Whole 2 2 diff15)) (both (Exposes 2 2 2 diff15 view15)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view15 a) 2) (both (ltN (reply15 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff15 (reply15 a) (view15 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 2 2 diff15 view15 := by
    intro x hx; change x<2 at hx
    refine ⟨slot15 x,?_⟩
    iterate 2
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
def pool15_1 : Pool := After diff15 Start 0
private theorem lower15_1 : Safe 2 2 0 diff15 pool15_1 := by
  apply (base_law 2 2 diff15 pool15_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower15_0 : Safe 2 2 1 diff15 Start := by
  apply (choice_law 2 2 0 diff15 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<2 at hx
  cases x
  case zero => exact lower15_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_15 : Minimum 2 2 2 diff15 view15 := by
  exact (positive_law 2 2 1 diff15 view15).mpr ⟨exhibit_15.2.1,lower15_0⟩
theorem report_7 : both (MayMatch 2 2 zero given7) (allN (fun r => iffP (Possible 2 2 zero given7 r) (both (ltN zero r) (leN r 2)))) := by
  constructor
  · exact (match_law _ _ _ _).mpr claim_14
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 2 2 zero given7 (show 0<2 by decide) (show 0<2 by decide)
    have e : u=2 := unique_law _ _ _ _ _ _ _ opt claim_15
    subst u;exact span

def given8 (i b : Nat) : Bool := ([[false, true, false, true, true], [false, false, false, false, false], [false, true, true, false, true]][i]?.getD [])[b]?.getD false
def diff16 : Menu := Public zero given8
theorem claim_16 : Whole 5 3 diff16 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff17 : Menu := Peak 5 zero given8
def view17 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply17 (a : Nat) : Nat := [1, 0][a]?.getD 0
def slot17 (a : Nat) : Nat := [1, 0, 1][a]?.getD 0
theorem exhibit_17 : both (deny (Whole 5 3 diff17)) (both (Exposes 5 3 2 diff17 view17)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view17 a) 5) (both (ltN (reply17 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff17 (reply17 a) (view17 b)) (sameN a b))))))))) := by
  have fail : Exposes 5 3 2 diff17 view17 := by
    intro x hx; change x<3 at hx
    refine ⟨slot17 x,?_⟩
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
def pool17_2 : Pool := After diff17 Start 1
def pool17_8 : Pool := After diff17 Start 3
def pool17_16 : Pool := After diff17 Start 4
private theorem lower17_16 : Safe 5 3 0 diff17 pool17_16 := by
  apply (base_law 5 3 diff17 pool17_16).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower17_8 : Safe 5 3 0 diff17 pool17_8 := by
  apply (base_law 5 3 diff17 pool17_8).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower17_2 : Safe 5 3 0 diff17 pool17_2 := by
  apply (base_law 5 3 diff17 pool17_2).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower17_0 : Safe 5 3 1 diff17 Start := by
  apply (choice_law 5 3 0 diff17 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<5 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower17_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower17_8
  rename_i x
  cases x
  case zero => exact lower17_16
  rename_i x
  omega
theorem claim_17 : Minimum 5 3 2 diff17 view17 := by
  exact (positive_law 5 3 1 diff17 view17).mpr ⟨exhibit_17.2.1,lower17_0⟩
theorem report_8 : both (MayMatch 5 3 zero given8) (allN (fun r => iffP (Possible 5 3 zero given8 r) (both (ltN zero r) (leN r 2)))) := by
  constructor
  · exact (match_law _ _ _ _).mpr claim_16
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 5 3 zero given8 (show 0<5 by decide) (show 0<3 by decide)
    have e : u=2 := unique_law _ _ _ _ _ _ _ opt claim_17
    subst u;exact span

def given9 (i b : Nat) : Bool := ([[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]][i]?.getD [])[b]?.getD false
def diff18 : Menu := Public zero given9
theorem claim_18 : Whole 17 17 diff18 := by
  refine ⟨16,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff19 : Menu := Peak 17 zero given9
def view19 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def reply19 (a : Nat) : Nat := [16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15][a]?.getD 0
def slot19 (a : Nat) : Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0][a]?.getD 0
theorem exhibit_19 : both (deny (Whole 17 17 diff19)) (both (Exposes 17 17 17 diff19 view19)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view19 a) 17) (both (ltN (reply19 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff19 (reply19 a) (view19 b)) (sameN a b))))))))) := by
  have fail : Exposes 17 17 17 diff19 view19 := by
    intro x hx; change x<17 at hx
    refine ⟨slot19 x,?_⟩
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
def pool19_2 : Pool := After diff19 Start 1
def pool19_6 : Pool := After diff19 pool19_2 2
def pool19_14 : Pool := After diff19 pool19_6 3
def pool19_30 : Pool := After diff19 pool19_14 4
def pool19_62 : Pool := After diff19 pool19_30 5
def pool19_126 : Pool := After diff19 pool19_62 6
def pool19_254 : Pool := After diff19 pool19_126 7
def pool19_510 : Pool := After diff19 pool19_254 8
def pool19_1022 : Pool := After diff19 pool19_510 9
def pool19_2046 : Pool := After diff19 pool19_1022 10
def pool19_4094 : Pool := After diff19 pool19_2046 11
def pool19_8190 : Pool := After diff19 pool19_4094 12
def pool19_16382 : Pool := After diff19 pool19_8190 13
def pool19_32766 : Pool := After diff19 pool19_16382 14
def pool19_65534 : Pool := After diff19 pool19_32766 15
def pool19_131070 : Pool := After diff19 pool19_65534 16
private theorem lower19_131070 : Safe 17 17 0 diff19 pool19_131070 := by
  apply (base_law 17 17 diff19 pool19_131070).mpr
  exact ⟨16,by unfold ltN;decide,rfl⟩
private theorem lower19_65534 : Safe 17 17 1 diff19 pool19_65534 := by
  apply (choice_law 17 17 0 diff19 pool19_65534).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_131070
  rename_i x
  omega
private theorem lower19_32766 : Safe 17 17 2 diff19 pool19_32766 := by
  apply (choice_law 17 17 1 diff19 pool19_32766).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_65534
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower19_16382 : Safe 17 17 3 diff19 pool19_16382 := by
  apply (choice_law 17 17 2 diff19 pool19_16382).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_32766
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower19_8190 : Safe 17 17 4 diff19 pool19_8190 := by
  apply (choice_law 17 17 3 diff19 pool19_8190).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_16382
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
private theorem lower19_4094 : Safe 17 17 5 diff19 pool19_4094 := by
  apply (choice_law 17 17 4 diff19 pool19_4094).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_8190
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
private theorem lower19_2046 : Safe 17 17 6 diff19 pool19_2046 := by
  apply (choice_law 17 17 5 diff19 pool19_2046).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_4094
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
private theorem lower19_1022 : Safe 17 17 7 diff19 pool19_1022 := by
  apply (choice_law 17 17 6 diff19 pool19_1022).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_2046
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
private theorem lower19_510 : Safe 17 17 8 diff19 pool19_510 := by
  apply (choice_law 17 17 7 diff19 pool19_510).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_1022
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
private theorem lower19_254 : Safe 17 17 9 diff19 pool19_254 := by
  apply (choice_law 17 17 8 diff19 pool19_254).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_510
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
private theorem lower19_126 : Safe 17 17 10 diff19 pool19_126 := by
  apply (choice_law 17 17 9 diff19 pool19_126).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_254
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
private theorem lower19_62 : Safe 17 17 11 diff19 pool19_62 := by
  apply (choice_law 17 17 10 diff19 pool19_62).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_126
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
private theorem lower19_30 : Safe 17 17 12 diff19 pool19_30 := by
  apply (choice_law 17 17 11 diff19 pool19_30).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_62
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
private theorem lower19_14 : Safe 17 17 13 diff19 pool19_14 := by
  apply (choice_law 17 17 12 diff19 pool19_14).mpr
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
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_30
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
private theorem lower19_6 : Safe 17 17 14 diff19 pool19_6 := by
  apply (choice_law 17 17 13 diff19 pool19_6).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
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
  case zero => exact lower19_14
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
private theorem lower19_2 : Safe 17 17 15 diff19 pool19_2 := by
  apply (choice_law 17 17 14 diff19 pool19_2).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_6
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
private theorem lower19_0 : Safe 17 17 16 diff19 Start := by
  apply (choice_law 17 17 15 diff19 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower19_2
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
theorem claim_19 : Minimum 17 17 17 diff19 view19 := by
  exact (positive_law 17 17 16 diff19 view19).mpr ⟨exhibit_19.2.1,lower19_0⟩
theorem report_9 : both (MayMatch 17 17 zero given9) (allN (fun r => iffP (Possible 17 17 zero given9 r) (both (ltN zero r) (leN r 17)))) := by
  constructor
  · exact (match_law _ _ _ _).mpr claim_18
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 17 17 zero given9 (show 0<17 by decide) (show 0<17 by decide)
    have e : u=17 := unique_law _ _ _ _ _ _ _ opt claim_19
    subst u;exact span
