import FirstReview
open RunNames LineItems Shortest Withheld Redactions KeepQuotes FirstReview
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def raw0 (i b : Nat) : Bool := ([[true, false], [false, true], [false, false], [false, false]][i]?.getD [])[b]?.getD false
def groups0 (a : Nat) : Nat := [0, 0, 1, 0][a]?.getD 0
def kept0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0

def raw1 (i b : Nat) : Bool := ([[true, false], [false, true], [false, false], [false, false]][i]?.getD [])[b]?.getD false
def groups1 (a : Nat) : Nat := [0, 0, 0, 0][a]?.getD 0
def kept1 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0

def raw2 (i b : Nat) : Bool := ([[true, false], [false, true], [false, false], [false, false]][i]?.getD [])[b]?.getD false
def groups2 (a : Nat) : Nat := [0, 0, 1, 0][a]?.getD 0
def kept2 (a : Nat) : Nat := [0, 1][a]?.getD 0

def raw3 (i b : Nat) : Bool := ([[true, false], [false, true], [false, false]][i]?.getD [])[b]?.getD false
def groups3 (a : Nat) : Nat := [0, 0, 0][a]?.getD 0
def kept3 (a : Nat) : Nat := [1, 0][a]?.getD 0

def raw4 (i b : Nat) : Bool := ([][i]?.getD [])[b]?.getD false
def groups4 (a : Nat) : Nat := [][a]?.getD 0
def kept4 (a : Nat) : Nat := [][a]?.getD 0

def raw5 (i b : Nat) : Bool := ([[]][i]?.getD [])[b]?.getD false
def groups5 (a : Nat) : Nat := [0][a]?.getD 0
def kept5 (a : Nat) : Nat := [][a]?.getD 0

def raw6 (i b : Nat) : Bool := ([[], []][i]?.getD [])[b]?.getD false
def groups6 (a : Nat) : Nat := [1, 0][a]?.getD 0
def kept6 (a : Nat) : Nat := [0][a]?.getD 0

def raw7 (i b : Nat) : Bool := ([[true], [false], [true]][i]?.getD [])[b]?.getD false
def groups7 (a : Nat) : Nat := [3, 3, 3][a]?.getD 0
def kept7 (a : Nat) : Nat := [1][a]?.getD 0

def raw8 (i b : Nat) : Bool := ([[true, true, false, false], [false, true, true, false], [false, false, true, true], [true, false, false, true], [false, false, false, false]][i]?.getD [])[b]?.getD false
def groups8 (a : Nat) : Nat := [0, 0, 0, 0, 0][a]?.getD 0
def kept8 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0

def raw9 (i b : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true], [false, false, false]][i]?.getD [])[b]?.getD false
def groups9 (a : Nat) : Nat := [0, 0, 0, 0][a]?.getD 0
def kept9 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0

def raw10 (i b : Nat) : Bool := ([[true, true, false, false], [true, false, true, false], [false, true, true, false], [false, false, false, true], [false, false, false, false]][i]?.getD [])[b]?.getD false
def groups10 (a : Nat) : Nat := [0, 0, 0, 0, 0][a]?.getD 0
def kept10 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0

def raw11 (i b : Nat) : Bool := ([[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]][i]?.getD [])[b]?.getD false
def groups11 (a : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0][a]?.getD 0
def kept11 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0

def diff0 : Menu := Delta 2 raw0 groups0 kept0 0
theorem claim_0 : Whole 3 3 diff0 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff1 : Menu := Delta 2 raw0 groups0 kept0 1
theorem claim_1 : Whole 3 3 diff1 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff2 : Menu := Delta 2 raw0 groups0 kept0 2
theorem claim_2 : Whole 3 3 diff2 := by
  refine ⟨2,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff3 : Menu := Delta 2 raw0 groups0 kept0 3
def view3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def reply3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_3 : both (deny (Whole 3 3 diff3)) (both (Exposes 3 3 3 diff3 view3)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view3 a) 3) (both (ltN (reply3 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 3 3 diff3 view3 := by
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
def pool3_1 : Pool := After diff3 Start 0
def pool3_3 : Pool := After diff3 pool3_1 1
private theorem lower3_3 : Safe 3 3 0 diff3 pool3_3 := by
  apply (base_law 3 3 diff3 pool3_3).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower3_1 : Safe 3 3 1 diff3 pool3_1 := by
  apply (choice_law 3 3 0 diff3 pool3_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower3_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower3_0 : Safe 3 3 2 diff3 Start := by
  apply (choice_law 3 3 1 diff3 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower3_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_3 : Minimum 3 3 3 diff3 view3 := by
  exact (positive_law 3 3 2 diff3 view3).mpr ⟨exhibit_3.2.1,lower3_0⟩

def diff4 : Menu := Delta 2 raw1 groups1 kept1 0
theorem claim_4 : Whole 3 3 diff4 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff5 : Menu := Delta 2 raw1 groups1 kept1 1
theorem claim_5 : Whole 3 3 diff5 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff6 : Menu := Delta 2 raw1 groups1 kept1 2
theorem claim_6 : Whole 3 3 diff6 := by
  refine ⟨2,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff7 : Menu := Delta 2 raw1 groups1 kept1 3
theorem claim_7 : Whole 3 3 diff7 := by
  refine ⟨2,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff8 : Menu := Delta 2 raw2 groups2 kept2 0
theorem claim_8 : Whole 3 2 diff8 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff9 : Menu := Delta 2 raw2 groups2 kept2 1
theorem claim_9 : Whole 3 2 diff9 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff10 : Menu := Delta 2 raw2 groups2 kept2 2
def view10 (a : Nat) : Nat := [2][a]?.getD 0
def reply10 (a : Nat) : Nat := [0][a]?.getD 0
def slot10 (a : Nat) : Nat := [0, 0][a]?.getD 0
theorem exhibit_10 : both (deny (Whole 3 2 diff10)) (both (Exposes 3 2 1 diff10 view10)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view10 a) 3) (both (ltN (reply10 a) 2)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff10 (reply10 a) (view10 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 2 1 diff10 view10 := by
    intro x hx; change x<2 at hx
    refine ⟨slot10 x,?_⟩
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
private theorem lower10_0 : Safe 3 2 0 diff10 Start := by
  apply (base_law 3 2 diff10 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_10 : Minimum 3 2 1 diff10 view10 := by
  exact (positive_law 3 2 0 diff10 view10).mpr ⟨exhibit_10.2.1,lower10_0⟩

def diff11 : Menu := Delta 2 raw2 groups2 kept2 3
def view11 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply11 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot11 (a : Nat) : Nat := [0, 1][a]?.getD 0
theorem exhibit_11 : both (deny (Whole 3 2 diff11)) (both (Exposes 3 2 2 diff11 view11)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view11 a) 3) (both (ltN (reply11 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff11 (reply11 a) (view11 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 2 2 diff11 view11 := by
    intro x hx; change x<2 at hx
    refine ⟨slot11 x,?_⟩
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
def pool11_1 : Pool := After diff11 Start 0
private theorem lower11_1 : Safe 3 2 0 diff11 pool11_1 := by
  apply (base_law 3 2 diff11 pool11_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower11_0 : Safe 3 2 1 diff11 Start := by
  apply (choice_law 3 2 0 diff11 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower11_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_11 : Minimum 3 2 2 diff11 view11 := by
  exact (positive_law 3 2 1 diff11 view11).mpr ⟨exhibit_11.2.1,lower11_0⟩

def diff12 : Menu := Delta 2 raw3 groups3 kept3 0
theorem claim_12 : Whole 3 2 diff12 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff13 : Menu := Delta 2 raw3 groups3 kept3 1
theorem claim_13 : Whole 3 2 diff13 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff14 : Menu := Delta 2 raw3 groups3 kept3 2
def view14 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply14 (a : Nat) : Nat := [1, 0][a]?.getD 0
def slot14 (a : Nat) : Nat := [1, 0][a]?.getD 0
theorem exhibit_14 : both (deny (Whole 3 2 diff14)) (both (Exposes 3 2 2 diff14 view14)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view14 a) 3) (both (ltN (reply14 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff14 (reply14 a) (view14 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 2 2 diff14 view14 := by
    intro x hx; change x<2 at hx
    refine ⟨slot14 x,?_⟩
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
def pool14_2 : Pool := After diff14 Start 1
private theorem lower14_2 : Safe 3 2 0 diff14 pool14_2 := by
  apply (base_law 3 2 diff14 pool14_2).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower14_0 : Safe 3 2 1 diff14 Start := by
  apply (choice_law 3 2 0 diff14 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower14_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_14 : Minimum 3 2 2 diff14 view14 := by
  exact (positive_law 3 2 1 diff14 view14).mpr ⟨exhibit_14.2.1,lower14_0⟩

def diff15 : Menu := Delta 0 raw5 groups5 kept5 0
def view15 (a : Nat) : Nat := [][a]?.getD 0
def reply15 (a : Nat) : Nat := [][a]?.getD 0
def slot15 (a : Nat) : Nat := [][a]?.getD 0
theorem exhibit_15 : both (deny (Whole 1 0 diff15)) (both (Exposes 1 0 0 diff15 view15)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view15 a) 1) (both (ltN (reply15 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff15 (reply15 a) (view15 b)) (sameN a b))))))))) := by
  have fail : Exposes 1 0 0 diff15 view15 := by
    intro x hx; change x<0 at hx
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<0 at ha
    omega
theorem claim_15 : Minimum 1 0 0 diff15 view15 := by
  exact (Shortest.empty_law 1 0 diff15 view15).mpr rfl

def diff16 : Menu := Delta 0 raw6 groups6 kept6 0
theorem claim_16 : Whole 1 1 diff16 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<1 at h
  iterate 1
    cases b
    case zero => rfl
    rename_i b
  omega

def diff17 : Menu := Delta 0 raw6 groups6 kept6 1
def view17 (a : Nat) : Nat := [0][a]?.getD 0
def reply17 (a : Nat) : Nat := [0][a]?.getD 0
def slot17 (a : Nat) : Nat := [0][a]?.getD 0
theorem exhibit_17 : both (deny (Whole 1 1 diff17)) (both (Exposes 1 1 1 diff17 view17)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view17 a) 1) (both (ltN (reply17 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff17 (reply17 a) (view17 b)) (sameN a b))))))))) := by
  have fail : Exposes 1 1 1 diff17 view17 := by
    intro x hx; change x<1 at hx
    refine ⟨slot17 x,?_⟩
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
private theorem lower17_0 : Safe 1 1 0 diff17 Start := by
  apply (base_law 1 1 diff17 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_17 : Minimum 1 1 1 diff17 view17 := by
  exact (positive_law 1 1 0 diff17 view17).mpr ⟨exhibit_17.2.1,lower17_0⟩

def diff18 : Menu := Delta 1 raw7 groups7 kept7 0
theorem claim_18 : Whole 2 1 diff18 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<2 at h
  iterate 2
    cases b
    case zero => rfl
    rename_i b
  omega

def diff19 : Menu := Delta 1 raw7 groups7 kept7 1
theorem claim_19 : Whole 2 1 diff19 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<2 at h
  iterate 2
    cases b
    case zero => rfl
    rename_i b
  omega

def diff20 : Menu := Delta 1 raw7 groups7 kept7 2
theorem claim_20 : Whole 2 1 diff20 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<2 at h
  iterate 2
    cases b
    case zero => rfl
    rename_i b
  omega

def diff21 : Menu := Delta 4 raw8 groups8 kept8 0
theorem claim_21 : Whole 5 4 diff21 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff22 : Menu := Delta 4 raw8 groups8 kept8 1
theorem claim_22 : Whole 5 4 diff22 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff23 : Menu := Delta 4 raw8 groups8 kept8 2
theorem claim_23 : Whole 5 4 diff23 := by
  refine ⟨2,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff24 : Menu := Delta 4 raw8 groups8 kept8 3
theorem claim_24 : Whole 5 4 diff24 := by
  refine ⟨3,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff25 : Menu := Delta 4 raw8 groups8 kept8 4
def view25 (a : Nat) : Nat := [0, 2][a]?.getD 0
def reply25 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot25 (a : Nat) : Nat := [0, 1, 1, 0][a]?.getD 0
theorem exhibit_25 : both (deny (Whole 5 4 diff25)) (both (Exposes 5 4 2 diff25 view25)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view25 a) 5) (both (ltN (reply25 a) 4)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff25 (reply25 a) (view25 b)) (sameN a b))))))))) := by
  have fail : Exposes 5 4 2 diff25 view25 := by
    intro x hx; change x<4 at hx
    refine ⟨slot25 x,?_⟩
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
def pool25_1 : Pool := After diff25 Start 0
def pool25_2 : Pool := After diff25 Start 1
private theorem lower25_2 : Safe 5 4 0 diff25 pool25_2 := by
  apply (base_law 5 4 diff25 pool25_2).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower25_1 : Safe 5 4 0 diff25 pool25_1 := by
  apply (base_law 5 4 diff25 pool25_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower25_0 : Safe 5 4 1 diff25 Start := by
  apply (choice_law 5 4 0 diff25 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<5 at hx
  cases x
  case zero => exact lower25_1
  rename_i x
  cases x
  case zero => exact lower25_2
  rename_i x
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
theorem claim_25 : Minimum 5 4 2 diff25 view25 := by
  exact (positive_law 5 4 1 diff25 view25).mpr ⟨exhibit_25.2.1,lower25_0⟩

def diff26 : Menu := Delta 3 raw9 groups9 kept9 0
theorem claim_26 : Whole 4 3 diff26 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<4 at h
  iterate 4
    cases b
    case zero => rfl
    rename_i b
  omega

def diff27 : Menu := Delta 3 raw9 groups9 kept9 1
theorem claim_27 : Whole 4 3 diff27 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<4 at h
  iterate 4
    cases b
    case zero => rfl
    rename_i b
  omega

def diff28 : Menu := Delta 3 raw9 groups9 kept9 2
theorem claim_28 : Whole 4 3 diff28 := by
  refine ⟨2,by unfold ltN;decide,?_⟩
  intro b h; change b<4 at h
  iterate 4
    cases b
    case zero => rfl
    rename_i b
  omega

def diff29 : Menu := Delta 3 raw9 groups9 kept9 3
def view29 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply29 (a : Nat) : Nat := [1, 2][a]?.getD 0
def slot29 (a : Nat) : Nat := [0, 0, 1][a]?.getD 0
theorem exhibit_29 : both (deny (Whole 4 3 diff29)) (both (Exposes 4 3 2 diff29 view29)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view29 a) 4) (both (ltN (reply29 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff29 (reply29 a) (view29 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 2 diff29 view29 := by
    intro x hx; change x<3 at hx
    refine ⟨slot29 x,?_⟩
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
def pool29_1 : Pool := After diff29 Start 0
def pool29_2 : Pool := After diff29 Start 1
private theorem lower29_2 : Safe 4 3 0 diff29 pool29_2 := by
  apply (base_law 4 3 diff29 pool29_2).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower29_1 : Safe 4 3 0 diff29 pool29_1 := by
  apply (base_law 4 3 diff29 pool29_1).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower29_0 : Safe 4 3 1 diff29 Start := by
  apply (choice_law 4 3 0 diff29 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact lower29_1
  rename_i x
  cases x
  case zero => exact lower29_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_29 : Minimum 4 3 2 diff29 view29 := by
  exact (positive_law 4 3 1 diff29 view29).mpr ⟨exhibit_29.2.1,lower29_0⟩

def diff30 : Menu := Delta 4 raw10 groups10 kept10 0
theorem claim_30 : Whole 5 4 diff30 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff31 : Menu := Delta 4 raw10 groups10 kept10 1
theorem claim_31 : Whole 5 4 diff31 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff32 : Menu := Delta 4 raw10 groups10 kept10 2
theorem claim_32 : Whole 5 4 diff32 := by
  refine ⟨2,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff33 : Menu := Delta 4 raw10 groups10 kept10 3
theorem claim_33 : Whole 5 4 diff33 := by
  refine ⟨3,by unfold ltN;decide,?_⟩
  intro b h; change b<5 at h
  iterate 5
    cases b
    case zero => rfl
    rename_i b
  omega

def diff34 : Menu := Delta 4 raw10 groups10 kept10 4
def view34 (a : Nat) : Nat := [0, 1, 3][a]?.getD 0
def reply34 (a : Nat) : Nat := [1, 2, 3][a]?.getD 0
def slot34 (a : Nat) : Nat := [0, 0, 1, 2][a]?.getD 0
theorem exhibit_34 : both (deny (Whole 5 4 diff34)) (both (Exposes 5 4 3 diff34 view34)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view34 a) 5) (both (ltN (reply34 a) 4)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff34 (reply34 a) (view34 b)) (sameN a b))))))))) := by
  have fail : Exposes 5 4 3 diff34 view34 := by
    intro x hx; change x<4 at hx
    refine ⟨slot34 x,?_⟩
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
def pool34_1 : Pool := After diff34 Start 0
def pool34_2 : Pool := After diff34 Start 1
def pool34_3 : Pool := After diff34 pool34_2 0
def pool34_5 : Pool := After diff34 pool34_1 2
def pool34_6 : Pool := After diff34 pool34_2 2
private theorem lower34_6 : Safe 5 4 0 diff34 pool34_6 := by
  apply (base_law 5 4 diff34 pool34_6).mpr
  exact ⟨3,by unfold ltN;decide,rfl⟩
private theorem lower34_5 : Safe 5 4 0 diff34 pool34_5 := by
  apply (base_law 5 4 diff34 pool34_5).mpr
  exact ⟨3,by unfold ltN;decide,rfl⟩
private theorem lower34_3 : Safe 5 4 0 diff34 pool34_3 := by
  apply (base_law 5 4 diff34 pool34_3).mpr
  exact ⟨3,by unfold ltN;decide,rfl⟩
private theorem lower34_2 : Safe 5 4 1 diff34 pool34_2 := by
  apply (choice_law 5 4 0 diff34 pool34_2).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<5 at hx
  cases x
  case zero => exact lower34_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower34_6
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower34_1 : Safe 5 4 1 diff34 pool34_1 := by
  apply (choice_law 5 4 0 diff34 pool34_1).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<5 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero =>
    refine change_pool ?_ lower34_3
    intro b hb
    iterate 4
      cases b
      case zero => rfl
      rename_i b
    omega
  rename_i x
  cases x
  case zero => exact lower34_5
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower34_0 : Safe 5 4 2 diff34 Start := by
  apply (choice_law 5 4 1 diff34 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<5 at hx
  cases x
  case zero => exact lower34_1
  rename_i x
  cases x
  case zero => exact lower34_2
  rename_i x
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
theorem claim_34 : Minimum 5 4 3 diff34 view34 := by
  exact (positive_law 5 4 2 diff34 view34).mpr ⟨exhibit_34.2.1,lower34_0⟩

def diff35 : Menu := Delta 16 raw11 groups11 kept11 0
theorem claim_35 : Whole 17 17 diff35 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff36 : Menu := Delta 16 raw11 groups11 kept11 1
theorem claim_36 : Whole 17 17 diff36 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff37 : Menu := Delta 16 raw11 groups11 kept11 2
theorem claim_37 : Whole 17 17 diff37 := by
  refine ⟨2,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff38 : Menu := Delta 16 raw11 groups11 kept11 3
theorem claim_38 : Whole 17 17 diff38 := by
  refine ⟨3,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff39 : Menu := Delta 16 raw11 groups11 kept11 4
theorem claim_39 : Whole 17 17 diff39 := by
  refine ⟨4,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff40 : Menu := Delta 16 raw11 groups11 kept11 5
theorem claim_40 : Whole 17 17 diff40 := by
  refine ⟨5,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff41 : Menu := Delta 16 raw11 groups11 kept11 6
theorem claim_41 : Whole 17 17 diff41 := by
  refine ⟨6,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff42 : Menu := Delta 16 raw11 groups11 kept11 7
theorem claim_42 : Whole 17 17 diff42 := by
  refine ⟨7,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff43 : Menu := Delta 16 raw11 groups11 kept11 8
theorem claim_43 : Whole 17 17 diff43 := by
  refine ⟨8,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff44 : Menu := Delta 16 raw11 groups11 kept11 9
theorem claim_44 : Whole 17 17 diff44 := by
  refine ⟨9,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff45 : Menu := Delta 16 raw11 groups11 kept11 10
theorem claim_45 : Whole 17 17 diff45 := by
  refine ⟨10,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff46 : Menu := Delta 16 raw11 groups11 kept11 11
theorem claim_46 : Whole 17 17 diff46 := by
  refine ⟨11,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff47 : Menu := Delta 16 raw11 groups11 kept11 12
theorem claim_47 : Whole 17 17 diff47 := by
  refine ⟨12,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff48 : Menu := Delta 16 raw11 groups11 kept11 13
theorem claim_48 : Whole 17 17 diff48 := by
  refine ⟨13,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff49 : Menu := Delta 16 raw11 groups11 kept11 14
theorem claim_49 : Whole 17 17 diff49 := by
  refine ⟨14,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff50 : Menu := Delta 16 raw11 groups11 kept11 15
theorem claim_50 : Whole 17 17 diff50 := by
  refine ⟨15,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff51 : Menu := Delta 16 raw11 groups11 kept11 16
theorem claim_51 : Whole 17 17 diff51 := by
  refine ⟨16,by unfold ltN;decide,?_⟩
  intro b h; change b<17 at h
  iterate 17
    cases b
    case zero => rfl
    rename_i b
  omega

def diff52 : Menu := Delta 16 raw11 groups11 kept11 17
def view52 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def reply52 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def slot52 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
theorem exhibit_52 : both (deny (Whole 17 17 diff52)) (both (Exposes 17 17 17 diff52 view52)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view52 a) 17) (both (ltN (reply52 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff52 (reply52 a) (view52 b)) (sameN a b))))))))) := by
  have fail : Exposes 17 17 17 diff52 view52 := by
    intro x hx; change x<17 at hx
    refine ⟨slot52 x,?_⟩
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
def pool52_1 : Pool := After diff52 Start 0
def pool52_3 : Pool := After diff52 pool52_1 1
def pool52_7 : Pool := After diff52 pool52_3 2
def pool52_15 : Pool := After diff52 pool52_7 3
def pool52_31 : Pool := After diff52 pool52_15 4
def pool52_63 : Pool := After diff52 pool52_31 5
def pool52_127 : Pool := After diff52 pool52_63 6
def pool52_255 : Pool := After diff52 pool52_127 7
def pool52_511 : Pool := After diff52 pool52_255 8
def pool52_1023 : Pool := After diff52 pool52_511 9
def pool52_2047 : Pool := After diff52 pool52_1023 10
def pool52_4095 : Pool := After diff52 pool52_2047 11
def pool52_8191 : Pool := After diff52 pool52_4095 12
def pool52_16383 : Pool := After diff52 pool52_8191 13
def pool52_32767 : Pool := After diff52 pool52_16383 14
def pool52_65535 : Pool := After diff52 pool52_32767 15
private theorem lower52_65535 : Safe 17 17 0 diff52 pool52_65535 := by
  apply (base_law 17 17 diff52 pool52_65535).mpr
  exact ⟨16,by unfold ltN;decide,rfl⟩
private theorem lower52_32767 : Safe 17 17 1 diff52 pool52_32767 := by
  apply (choice_law 17 17 0 diff52 pool52_32767).mpr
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
  case zero => exact lower52_65535
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower52_16383 : Safe 17 17 2 diff52 pool52_16383 := by
  apply (choice_law 17 17 1 diff52 pool52_16383).mpr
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
  case zero => exact lower52_32767
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower52_8191 : Safe 17 17 3 diff52 pool52_8191 := by
  apply (choice_law 17 17 2 diff52 pool52_8191).mpr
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
  case zero => exact lower52_16383
  rename_i x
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
private theorem lower52_4095 : Safe 17 17 4 diff52 pool52_4095 := by
  apply (choice_law 17 17 3 diff52 pool52_4095).mpr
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
  case zero => exact lower52_8191
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_2047 : Safe 17 17 5 diff52 pool52_2047 := by
  apply (choice_law 17 17 4 diff52 pool52_2047).mpr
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
  case zero => exact lower52_4095
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_1023 : Safe 17 17 6 diff52 pool52_1023 := by
  apply (choice_law 17 17 5 diff52 pool52_1023).mpr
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
  case zero => exact lower52_2047
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_511 : Safe 17 17 7 diff52 pool52_511 := by
  apply (choice_law 17 17 6 diff52 pool52_511).mpr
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
  case zero => exact lower52_1023
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_255 : Safe 17 17 8 diff52 pool52_255 := by
  apply (choice_law 17 17 7 diff52 pool52_255).mpr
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
  case zero => exact lower52_511
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_127 : Safe 17 17 9 diff52 pool52_127 := by
  apply (choice_law 17 17 8 diff52 pool52_127).mpr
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
  case zero => exact lower52_255
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_63 : Safe 17 17 10 diff52 pool52_63 := by
  apply (choice_law 17 17 9 diff52 pool52_63).mpr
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
  case zero => exact lower52_127
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_31 : Safe 17 17 11 diff52 pool52_31 := by
  apply (choice_law 17 17 10 diff52 pool52_31).mpr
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
  case zero => exact lower52_63
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_15 : Safe 17 17 12 diff52 pool52_15 := by
  apply (choice_law 17 17 11 diff52 pool52_15).mpr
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
  case zero => exact lower52_31
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_7 : Safe 17 17 13 diff52 pool52_7 := by
  apply (choice_law 17 17 12 diff52 pool52_7).mpr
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
  case zero => exact lower52_15
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_3 : Safe 17 17 14 diff52 pool52_3 := by
  apply (choice_law 17 17 13 diff52 pool52_3).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower52_7
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_1 : Safe 17 17 15 diff52 pool52_1 := by
  apply (choice_law 17 17 14 diff52 pool52_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower52_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower52_0 : Safe 17 17 16 diff52 Start := by
  apply (choice_law 17 17 15 diff52 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact lower52_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
theorem claim_52 : Minimum 17 17 17 diff52 view52 := by
  exact (positive_law 17 17 16 diff52 view52).mpr ⟨exhibit_52.2.1,lower52_0⟩

theorem report_0 (h : Nat) (hh : 0<h) : Earliest 2 h 4 raw0 groups0 3 kept0 3 := by
  have fit : Fits 3 4 kept0 := by
    intro b hb; change b<3 at hb
    iterate 3
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 2 h 4 raw0 groups0 3 kept0 3 hh fit).mpr
  refine ⟨⟨3,by unfold ltN;decide,view3,claim_3⟩,?_⟩
  intro b hb; change b<4 at hb
  cases b
  case zero => exact Or.inl claim_0
  rename_i b
  cases b
  case zero => exact Or.inl claim_1
  rename_i b
  cases b
  case zero => exact Or.inl claim_2
  rename_i b
  cases b
  case zero => exact Or.inr ⟨3,⟨view3,claim_3⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_0 (h : Nat) (hh : 0<h) : both (InScope 2 h 4 raw0 groups0 (Screen 2 raw0 groups0 3))
    (both (FitsView (addN 2 h) 3 (Screen 2 raw0 groups0 3) (Lift 2 raw0 3 view3) 3)
      (deny (Has (addN 2 h) 3 3 (Pull kept0 (Screen 2 raw0 groups0 3)) (Lift 2 raw0 3 view3)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 2 h raw0 groups0 3 kept0 3 3 view3 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_3.1)⟩

theorem report_1 (h : Nat) (hh : 0<h) : Sound 2 h 4 raw1 groups1 3 kept1 := by
  have fit : Fits 3 4 kept1 := by
    intro b hb; change b<3 at hb
    iterate 3
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (KeepQuotes.exact_law 2 h 4 raw1 groups1 3 kept1 hh).mpr
  refine ⟨fit,?_⟩
  intro b hb; change b<4 at hb
  cases b
  case zero => exact (FirstReview.target_law 2 raw1 groups1 3 kept1 0).mp claim_4
  rename_i b
  cases b
  case zero => exact (FirstReview.target_law 2 raw1 groups1 3 kept1 1).mp claim_5
  rename_i b
  cases b
  case zero => exact (FirstReview.target_law 2 raw1 groups1 3 kept1 2).mp claim_6
  rename_i b
  cases b
  case zero => exact (FirstReview.target_law 2 raw1 groups1 3 kept1 3).mp claim_7
  rename_i b
  omega

theorem report_2 (h : Nat) (hh : 0<h) : Earliest 2 h 4 raw2 groups2 2 kept2 1 := by
  have fit : Fits 2 4 kept2 := by
    intro b hb; change b<2 at hb
    iterate 2
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 2 h 4 raw2 groups2 2 kept2 1 hh fit).mpr
  refine ⟨⟨2,by unfold ltN;decide,view10,claim_10⟩,?_⟩
  intro b hb; change b<4 at hb
  cases b
  case zero => exact Or.inl claim_8
  rename_i b
  cases b
  case zero => exact Or.inl claim_9
  rename_i b
  cases b
  case zero => exact Or.inr ⟨1,⟨view10,claim_10⟩,by unfold leN;decide⟩
  rename_i b
  cases b
  case zero => exact Or.inr ⟨2,⟨view11,claim_11⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_2 (h : Nat) (hh : 0<h) : both (InScope 2 h 4 raw2 groups2 (Screen 2 raw2 groups2 2))
    (both (FitsView (addN 2 h) 1 (Screen 2 raw2 groups2 2) (Lift 2 raw2 2 view10) 2)
      (deny (Has (addN 2 h) 2 1 (Pull kept2 (Screen 2 raw2 groups2 2)) (Lift 2 raw2 2 view10)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 2 h raw2 groups2 2 kept2 1 2 view10 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_10.1)⟩

theorem report_3 (h : Nat) (hh : 0<h) : Earliest 2 h 3 raw3 groups3 2 kept3 2 := by
  have fit : Fits 2 3 kept3 := by
    intro b hb; change b<2 at hb
    iterate 2
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 2 h 3 raw3 groups3 2 kept3 2 hh fit).mpr
  refine ⟨⟨2,by unfold ltN;decide,view14,claim_14⟩,?_⟩
  intro b hb; change b<3 at hb
  cases b
  case zero => exact Or.inl claim_12
  rename_i b
  cases b
  case zero => exact Or.inl claim_13
  rename_i b
  cases b
  case zero => exact Or.inr ⟨2,⟨view14,claim_14⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_3 (h : Nat) (hh : 0<h) : both (InScope 2 h 3 raw3 groups3 (Screen 2 raw3 groups3 2))
    (both (FitsView (addN 2 h) 2 (Screen 2 raw3 groups3 2) (Lift 2 raw3 2 view14) 2)
      (deny (Has (addN 2 h) 2 2 (Pull kept3 (Screen 2 raw3 groups3 2)) (Lift 2 raw3 2 view14)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 2 h raw3 groups3 2 kept3 2 2 view14 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_14.1)⟩

theorem report_4 (h : Nat) (hh : 0<h) : Sound 0 h 0 raw4 groups4 0 kept4 := by
  have fit : Fits 0 0 kept4 := by
    intro b hb; change b<0 at hb
    omega
  apply (KeepQuotes.exact_law 0 h 0 raw4 groups4 0 kept4 hh).mpr
  refine ⟨fit,?_⟩
  intro b hb; change b<0 at hb
  omega

theorem report_5 (h : Nat) (hh : 0<h) : Earliest 0 h 1 raw5 groups5 0 kept5 0 := by
  have fit : Fits 0 1 kept5 := by
    intro b hb; change b<0 at hb
    omega
  apply (FirstReview.price_law 0 h 1 raw5 groups5 0 kept5 0 hh fit).mpr
  refine ⟨⟨0,by unfold ltN;decide,view15,claim_15⟩,?_⟩
  intro b hb; change b<1 at hb
  cases b
  case zero => exact Or.inr ⟨0,⟨view15,claim_15⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_5 (h : Nat) (hh : 0<h) : both (InScope 0 h 1 raw5 groups5 (Screen 0 raw5 groups5 0))
    (both (FitsView (addN 0 h) 0 (Screen 0 raw5 groups5 0) (Lift 0 raw5 0 view15) 0)
      (deny (Has (addN 0 h) 0 0 (Pull kept5 (Screen 0 raw5 groups5 0)) (Lift 0 raw5 0 view15)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 0 h raw5 groups5 0 kept5 0 0 view15 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_15.1)⟩

theorem report_6 (h : Nat) (hh : 0<h) : Earliest 0 h 2 raw6 groups6 1 kept6 1 := by
  have fit : Fits 1 2 kept6 := by
    intro b hb; change b<1 at hb
    iterate 1
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 0 h 2 raw6 groups6 1 kept6 1 hh fit).mpr
  refine ⟨⟨1,by unfold ltN;decide,view17,claim_17⟩,?_⟩
  intro b hb; change b<2 at hb
  cases b
  case zero => exact Or.inl claim_16
  rename_i b
  cases b
  case zero => exact Or.inr ⟨1,⟨view17,claim_17⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_6 (h : Nat) (hh : 0<h) : both (InScope 0 h 2 raw6 groups6 (Screen 0 raw6 groups6 1))
    (both (FitsView (addN 0 h) 1 (Screen 0 raw6 groups6 1) (Lift 0 raw6 1 view17) 1)
      (deny (Has (addN 0 h) 1 1 (Pull kept6 (Screen 0 raw6 groups6 1)) (Lift 0 raw6 1 view17)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 0 h raw6 groups6 1 kept6 1 1 view17 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_17.1)⟩

theorem report_7 (h : Nat) (hh : 0<h) : Sound 1 h 3 raw7 groups7 1 kept7 := by
  have fit : Fits 1 3 kept7 := by
    intro b hb; change b<1 at hb
    iterate 1
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (KeepQuotes.exact_law 1 h 3 raw7 groups7 1 kept7 hh).mpr
  refine ⟨fit,?_⟩
  intro b hb; change b<3 at hb
  cases b
  case zero => exact (FirstReview.target_law 1 raw7 groups7 1 kept7 0).mp claim_18
  rename_i b
  cases b
  case zero => exact (FirstReview.target_law 1 raw7 groups7 1 kept7 1).mp claim_19
  rename_i b
  cases b
  case zero => exact (FirstReview.target_law 1 raw7 groups7 1 kept7 2).mp claim_20
  rename_i b
  omega

theorem report_8 (h : Nat) (hh : 0<h) : Earliest 4 h 5 raw8 groups8 4 kept8 2 := by
  have fit : Fits 4 5 kept8 := by
    intro b hb; change b<4 at hb
    iterate 4
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 4 h 5 raw8 groups8 4 kept8 2 hh fit).mpr
  refine ⟨⟨4,by unfold ltN;decide,view25,claim_25⟩,?_⟩
  intro b hb; change b<5 at hb
  cases b
  case zero => exact Or.inl claim_21
  rename_i b
  cases b
  case zero => exact Or.inl claim_22
  rename_i b
  cases b
  case zero => exact Or.inl claim_23
  rename_i b
  cases b
  case zero => exact Or.inl claim_24
  rename_i b
  cases b
  case zero => exact Or.inr ⟨2,⟨view25,claim_25⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_8 (h : Nat) (hh : 0<h) : both (InScope 4 h 5 raw8 groups8 (Screen 4 raw8 groups8 4))
    (both (FitsView (addN 4 h) 2 (Screen 4 raw8 groups8 4) (Lift 4 raw8 4 view25) 4)
      (deny (Has (addN 4 h) 4 2 (Pull kept8 (Screen 4 raw8 groups8 4)) (Lift 4 raw8 4 view25)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 4 h raw8 groups8 4 kept8 2 4 view25 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_25.1)⟩

theorem report_9 (h : Nat) (hh : 0<h) : Earliest 3 h 4 raw9 groups9 3 kept9 2 := by
  have fit : Fits 3 4 kept9 := by
    intro b hb; change b<3 at hb
    iterate 3
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 3 h 4 raw9 groups9 3 kept9 2 hh fit).mpr
  refine ⟨⟨3,by unfold ltN;decide,view29,claim_29⟩,?_⟩
  intro b hb; change b<4 at hb
  cases b
  case zero => exact Or.inl claim_26
  rename_i b
  cases b
  case zero => exact Or.inl claim_27
  rename_i b
  cases b
  case zero => exact Or.inl claim_28
  rename_i b
  cases b
  case zero => exact Or.inr ⟨2,⟨view29,claim_29⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_9 (h : Nat) (hh : 0<h) : both (InScope 3 h 4 raw9 groups9 (Screen 3 raw9 groups9 3))
    (both (FitsView (addN 3 h) 2 (Screen 3 raw9 groups9 3) (Lift 3 raw9 3 view29) 3)
      (deny (Has (addN 3 h) 3 2 (Pull kept9 (Screen 3 raw9 groups9 3)) (Lift 3 raw9 3 view29)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 3 h raw9 groups9 3 kept9 2 3 view29 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_29.1)⟩

theorem report_10 (h : Nat) (hh : 0<h) : Earliest 4 h 5 raw10 groups10 4 kept10 3 := by
  have fit : Fits 4 5 kept10 := by
    intro b hb; change b<4 at hb
    iterate 4
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 4 h 5 raw10 groups10 4 kept10 3 hh fit).mpr
  refine ⟨⟨4,by unfold ltN;decide,view34,claim_34⟩,?_⟩
  intro b hb; change b<5 at hb
  cases b
  case zero => exact Or.inl claim_30
  rename_i b
  cases b
  case zero => exact Or.inl claim_31
  rename_i b
  cases b
  case zero => exact Or.inl claim_32
  rename_i b
  cases b
  case zero => exact Or.inl claim_33
  rename_i b
  cases b
  case zero => exact Or.inr ⟨3,⟨view34,claim_34⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_10 (h : Nat) (hh : 0<h) : both (InScope 4 h 5 raw10 groups10 (Screen 4 raw10 groups10 4))
    (both (FitsView (addN 4 h) 3 (Screen 4 raw10 groups10 4) (Lift 4 raw10 4 view34) 4)
      (deny (Has (addN 4 h) 4 3 (Pull kept10 (Screen 4 raw10 groups10 4)) (Lift 4 raw10 4 view34)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 4 h raw10 groups10 4 kept10 3 4 view34 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_34.1)⟩

theorem report_11 (h : Nat) (hh : 0<h) : Earliest 16 h 18 raw11 groups11 17 kept11 17 := by
  have fit : Fits 17 18 kept11 := by
    intro b hb; change b<17 at hb
    iterate 17
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 16 h 18 raw11 groups11 17 kept11 17 hh fit).mpr
  refine ⟨⟨17,by unfold ltN;decide,view52,claim_52⟩,?_⟩
  intro b hb; change b<18 at hb
  cases b
  case zero => exact Or.inl claim_35
  rename_i b
  cases b
  case zero => exact Or.inl claim_36
  rename_i b
  cases b
  case zero => exact Or.inl claim_37
  rename_i b
  cases b
  case zero => exact Or.inl claim_38
  rename_i b
  cases b
  case zero => exact Or.inl claim_39
  rename_i b
  cases b
  case zero => exact Or.inl claim_40
  rename_i b
  cases b
  case zero => exact Or.inl claim_41
  rename_i b
  cases b
  case zero => exact Or.inl claim_42
  rename_i b
  cases b
  case zero => exact Or.inl claim_43
  rename_i b
  cases b
  case zero => exact Or.inl claim_44
  rename_i b
  cases b
  case zero => exact Or.inl claim_45
  rename_i b
  cases b
  case zero => exact Or.inl claim_46
  rename_i b
  cases b
  case zero => exact Or.inl claim_47
  rename_i b
  cases b
  case zero => exact Or.inl claim_48
  rename_i b
  cases b
  case zero => exact Or.inl claim_49
  rename_i b
  cases b
  case zero => exact Or.inl claim_50
  rename_i b
  cases b
  case zero => exact Or.inl claim_51
  rename_i b
  cases b
  case zero => exact Or.inr ⟨17,⟨view52,claim_52⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_11 (h : Nat) (hh : 0<h) : both (InScope 16 h 18 raw11 groups11 (Screen 16 raw11 groups11 17))
    (both (FitsView (addN 16 h) 17 (Screen 16 raw11 groups11 17) (Lift 16 raw11 17 view52) 17)
      (deny (Has (addN 16 h) 17 17 (Pull kept11 (Screen 16 raw11 groups11 17)) (Lift 16 raw11 17 view52)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 16 h raw11 groups11 17 kept11 17 17 view52 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_52.1)⟩
