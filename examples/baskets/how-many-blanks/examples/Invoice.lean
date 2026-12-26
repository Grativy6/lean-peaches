import Redactions
open RunNames LineItems Shortest Withheld Redactions
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def forward0 (a : Nat) : Nat := [0, 2, 1, 3][a]?.getD 0
def inverse0 (a : Nat) : Nat := [0, 2, 1, 3][a]?.getD 0
def given0 (i b : Nat) : Bool := ([[true, false], [false, false], [false, true], [false, false]][i]?.getD [])[b]?.getD false
def diff0 : Menu := Pull forward0 given0
def view0 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply0 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot0 (a : Nat) : Nat := [0, 1][a]?.getD 0
theorem exhibit_0 : both (deny (Whole 2 2 diff0)) (both (Exposes 2 2 2 diff0 view0)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view0 a) 2) (both (ltN (reply0 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 2 2 diff0 view0 := by
    intro x hx; change x<2 at hx
    refine ⟨slot0 x,?_⟩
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
def pool0_1 : Pool := After diff0 Start 0
private theorem lower0_1 : Safe 2 2 0 diff0 pool0_1 := by
  apply (base_law 2 2 diff0 pool0_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower0_0 : Safe 2 2 1 diff0 Start := by
  apply (choice_law 2 2 0 diff0 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<2 at hx
  cases x
  case zero => exact lower0_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_0 : Minimum 2 2 2 diff0 view0 := by
  exact (positive_law 2 2 1 diff0 view0).mpr ⟨exhibit_0.2.1,lower0_0⟩
theorem report_0 : Report 2 4 given0 2 2 := by
  have checked : Indexing 4 forward0 inverse0 := by
    intro b h;change b<4 at h
    iterate 4
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 2 2 2 diff0 := by
    intro j b hj hi hb
    change 2≤j at hj;change j<4 at hi;change b<2 at hb
    iterate 2
      cases j
      case zero => omega
      rename_i j
    iterate 2
      cases j
      case zero =>
        iterate 2
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i j
    omega
  exact issue_law 2 2 2 forward0 inverse0 given0 2 (show 0<4 by decide)
    checked ⟨view0,claim_0⟩ rest

def forward1 (a : Nat) : Nat := [0, 1][a]?.getD 0
def inverse1 (a : Nat) : Nat := [0, 1][a]?.getD 0
def given1 (i b : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[b]?.getD false
def diff1 : Menu := Pull forward1 given1
def view1 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply1 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot1 (a : Nat) : Nat := [0, 1][a]?.getD 0
theorem exhibit_1 : both (deny (Whole 2 2 diff1)) (both (Exposes 2 2 2 diff1 view1)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view1 a) 2) (both (ltN (reply1 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff1 (reply1 a) (view1 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 2 2 diff1 view1 := by
    intro x hx; change x<2 at hx
    refine ⟨slot1 x,?_⟩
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
def pool1_1 : Pool := After diff1 Start 0
private theorem lower1_1 : Safe 2 2 0 diff1 pool1_1 := by
  apply (base_law 2 2 diff1 pool1_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower1_0 : Safe 2 2 1 diff1 Start := by
  apply (choice_law 2 2 0 diff1 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<2 at hx
  cases x
  case zero => exact lower1_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_1 : Minimum 2 2 2 diff1 view1 := by
  exact (positive_law 2 2 1 diff1 view1).mpr ⟨exhibit_1.2.1,lower1_0⟩
theorem report_1 : Report 2 2 given1 2 0 := by
  have checked : Indexing 2 forward1 inverse1 := by
    intro b h;change b<2 at h
    iterate 2
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 2 2 0 diff1 := by
    intro j b hj hi hb
    change 2≤j at hj;change j<2 at hi;change b<2 at hb
    iterate 2
      cases j
      case zero => omega
      rename_i j
    omega
  exact issue_law 2 2 0 forward1 inverse1 given1 2 (show 0<2 by decide)
    checked ⟨view1,claim_1⟩ rest

def forward2 (a : Nat) : Nat := [0, 1][a]?.getD 0
def inverse2 (a : Nat) : Nat := [0, 1][a]?.getD 0
def given2 (i b : Nat) : Bool := ([[], []][i]?.getD [])[b]?.getD false
def diff2 : Menu := Pull forward2 given2
def view2 (a : Nat) : Nat := [][a]?.getD 0
def reply2 (a : Nat) : Nat := [][a]?.getD 0
def slot2 (a : Nat) : Nat := [][a]?.getD 0
theorem exhibit_2 : both (deny (Whole 0 0 diff2)) (both (Exposes 0 0 0 diff2 view2)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view2 a) 0) (both (ltN (reply2 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff2 (reply2 a) (view2 b)) (sameN a b))))))))) := by
  have fail : Exposes 0 0 0 diff2 view2 := by
    intro x hx; change x<0 at hx
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<0 at ha
    omega
theorem claim_2 : Minimum 0 0 0 diff2 view2 := by
  exact (Shortest.empty_law 0 0 diff2 view2).mpr rfl
theorem report_2 : Report 0 2 given2 0 2 := by
  have checked : Indexing 2 forward2 inverse2 := by
    intro b h;change b<2 at h
    iterate 2
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 0 0 2 diff2 := by
    intro j b hj hi hb
    change 0≤j at hj;change j<2 at hi;change b<0 at hb
    iterate 2
      cases j
      case zero =>
        omega
      rename_i j
    omega
  exact issue_law 0 0 2 forward2 inverse2 given2 0 (show 0<2 by decide)
    checked ⟨view2,claim_2⟩ rest

def forward3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def inverse3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def given3 (i b : Nat) : Bool := ([[false, false, false], [false, false, false], [false, false, false]][i]?.getD [])[b]?.getD false
def diff3 : Menu := Pull forward3 given3
def view3 (a : Nat) : Nat := [][a]?.getD 0
def reply3 (a : Nat) : Nat := [][a]?.getD 0
def slot3 (a : Nat) : Nat := [][a]?.getD 0
theorem exhibit_3 : both (deny (Whole 3 0 diff3)) (both (Exposes 3 0 0 diff3 view3)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view3 a) 3) (both (ltN (reply3 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 0 0 diff3 view3 := by
    intro x hx; change x<0 at hx
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<0 at ha
    omega
theorem claim_3 : Minimum 3 0 0 diff3 view3 := by
  exact (Shortest.empty_law 3 0 diff3 view3).mpr rfl
theorem report_3 : Report 3 3 given3 0 3 := by
  have checked : Indexing 3 forward3 inverse3 := by
    intro b h;change b<3 at h
    iterate 3
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 3 0 3 diff3 := by
    intro j b hj hi hb
    change 0≤j at hj;change j<3 at hi;change b<3 at hb
    iterate 3
      cases j
      case zero =>
        iterate 3
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i j
    omega
  exact issue_law 3 0 3 forward3 inverse3 given3 0 (show 0<3 by decide)
    checked ⟨view3,claim_3⟩ rest

def forward4 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0
def inverse4 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0
def given4 (i b : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true], [false, false, false]][i]?.getD [])[b]?.getD false
def diff4 : Menu := Pull forward4 given4
def view4 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply4 (a : Nat) : Nat := [1, 2][a]?.getD 0
def slot4 (a : Nat) : Nat := [0, 0, 1][a]?.getD 0
theorem exhibit_4 : both (deny (Whole 3 3 diff4)) (both (Exposes 3 3 2 diff4 view4)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view4 a) 3) (both (ltN (reply4 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff4 (reply4 a) (view4 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 3 2 diff4 view4 := by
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
def pool4_1 : Pool := After diff4 Start 0
def pool4_2 : Pool := After diff4 Start 1
private theorem lower4_2 : Safe 3 3 0 diff4 pool4_2 := by
  apply (base_law 3 3 diff4 pool4_2).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower4_1 : Safe 3 3 0 diff4 pool4_1 := by
  apply (base_law 3 3 diff4 pool4_1).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower4_0 : Safe 3 3 1 diff4 Start := by
  apply (choice_law 3 3 0 diff4 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower4_1
  rename_i x
  cases x
  case zero => exact lower4_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_4 : Minimum 3 3 2 diff4 view4 := by
  exact (positive_law 3 3 1 diff4 view4).mpr ⟨exhibit_4.2.1,lower4_0⟩
theorem report_4 : Report 3 4 given4 2 1 := by
  have checked : Indexing 4 forward4 inverse4 := by
    intro b h;change b<4 at h
    iterate 4
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 3 3 1 diff4 := by
    intro j b hj hi hb
    change 3≤j at hj;change j<4 at hi;change b<3 at hb
    iterate 3
      cases j
      case zero => omega
      rename_i j
    iterate 1
      cases j
      case zero =>
        iterate 3
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i j
    omega
  exact issue_law 3 3 1 forward4 inverse4 given4 2 (show 0<4 by decide)
    checked ⟨view4,claim_4⟩ rest

def forward5 (a : Nat) : Nat := [1, 2, 4, 0, 3][a]?.getD 0
def inverse5 (a : Nat) : Nat := [3, 0, 1, 4, 2][a]?.getD 0
def given5 (i b : Nat) : Bool := ([[false, false, false, false], [false, false, true, true], [false, false, false, true], [false, false, false, false], [false, false, true, false]][i]?.getD [])[b]?.getD false
def diff5 : Menu := Pull forward5 given5
def view5 (a : Nat) : Nat := [2, 3][a]?.getD 0
def reply5 (a : Nat) : Nat := [2, 1][a]?.getD 0
def slot5 (a : Nat) : Nat := [0, 1, 0][a]?.getD 0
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
def pool5_4 : Pool := After diff5 Start 2
def pool5_8 : Pool := After diff5 Start 3
private theorem lower5_8 : Safe 4 3 0 diff5 pool5_8 := by
  apply (base_law 4 3 diff5 pool5_8).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower5_4 : Safe 4 3 0 diff5 pool5_4 := by
  apply (base_law 4 3 diff5 pool5_4).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower5_0 : Safe 4 3 1 diff5 Start := by
  apply (choice_law 4 3 0 diff5 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower5_4
  rename_i x
  cases x
  case zero => exact lower5_8
  rename_i x
  omega
theorem claim_5 : Minimum 4 3 2 diff5 view5 := by
  exact (positive_law 4 3 1 diff5 view5).mpr ⟨exhibit_5.2.1,lower5_0⟩
theorem report_5 : Report 4 5 given5 2 2 := by
  have checked : Indexing 5 forward5 inverse5 := by
    intro b h;change b<5 at h
    iterate 5
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 4 3 2 diff5 := by
    intro j b hj hi hb
    change 3≤j at hj;change j<5 at hi;change b<4 at hb
    iterate 3
      cases j
      case zero => omega
      rename_i j
    iterate 2
      cases j
      case zero =>
        iterate 4
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i j
    omega
  exact issue_law 4 3 2 forward5 inverse5 given5 2 (show 0<5 by decide)
    checked ⟨view5,claim_5⟩ rest

def forward6 (a : Nat) : Nat := [0][a]?.getD 0
def inverse6 (a : Nat) : Nat := [0][a]?.getD 0
def given6 (i b : Nat) : Bool := ([[false, false, true]][i]?.getD [])[b]?.getD false
def diff6 : Menu := Pull forward6 given6
def view6 (a : Nat) : Nat := [2][a]?.getD 0
def reply6 (a : Nat) : Nat := [0][a]?.getD 0
def slot6 (a : Nat) : Nat := [0][a]?.getD 0
theorem exhibit_6 : both (deny (Whole 3 1 diff6)) (both (Exposes 3 1 1 diff6 view6)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view6 a) 3) (both (ltN (reply6 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff6 (reply6 a) (view6 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 1 1 diff6 view6 := by
    intro x hx; change x<1 at hx
    refine ⟨slot6 x,?_⟩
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
private theorem lower6_0 : Safe 3 1 0 diff6 Start := by
  apply (base_law 3 1 diff6 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_6 : Minimum 3 1 1 diff6 view6 := by
  exact (positive_law 3 1 0 diff6 view6).mpr ⟨exhibit_6.2.1,lower6_0⟩
theorem report_6 : Report 3 1 given6 1 0 := by
  have checked : Indexing 1 forward6 inverse6 := by
    intro b h;change b<1 at h
    iterate 1
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 3 1 0 diff6 := by
    intro j b hj hi hb
    change 1≤j at hj;change j<1 at hi;change b<3 at hb
    iterate 1
      cases j
      case zero => omega
      rename_i j
    omega
  exact issue_law 3 1 0 forward6 inverse6 given6 1 (show 0<1 by decide)
    checked ⟨view6,claim_6⟩ rest

def forward7 (a : Nat) : Nat := [2, 3, 0, 1, 4][a]?.getD 0
def inverse7 (a : Nat) : Nat := [2, 3, 0, 1, 4][a]?.getD 0
def given7 (i b : Nat) : Bool := ([[false, false], [false, false], [true, false], [false, true], [false, false]][i]?.getD [])[b]?.getD false
def diff7 : Menu := Pull forward7 given7
def view7 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply7 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot7 (a : Nat) : Nat := [0, 1][a]?.getD 0
theorem exhibit_7 : both (deny (Whole 2 2 diff7)) (both (Exposes 2 2 2 diff7 view7)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view7 a) 2) (both (ltN (reply7 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff7 (reply7 a) (view7 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 2 2 diff7 view7 := by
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
def pool7_1 : Pool := After diff7 Start 0
private theorem lower7_1 : Safe 2 2 0 diff7 pool7_1 := by
  apply (base_law 2 2 diff7 pool7_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower7_0 : Safe 2 2 1 diff7 Start := by
  apply (choice_law 2 2 0 diff7 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<2 at hx
  cases x
  case zero => exact lower7_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_7 : Minimum 2 2 2 diff7 view7 := by
  exact (positive_law 2 2 1 diff7 view7).mpr ⟨exhibit_7.2.1,lower7_0⟩
theorem report_7 : Report 2 5 given7 2 3 := by
  have checked : Indexing 5 forward7 inverse7 := by
    intro b h;change b<5 at h
    iterate 5
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 2 2 3 diff7 := by
    intro j b hj hi hb
    change 2≤j at hj;change j<5 at hi;change b<2 at hb
    iterate 2
      cases j
      case zero => omega
      rename_i j
    iterate 3
      cases j
      case zero =>
        iterate 2
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i j
    omega
  exact issue_law 2 2 3 forward7 inverse7 given7 2 (show 0<5 by decide)
    checked ⟨view7,claim_7⟩ rest

def forward8 (a : Nat) : Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 18][a]?.getD 0
def inverse8 (a : Nat) : Nat := [17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18][a]?.getD 0
def given8 (i b : Nat) : Bool := ([[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]][i]?.getD [])[b]?.getD false
def diff8 : Menu := Pull forward8 given8
def view8 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def reply8 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def slot8 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
theorem exhibit_8 : both (deny (Whole 17 17 diff8)) (both (Exposes 17 17 17 diff8 view8)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view8 a) 17) (both (ltN (reply8 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff8 (reply8 a) (view8 b)) (sameN a b))))))))) := by
  have fail : Exposes 17 17 17 diff8 view8 := by
    intro x hx; change x<17 at hx
    refine ⟨slot8 x,?_⟩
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
def pool8_1 : Pool := After diff8 Start 0
def pool8_3 : Pool := After diff8 pool8_1 1
def pool8_7 : Pool := After diff8 pool8_3 2
def pool8_15 : Pool := After diff8 pool8_7 3
def pool8_31 : Pool := After diff8 pool8_15 4
def pool8_63 : Pool := After diff8 pool8_31 5
def pool8_127 : Pool := After diff8 pool8_63 6
def pool8_255 : Pool := After diff8 pool8_127 7
def pool8_511 : Pool := After diff8 pool8_255 8
def pool8_1023 : Pool := After diff8 pool8_511 9
def pool8_2047 : Pool := After diff8 pool8_1023 10
def pool8_4095 : Pool := After diff8 pool8_2047 11
def pool8_8191 : Pool := After diff8 pool8_4095 12
def pool8_16383 : Pool := After diff8 pool8_8191 13
def pool8_32767 : Pool := After diff8 pool8_16383 14
def pool8_65535 : Pool := After diff8 pool8_32767 15
private theorem lower8_65535 : Safe 17 17 0 diff8 pool8_65535 := by
  apply (base_law 17 17 diff8 pool8_65535).mpr
  exact ⟨16,by unfold ltN;decide,rfl⟩
private theorem lower8_32767 : Safe 17 17 1 diff8 pool8_32767 := by
  apply (choice_law 17 17 0 diff8 pool8_32767).mpr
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
  case zero => exact lower8_65535
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower8_16383 : Safe 17 17 2 diff8 pool8_16383 := by
  apply (choice_law 17 17 1 diff8 pool8_16383).mpr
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
  case zero => exact lower8_32767
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower8_8191 : Safe 17 17 3 diff8 pool8_8191 := by
  apply (choice_law 17 17 2 diff8 pool8_8191).mpr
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
  case zero => exact lower8_16383
  rename_i x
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
private theorem lower8_4095 : Safe 17 17 4 diff8 pool8_4095 := by
  apply (choice_law 17 17 3 diff8 pool8_4095).mpr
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
  case zero => exact lower8_8191
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_2047 : Safe 17 17 5 diff8 pool8_2047 := by
  apply (choice_law 17 17 4 diff8 pool8_2047).mpr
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
  case zero => exact lower8_4095
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_1023 : Safe 17 17 6 diff8 pool8_1023 := by
  apply (choice_law 17 17 5 diff8 pool8_1023).mpr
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
  case zero => exact lower8_2047
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_511 : Safe 17 17 7 diff8 pool8_511 := by
  apply (choice_law 17 17 6 diff8 pool8_511).mpr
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
  case zero => exact lower8_1023
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_255 : Safe 17 17 8 diff8 pool8_255 := by
  apply (choice_law 17 17 7 diff8 pool8_255).mpr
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
  case zero => exact lower8_511
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_127 : Safe 17 17 9 diff8 pool8_127 := by
  apply (choice_law 17 17 8 diff8 pool8_127).mpr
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
  case zero => exact lower8_255
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_63 : Safe 17 17 10 diff8 pool8_63 := by
  apply (choice_law 17 17 9 diff8 pool8_63).mpr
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
  case zero => exact lower8_127
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_31 : Safe 17 17 11 diff8 pool8_31 := by
  apply (choice_law 17 17 10 diff8 pool8_31).mpr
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
  case zero => exact lower8_63
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_15 : Safe 17 17 12 diff8 pool8_15 := by
  apply (choice_law 17 17 11 diff8 pool8_15).mpr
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
  case zero => exact lower8_31
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_7 : Safe 17 17 13 diff8 pool8_7 := by
  apply (choice_law 17 17 12 diff8 pool8_7).mpr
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
  case zero => exact lower8_15
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_3 : Safe 17 17 14 diff8 pool8_3 := by
  apply (choice_law 17 17 13 diff8 pool8_3).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower8_7
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_1 : Safe 17 17 15 diff8 pool8_1 := by
  apply (choice_law 17 17 14 diff8 pool8_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower8_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower8_0 : Safe 17 17 16 diff8 Start := by
  apply (choice_law 17 17 15 diff8 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact lower8_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
theorem claim_8 : Minimum 17 17 17 diff8 view8 := by
  exact (positive_law 17 17 16 diff8 view8).mpr ⟨exhibit_8.2.1,lower8_0⟩
theorem report_8 : Report 17 19 given8 17 2 := by
  have checked : Indexing 19 forward8 inverse8 := by
    intro b h;change b<19 at h
    iterate 19
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 17 17 2 diff8 := by
    intro j b hj hi hb
    change 17≤j at hj;change j<19 at hi;change b<17 at hb
    iterate 17
      cases j
      case zero => omega
      rename_i j
    iterate 2
      cases j
      case zero =>
        iterate 17
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i j
    omega
  exact issue_law 17 17 2 forward8 inverse8 given8 17 (show 0<19 by decide)
    checked ⟨view8,claim_8⟩ rest

def forward9 (a : Nat) : Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62][a]?.getD 0
def inverse9 (a : Nat) : Nat := [32, 0, 33, 1, 34, 2, 35, 3, 36, 4, 37, 5, 38, 6, 39, 7, 40, 8, 41, 9, 42, 10, 43, 11, 44, 12, 45, 13, 46, 14, 47, 15, 48, 16, 49, 17, 50, 18, 51, 19, 52, 20, 53, 21, 54, 22, 55, 23, 56, 24, 57, 25, 58, 26, 59, 27, 60, 28, 61, 29, 62, 30, 63, 31][a]?.getD 0
def given9 (i b : Nat) : Bool := ([[false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true]][i]?.getD [])[b]?.getD false
def diff9 : Menu := Pull forward9 given9
def view9 (a : Nat) : Nat := [0][a]?.getD 0
def reply9 (a : Nat) : Nat := [0][a]?.getD 0
def slot9 (a : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][a]?.getD 0
theorem exhibit_9 : both (deny (Whole 1 32 diff9)) (both (Exposes 1 32 1 diff9 view9)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view9 a) 1) (both (ltN (reply9 a) 32)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff9 (reply9 a) (view9 b)) (sameN a b))))))))) := by
  have fail : Exposes 1 32 1 diff9 view9 := by
    intro x hx; change x<32 at hx
    refine ⟨slot9 x,?_⟩
    iterate 32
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
private theorem lower9_0 : Safe 1 32 0 diff9 Start := by
  apply (base_law 1 32 diff9 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_9 : Minimum 1 32 1 diff9 view9 := by
  exact (positive_law 1 32 0 diff9 view9).mpr ⟨exhibit_9.2.1,lower9_0⟩
theorem report_9 : Report 1 64 given9 1 32 := by
  have checked : Indexing 64 forward9 inverse9 := by
    intro b h;change b<64 at h
    iterate 64
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 1 32 32 diff9 := by
    intro j b hj hi hb
    change 32≤j at hj;change j<64 at hi;change b<1 at hb
    iterate 32
      cases j
      case zero => omega
      rename_i j
    iterate 32
      cases j
      case zero =>
        iterate 1
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i j
    omega
  exact issue_law 1 32 32 forward9 inverse9 given9 1 (show 0<64 by decide)
    checked ⟨view9,claim_9⟩ rest
