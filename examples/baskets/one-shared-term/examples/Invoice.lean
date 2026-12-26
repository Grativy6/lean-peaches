import CommonTerms
open RunNames LineItems Shortest Withheld Redactions CommonTerms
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
theorem comparison_0 : Comparison 2 4 given0 2 2 := by
  exact CommonTerms.compare_law 2 4 given0 2 2 (show 0<4 by decide) report_0

def forward1 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def inverse1 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def given1 (i b : Nat) : Bool := ([[true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[b]?.getD false
def diff1 : Menu := Pull forward1 given1
def view1 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def reply1 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot1 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_1 : both (deny (Whole 3 3 diff1)) (both (Exposes 3 3 3 diff1 view1)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view1 a) 3) (both (ltN (reply1 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff1 (reply1 a) (view1 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 3 3 diff1 view1 := by
    intro x hx; change x<3 at hx
    refine ⟨slot1 x,?_⟩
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
def pool1_1 : Pool := After diff1 Start 0
def pool1_3 : Pool := After diff1 pool1_1 1
private theorem lower1_3 : Safe 3 3 0 diff1 pool1_3 := by
  apply (base_law 3 3 diff1 pool1_3).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower1_1 : Safe 3 3 1 diff1 pool1_1 := by
  apply (choice_law 3 3 0 diff1 pool1_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower1_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower1_0 : Safe 3 3 2 diff1 Start := by
  apply (choice_law 3 3 1 diff1 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower1_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_1 : Minimum 3 3 3 diff1 view1 := by
  exact (positive_law 3 3 2 diff1 view1).mpr ⟨exhibit_1.2.1,lower1_0⟩
theorem report_1 : Report 3 3 given1 3 0 := by
  have checked : Indexing 3 forward1 inverse1 := by
    intro b h;change b<3 at h
    iterate 3
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 3 3 0 diff1 := by
    intro j b hj hi hb
    change 3≤j at hj;change j<3 at hi;change b<3 at hb
    iterate 3
      cases j
      case zero => omega
      rename_i j
    omega
  exact issue_law 3 3 0 forward1 inverse1 given1 3 (show 0<3 by decide)
    checked ⟨view1,claim_1⟩ rest
theorem comparison_1 : Comparison 3 3 given1 3 0 := by
  exact CommonTerms.compare_law 3 3 given1 3 0 (show 0<3 by decide) report_1

def forward2 (a : Nat) : Nat := [0, 1][a]?.getD 0
def inverse2 (a : Nat) : Nat := [0, 1][a]?.getD 0
def given2 (i b : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[b]?.getD false
def diff2 : Menu := Pull forward2 given2
def view2 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply2 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot2 (a : Nat) : Nat := [0, 1][a]?.getD 0
theorem exhibit_2 : both (deny (Whole 2 2 diff2)) (both (Exposes 2 2 2 diff2 view2)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view2 a) 2) (both (ltN (reply2 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff2 (reply2 a) (view2 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 2 2 diff2 view2 := by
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
def pool2_1 : Pool := After diff2 Start 0
private theorem lower2_1 : Safe 2 2 0 diff2 pool2_1 := by
  apply (base_law 2 2 diff2 pool2_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower2_0 : Safe 2 2 1 diff2 Start := by
  apply (choice_law 2 2 0 diff2 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<2 at hx
  cases x
  case zero => exact lower2_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_2 : Minimum 2 2 2 diff2 view2 := by
  exact (positive_law 2 2 1 diff2 view2).mpr ⟨exhibit_2.2.1,lower2_0⟩
theorem report_2 : Report 2 2 given2 2 0 := by
  have checked : Indexing 2 forward2 inverse2 := by
    intro b h;change b<2 at h
    iterate 2
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 2 2 0 diff2 := by
    intro j b hj hi hb
    change 2≤j at hj;change j<2 at hi;change b<2 at hb
    iterate 2
      cases j
      case zero => omega
      rename_i j
    omega
  exact issue_law 2 2 0 forward2 inverse2 given2 2 (show 0<2 by decide)
    checked ⟨view2,claim_2⟩ rest
theorem comparison_2 : Comparison 2 2 given2 2 0 := by
  exact CommonTerms.compare_law 2 2 given2 2 0 (show 0<2 by decide) report_2

def forward3 (a : Nat) : Nat := [0, 1][a]?.getD 0
def inverse3 (a : Nat) : Nat := [0, 1][a]?.getD 0
def given3 (i b : Nat) : Bool := ([[], []][i]?.getD [])[b]?.getD false
def diff3 : Menu := Pull forward3 given3
def view3 (a : Nat) : Nat := [][a]?.getD 0
def reply3 (a : Nat) : Nat := [][a]?.getD 0
def slot3 (a : Nat) : Nat := [][a]?.getD 0
theorem exhibit_3 : both (deny (Whole 0 0 diff3)) (both (Exposes 0 0 0 diff3 view3)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view3 a) 0) (both (ltN (reply3 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))) := by
  have fail : Exposes 0 0 0 diff3 view3 := by
    intro x hx; change x<0 at hx
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<0 at ha
    omega
theorem claim_3 : Minimum 0 0 0 diff3 view3 := by
  exact (Shortest.empty_law 0 0 diff3 view3).mpr rfl
theorem report_3 : Report 0 2 given3 0 2 := by
  have checked : Indexing 2 forward3 inverse3 := by
    intro b h;change b<2 at h
    iterate 2
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 0 0 2 diff3 := by
    intro j b hj hi hb
    change 0≤j at hj;change j<2 at hi;change b<0 at hb
    iterate 2
      cases j
      case zero =>
        omega
      rename_i j
    omega
  exact issue_law 0 0 2 forward3 inverse3 given3 0 (show 0<2 by decide)
    checked ⟨view3,claim_3⟩ rest
theorem comparison_3 : Comparison 0 2 given3 0 2 := by
  exact CommonTerms.compare_law 0 2 given3 0 2 (show 0<2 by decide) report_3

def forward4 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def inverse4 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def given4 (i b : Nat) : Bool := ([[false, false, false], [false, false, false], [false, false, false]][i]?.getD [])[b]?.getD false
def diff4 : Menu := Pull forward4 given4
def view4 (a : Nat) : Nat := [][a]?.getD 0
def reply4 (a : Nat) : Nat := [][a]?.getD 0
def slot4 (a : Nat) : Nat := [][a]?.getD 0
theorem exhibit_4 : both (deny (Whole 3 0 diff4)) (both (Exposes 3 0 0 diff4 view4)
    (allN (fun a => implies (ltN a 0)
      (both (ltN (view4 a) 3) (both (ltN (reply4 a) 0)
        (allN (fun b => implies (ltN b 0)
          (eqB (diff4 (reply4 a) (view4 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 0 0 diff4 view4 := by
    intro x hx; change x<0 at hx
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<0 at ha
    omega
theorem claim_4 : Minimum 3 0 0 diff4 view4 := by
  exact (Shortest.empty_law 3 0 diff4 view4).mpr rfl
theorem report_4 : Report 3 3 given4 0 3 := by
  have checked : Indexing 3 forward4 inverse4 := by
    intro b h;change b<3 at h
    iterate 3
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 3 0 3 diff4 := by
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
  exact issue_law 3 0 3 forward4 inverse4 given4 0 (show 0<3 by decide)
    checked ⟨view4,claim_4⟩ rest
theorem comparison_4 : Comparison 3 3 given4 0 3 := by
  exact CommonTerms.compare_law 3 3 given4 0 3 (show 0<3 by decide) report_4

def forward5 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0
def inverse5 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0
def given5 (i b : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true], [false, false, false]][i]?.getD [])[b]?.getD false
def diff5 : Menu := Pull forward5 given5
def view5 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply5 (a : Nat) : Nat := [1, 2][a]?.getD 0
def slot5 (a : Nat) : Nat := [0, 0, 1][a]?.getD 0
theorem exhibit_5 : both (deny (Whole 3 3 diff5)) (both (Exposes 3 3 2 diff5 view5)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view5 a) 3) (both (ltN (reply5 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff5 (reply5 a) (view5 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 3 2 diff5 view5 := by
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
def pool5_1 : Pool := After diff5 Start 0
def pool5_2 : Pool := After diff5 Start 1
private theorem lower5_2 : Safe 3 3 0 diff5 pool5_2 := by
  apply (base_law 3 3 diff5 pool5_2).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower5_1 : Safe 3 3 0 diff5 pool5_1 := by
  apply (base_law 3 3 diff5 pool5_1).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower5_0 : Safe 3 3 1 diff5 Start := by
  apply (choice_law 3 3 0 diff5 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower5_1
  rename_i x
  cases x
  case zero => exact lower5_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_5 : Minimum 3 3 2 diff5 view5 := by
  exact (positive_law 3 3 1 diff5 view5).mpr ⟨exhibit_5.2.1,lower5_0⟩
theorem report_5 : Report 3 4 given5 2 1 := by
  have checked : Indexing 4 forward5 inverse5 := by
    intro b h;change b<4 at h
    iterate 4
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 3 3 1 diff5 := by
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
  exact issue_law 3 3 1 forward5 inverse5 given5 2 (show 0<4 by decide)
    checked ⟨view5,claim_5⟩ rest
theorem comparison_5 : Comparison 3 4 given5 2 1 := by
  exact CommonTerms.compare_law 3 4 given5 2 1 (show 0<4 by decide) report_5

def forward6 (a : Nat) : Nat := [1, 2, 4, 0, 3][a]?.getD 0
def inverse6 (a : Nat) : Nat := [3, 0, 1, 4, 2][a]?.getD 0
def given6 (i b : Nat) : Bool := ([[false, false, false, false], [false, false, true, true], [false, false, false, true], [false, false, false, false], [false, false, true, false]][i]?.getD [])[b]?.getD false
def diff6 : Menu := Pull forward6 given6
def view6 (a : Nat) : Nat := [2, 3][a]?.getD 0
def reply6 (a : Nat) : Nat := [2, 1][a]?.getD 0
def slot6 (a : Nat) : Nat := [0, 1, 0][a]?.getD 0
theorem exhibit_6 : both (deny (Whole 4 3 diff6)) (both (Exposes 4 3 2 diff6 view6)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view6 a) 4) (both (ltN (reply6 a) 3)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff6 (reply6 a) (view6 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 2 diff6 view6 := by
    intro x hx; change x<3 at hx
    refine ⟨slot6 x,?_⟩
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
def pool6_4 : Pool := After diff6 Start 2
def pool6_8 : Pool := After diff6 Start 3
private theorem lower6_8 : Safe 4 3 0 diff6 pool6_8 := by
  apply (base_law 4 3 diff6 pool6_8).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower6_4 : Safe 4 3 0 diff6 pool6_4 := by
  apply (base_law 4 3 diff6 pool6_4).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower6_0 : Safe 4 3 1 diff6 Start := by
  apply (choice_law 4 3 0 diff6 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower6_4
  rename_i x
  cases x
  case zero => exact lower6_8
  rename_i x
  omega
theorem claim_6 : Minimum 4 3 2 diff6 view6 := by
  exact (positive_law 4 3 1 diff6 view6).mpr ⟨exhibit_6.2.1,lower6_0⟩
theorem report_6 : Report 4 5 given6 2 2 := by
  have checked : Indexing 5 forward6 inverse6 := by
    intro b h;change b<5 at h
    iterate 5
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 4 3 2 diff6 := by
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
  exact issue_law 4 3 2 forward6 inverse6 given6 2 (show 0<5 by decide)
    checked ⟨view6,claim_6⟩ rest
theorem comparison_6 : Comparison 4 5 given6 2 2 := by
  exact CommonTerms.compare_law 4 5 given6 2 2 (show 0<5 by decide) report_6

def forward7 (a : Nat) : Nat := [0][a]?.getD 0
def inverse7 (a : Nat) : Nat := [0][a]?.getD 0
def given7 (i b : Nat) : Bool := ([[false, false, true]][i]?.getD [])[b]?.getD false
def diff7 : Menu := Pull forward7 given7
def view7 (a : Nat) : Nat := [2][a]?.getD 0
def reply7 (a : Nat) : Nat := [0][a]?.getD 0
def slot7 (a : Nat) : Nat := [0][a]?.getD 0
theorem exhibit_7 : both (deny (Whole 3 1 diff7)) (both (Exposes 3 1 1 diff7 view7)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view7 a) 3) (both (ltN (reply7 a) 1)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff7 (reply7 a) (view7 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 1 1 diff7 view7 := by
    intro x hx; change x<1 at hx
    refine ⟨slot7 x,?_⟩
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
private theorem lower7_0 : Safe 3 1 0 diff7 Start := by
  apply (base_law 3 1 diff7 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_7 : Minimum 3 1 1 diff7 view7 := by
  exact (positive_law 3 1 0 diff7 view7).mpr ⟨exhibit_7.2.1,lower7_0⟩
theorem report_7 : Report 3 1 given7 1 0 := by
  have checked : Indexing 1 forward7 inverse7 := by
    intro b h;change b<1 at h
    iterate 1
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 3 1 0 diff7 := by
    intro j b hj hi hb
    change 1≤j at hj;change j<1 at hi;change b<3 at hb
    iterate 1
      cases j
      case zero => omega
      rename_i j
    omega
  exact issue_law 3 1 0 forward7 inverse7 given7 1 (show 0<1 by decide)
    checked ⟨view7,claim_7⟩ rest
theorem comparison_7 : Comparison 3 1 given7 1 0 := by
  exact CommonTerms.compare_law 3 1 given7 1 0 (show 0<1 by decide) report_7

def forward8 (a : Nat) : Nat := [2, 3, 0, 1, 4][a]?.getD 0
def inverse8 (a : Nat) : Nat := [2, 3, 0, 1, 4][a]?.getD 0
def given8 (i b : Nat) : Bool := ([[false, false], [false, false], [true, false], [false, true], [false, false]][i]?.getD [])[b]?.getD false
def diff8 : Menu := Pull forward8 given8
def view8 (a : Nat) : Nat := [0, 1][a]?.getD 0
def reply8 (a : Nat) : Nat := [0, 1][a]?.getD 0
def slot8 (a : Nat) : Nat := [0, 1][a]?.getD 0
theorem exhibit_8 : both (deny (Whole 2 2 diff8)) (both (Exposes 2 2 2 diff8 view8)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view8 a) 2) (both (ltN (reply8 a) 2)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff8 (reply8 a) (view8 b)) (sameN a b))))))))) := by
  have fail : Exposes 2 2 2 diff8 view8 := by
    intro x hx; change x<2 at hx
    refine ⟨slot8 x,?_⟩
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
def pool8_1 : Pool := After diff8 Start 0
private theorem lower8_1 : Safe 2 2 0 diff8 pool8_1 := by
  apply (base_law 2 2 diff8 pool8_1).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower8_0 : Safe 2 2 1 diff8 Start := by
  apply (choice_law 2 2 0 diff8 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<2 at hx
  cases x
  case zero => exact lower8_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_8 : Minimum 2 2 2 diff8 view8 := by
  exact (positive_law 2 2 1 diff8 view8).mpr ⟨exhibit_8.2.1,lower8_0⟩
theorem report_8 : Report 2 5 given8 2 3 := by
  have checked : Indexing 5 forward8 inverse8 := by
    intro b h;change b<5 at h
    iterate 5
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 2 2 3 diff8 := by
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
  exact issue_law 2 2 3 forward8 inverse8 given8 2 (show 0<5 by decide)
    checked ⟨view8,claim_8⟩ rest
theorem comparison_8 : Comparison 2 5 given8 2 3 := by
  exact CommonTerms.compare_law 2 5 given8 2 3 (show 0<5 by decide) report_8

def forward9 (a : Nat) : Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 18][a]?.getD 0
def inverse9 (a : Nat) : Nat := [17, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18][a]?.getD 0
def given9 (i b : Nat) : Bool := ([[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]][i]?.getD [])[b]?.getD false
def diff9 : Menu := Pull forward9 given9
def view9 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def reply9 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def slot9 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
theorem exhibit_9 : both (deny (Whole 17 17 diff9)) (both (Exposes 17 17 17 diff9 view9)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view9 a) 17) (both (ltN (reply9 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff9 (reply9 a) (view9 b)) (sameN a b))))))))) := by
  have fail : Exposes 17 17 17 diff9 view9 := by
    intro x hx; change x<17 at hx
    refine ⟨slot9 x,?_⟩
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
def pool9_1 : Pool := After diff9 Start 0
def pool9_3 : Pool := After diff9 pool9_1 1
def pool9_7 : Pool := After diff9 pool9_3 2
def pool9_15 : Pool := After diff9 pool9_7 3
def pool9_31 : Pool := After diff9 pool9_15 4
def pool9_63 : Pool := After diff9 pool9_31 5
def pool9_127 : Pool := After diff9 pool9_63 6
def pool9_255 : Pool := After diff9 pool9_127 7
def pool9_511 : Pool := After diff9 pool9_255 8
def pool9_1023 : Pool := After diff9 pool9_511 9
def pool9_2047 : Pool := After diff9 pool9_1023 10
def pool9_4095 : Pool := After diff9 pool9_2047 11
def pool9_8191 : Pool := After diff9 pool9_4095 12
def pool9_16383 : Pool := After diff9 pool9_8191 13
def pool9_32767 : Pool := After diff9 pool9_16383 14
def pool9_65535 : Pool := After diff9 pool9_32767 15
private theorem lower9_65535 : Safe 17 17 0 diff9 pool9_65535 := by
  apply (base_law 17 17 diff9 pool9_65535).mpr
  exact ⟨16,by unfold ltN;decide,rfl⟩
private theorem lower9_32767 : Safe 17 17 1 diff9 pool9_32767 := by
  apply (choice_law 17 17 0 diff9 pool9_32767).mpr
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
  case zero => exact lower9_65535
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower9_16383 : Safe 17 17 2 diff9 pool9_16383 := by
  apply (choice_law 17 17 1 diff9 pool9_16383).mpr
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
  case zero => exact lower9_32767
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower9_8191 : Safe 17 17 3 diff9 pool9_8191 := by
  apply (choice_law 17 17 2 diff9 pool9_8191).mpr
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
  case zero => exact lower9_16383
  rename_i x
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
private theorem lower9_4095 : Safe 17 17 4 diff9 pool9_4095 := by
  apply (choice_law 17 17 3 diff9 pool9_4095).mpr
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
  case zero => exact lower9_8191
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_2047 : Safe 17 17 5 diff9 pool9_2047 := by
  apply (choice_law 17 17 4 diff9 pool9_2047).mpr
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
  case zero => exact lower9_4095
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_1023 : Safe 17 17 6 diff9 pool9_1023 := by
  apply (choice_law 17 17 5 diff9 pool9_1023).mpr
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
  case zero => exact lower9_2047
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_511 : Safe 17 17 7 diff9 pool9_511 := by
  apply (choice_law 17 17 6 diff9 pool9_511).mpr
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
  case zero => exact lower9_1023
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_255 : Safe 17 17 8 diff9 pool9_255 := by
  apply (choice_law 17 17 7 diff9 pool9_255).mpr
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
  case zero => exact lower9_511
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_127 : Safe 17 17 9 diff9 pool9_127 := by
  apply (choice_law 17 17 8 diff9 pool9_127).mpr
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
  case zero => exact lower9_255
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_63 : Safe 17 17 10 diff9 pool9_63 := by
  apply (choice_law 17 17 9 diff9 pool9_63).mpr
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
  case zero => exact lower9_127
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_31 : Safe 17 17 11 diff9 pool9_31 := by
  apply (choice_law 17 17 10 diff9 pool9_31).mpr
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
  case zero => exact lower9_63
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_15 : Safe 17 17 12 diff9 pool9_15 := by
  apply (choice_law 17 17 11 diff9 pool9_15).mpr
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
  case zero => exact lower9_31
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_7 : Safe 17 17 13 diff9 pool9_7 := by
  apply (choice_law 17 17 12 diff9 pool9_7).mpr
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
  case zero => exact lower9_15
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_3 : Safe 17 17 14 diff9 pool9_3 := by
  apply (choice_law 17 17 13 diff9 pool9_3).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower9_7
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_1 : Safe 17 17 15 diff9 pool9_1 := by
  apply (choice_law 17 17 14 diff9 pool9_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower9_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower9_0 : Safe 17 17 16 diff9 Start := by
  apply (choice_law 17 17 15 diff9 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact lower9_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
theorem claim_9 : Minimum 17 17 17 diff9 view9 := by
  exact (positive_law 17 17 16 diff9 view9).mpr ⟨exhibit_9.2.1,lower9_0⟩
theorem report_9 : Report 17 19 given9 17 2 := by
  have checked : Indexing 19 forward9 inverse9 := by
    intro b h;change b<19 at h
    iterate 19
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 17 17 2 diff9 := by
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
  exact issue_law 17 17 2 forward9 inverse9 given9 17 (show 0<19 by decide)
    checked ⟨view9,claim_9⟩ rest
theorem comparison_9 : Comparison 17 19 given9 17 2 := by
  exact CommonTerms.compare_law 17 19 given9 17 2 (show 0<19 by decide) report_9

def forward10 (a : Nat) : Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62][a]?.getD 0
def inverse10 (a : Nat) : Nat := [32, 0, 33, 1, 34, 2, 35, 3, 36, 4, 37, 5, 38, 6, 39, 7, 40, 8, 41, 9, 42, 10, 43, 11, 44, 12, 45, 13, 46, 14, 47, 15, 48, 16, 49, 17, 50, 18, 51, 19, 52, 20, 53, 21, 54, 22, 55, 23, 56, 24, 57, 25, 58, 26, 59, 27, 60, 28, 61, 29, 62, 30, 63, 31][a]?.getD 0
def given10 (i b : Nat) : Bool := ([[false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true], [false], [true]][i]?.getD [])[b]?.getD false
def diff10 : Menu := Pull forward10 given10
def view10 (a : Nat) : Nat := [0][a]?.getD 0
def reply10 (a : Nat) : Nat := [0][a]?.getD 0
def slot10 (a : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][a]?.getD 0
theorem exhibit_10 : both (deny (Whole 1 32 diff10)) (both (Exposes 1 32 1 diff10 view10)
    (allN (fun a => implies (ltN a 1)
      (both (ltN (view10 a) 1) (both (ltN (reply10 a) 32)
        (allN (fun b => implies (ltN b 1)
          (eqB (diff10 (reply10 a) (view10 b)) (sameN a b))))))))) := by
  have fail : Exposes 1 32 1 diff10 view10 := by
    intro x hx; change x<32 at hx
    refine ⟨slot10 x,?_⟩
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
private theorem lower10_0 : Safe 1 32 0 diff10 Start := by
  apply (base_law 1 32 diff10 Start).mpr
  exact ⟨0,by unfold ltN;decide,rfl⟩
theorem claim_10 : Minimum 1 32 1 diff10 view10 := by
  exact (positive_law 1 32 0 diff10 view10).mpr ⟨exhibit_10.2.1,lower10_0⟩
theorem report_10 : Report 1 64 given10 1 32 := by
  have checked : Indexing 64 forward10 inverse10 := by
    intro b h;change b<64 at h
    iterate 64
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 1 32 32 diff10 := by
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
  exact issue_law 1 32 32 forward10 inverse10 given10 1 (show 0<64 by decide)
    checked ⟨view10,claim_10⟩ rest
theorem comparison_10 : Comparison 1 64 given10 1 32 := by
  exact CommonTerms.compare_law 1 64 given10 1 32 (show 0<64 by decide) report_10

def forward11 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def inverse11 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def given11 (i b : Nat) : Bool := ([[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]][i]?.getD [])[b]?.getD false
def diff11 : Menu := Pull forward11 given11
def view11 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def reply11 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
def slot11 (a : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][a]?.getD 0
theorem exhibit_11 : both (deny (Whole 17 17 diff11)) (both (Exposes 17 17 17 diff11 view11)
    (allN (fun a => implies (ltN a 17)
      (both (ltN (view11 a) 17) (both (ltN (reply11 a) 17)
        (allN (fun b => implies (ltN b 17)
          (eqB (diff11 (reply11 a) (view11 b)) (sameN a b))))))))) := by
  have fail : Exposes 17 17 17 diff11 view11 := by
    intro x hx; change x<17 at hx
    refine ⟨slot11 x,?_⟩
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
def pool11_1 : Pool := After diff11 Start 0
def pool11_3 : Pool := After diff11 pool11_1 1
def pool11_7 : Pool := After diff11 pool11_3 2
def pool11_15 : Pool := After diff11 pool11_7 3
def pool11_31 : Pool := After diff11 pool11_15 4
def pool11_63 : Pool := After diff11 pool11_31 5
def pool11_127 : Pool := After diff11 pool11_63 6
def pool11_255 : Pool := After diff11 pool11_127 7
def pool11_511 : Pool := After diff11 pool11_255 8
def pool11_1023 : Pool := After diff11 pool11_511 9
def pool11_2047 : Pool := After diff11 pool11_1023 10
def pool11_4095 : Pool := After diff11 pool11_2047 11
def pool11_8191 : Pool := After diff11 pool11_4095 12
def pool11_16383 : Pool := After diff11 pool11_8191 13
def pool11_32767 : Pool := After diff11 pool11_16383 14
def pool11_65535 : Pool := After diff11 pool11_32767 15
private theorem lower11_65535 : Safe 17 17 0 diff11 pool11_65535 := by
  apply (base_law 17 17 diff11 pool11_65535).mpr
  exact ⟨16,by unfold ltN;decide,rfl⟩
private theorem lower11_32767 : Safe 17 17 1 diff11 pool11_32767 := by
  apply (choice_law 17 17 0 diff11 pool11_32767).mpr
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
  case zero => exact lower11_65535
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower11_16383 : Safe 17 17 2 diff11 pool11_16383 := by
  apply (choice_law 17 17 1 diff11 pool11_16383).mpr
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
  case zero => exact lower11_32767
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower11_8191 : Safe 17 17 3 diff11 pool11_8191 := by
  apply (choice_law 17 17 2 diff11 pool11_8191).mpr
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
  case zero => exact lower11_16383
  rename_i x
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
private theorem lower11_4095 : Safe 17 17 4 diff11 pool11_4095 := by
  apply (choice_law 17 17 3 diff11 pool11_4095).mpr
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
  case zero => exact lower11_8191
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_2047 : Safe 17 17 5 diff11 pool11_2047 := by
  apply (choice_law 17 17 4 diff11 pool11_2047).mpr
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
  case zero => exact lower11_4095
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_1023 : Safe 17 17 6 diff11 pool11_1023 := by
  apply (choice_law 17 17 5 diff11 pool11_1023).mpr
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
  case zero => exact lower11_2047
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_511 : Safe 17 17 7 diff11 pool11_511 := by
  apply (choice_law 17 17 6 diff11 pool11_511).mpr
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
  case zero => exact lower11_1023
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_255 : Safe 17 17 8 diff11 pool11_255 := by
  apply (choice_law 17 17 7 diff11 pool11_255).mpr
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
  case zero => exact lower11_511
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_127 : Safe 17 17 9 diff11 pool11_127 := by
  apply (choice_law 17 17 8 diff11 pool11_127).mpr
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
  case zero => exact lower11_255
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_63 : Safe 17 17 10 diff11 pool11_63 := by
  apply (choice_law 17 17 9 diff11 pool11_63).mpr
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
  case zero => exact lower11_127
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_31 : Safe 17 17 11 diff11 pool11_31 := by
  apply (choice_law 17 17 10 diff11 pool11_31).mpr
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
  case zero => exact lower11_63
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_15 : Safe 17 17 12 diff11 pool11_15 := by
  apply (choice_law 17 17 11 diff11 pool11_15).mpr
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
  case zero => exact lower11_31
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_7 : Safe 17 17 13 diff11 pool11_7 := by
  apply (choice_law 17 17 12 diff11 pool11_7).mpr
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
  case zero => exact lower11_15
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_3 : Safe 17 17 14 diff11 pool11_3 := by
  apply (choice_law 17 17 13 diff11 pool11_3).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower11_7
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_1 : Safe 17 17 15 diff11 pool11_1 := by
  apply (choice_law 17 17 14 diff11 pool11_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower11_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
private theorem lower11_0 : Safe 17 17 16 diff11 Start := by
  apply (choice_law 17 17 15 diff11 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<17 at hx
  cases x
  case zero => exact lower11_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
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
theorem claim_11 : Minimum 17 17 17 diff11 view11 := by
  exact (positive_law 17 17 16 diff11 view11).mpr ⟨exhibit_11.2.1,lower11_0⟩
theorem report_11 : Report 17 17 given11 17 0 := by
  have checked : Indexing 17 forward11 inverse11 := by
    intro b h;change b<17 at h
    iterate 17
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 17 17 0 diff11 := by
    intro j b hj hi hb
    change 17≤j at hj;change j<17 at hi;change b<17 at hb
    iterate 17
      cases j
      case zero => omega
      rename_i j
    omega
  exact issue_law 17 17 0 forward11 inverse11 given11 17 (show 0<17 by decide)
    checked ⟨view11,claim_11⟩ rest
theorem comparison_11 : Comparison 17 17 given11 17 0 := by
  exact CommonTerms.compare_law 17 17 given11 17 0 (show 0<17 by decide) report_11
