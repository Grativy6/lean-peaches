import Five

noncomputable section
namespace Branching
open Five Skip ProbeTree ExamplePrice

/-- The four available cuts, named in increasing order of level. -/
def first : Test := ⟨0.37,0.000080,by norm_num⟩
def fine : Test := ⟨0.41762375,0.625,by norm_num⟩
def middle : Test := ⟨0.7,0.000004,by norm_num⟩
def last : Test := ⟨1.0255,0.05,by norm_num⟩

def reader : ProbeTree.Tree Cell :=
  .ask middle
    (.ask first (.leaf .fifteen) (.ask fine (.leaf .big) (.leaf .small)))
    (.ask last (.leaf .sixteen) (.leaf .both))

def receipt : Cell → List Bool
  | .fifteen => [false,false]
  | .big => [false,true,false]
  | .small => [false,true,true]
  | .sixteen => [true,false]
  | .both => [true,true]

def cost : Cell → ℝ
  | .fifteen => 0.000084
  | .big | .small => 0.625084
  | .sixteen | .both => 0.050004

theorem left_test {p : Test} {x u : ℝ} (le : x ≤ u) (l : u < p.mark)
    (f : noise ≤ p.fee*(p.mark-u)^2) :
    bit p x = false ∧ clear p x := by
  refine ⟨decide_eq_false (not_lt.mpr (le.trans l.le)),?_⟩
  rw [clear,sub_sq_comm]
  exact f.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr l.le) (by linarith) 2) p.nonneg)

theorem right_test {p : Test} {x u : ℝ} (le : u ≤ x) (l : p.mark < u)
    (f : noise ≤ p.fee*(u-p.mark)^2) :
    bit p x = true ∧ clear p x := by
  refine ⟨decide_eq_true (l.trans_le le),?_⟩
  exact f.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr l.le) (by linarith) 2) p.nonneg)

theorem route {c : Cell} {x : ℝ} (h : region c x) :
    ok reader x ∧ eval reader x = c ∧ trail reader x = receipt c ∧ fees reader x = cost c := by
  cases c with
  | fifteen =>
    change 0.329 ≤ x ∧ x ≤ 0.330 at h
    obtain ⟨a,b⟩ := left_test (p:=middle) h.2 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨d,e⟩ := left_test (p:=first) h.2 (by norm_num [first]) (by norm_num [first,noise,kB])
    simp [reader,ok,eval,trail,fees,ProbeTree.next,receipt,cost,a,b,d,e]
    norm_num [middle,first]
  | big =>
    change 0.4174002 ≤ x ∧ x ≤ 0.4174343 at h
    obtain ⟨a,b⟩ := left_test (p:=middle) h.2 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨d,e⟩ := right_test (p:=first) h.1 (by norm_num [first]) (by norm_num [first,noise,kB])
    obtain ⟨f,g⟩ := left_test (p:=fine) h.2 (by norm_num [fine]) (by norm_num [fine,noise,kB])
    simp [reader,ok,eval,trail,fees,ProbeTree.next,receipt,cost,a,b,d,e,f,g]
    norm_num [middle,first,fine]
  | small =>
    change 0.4178132 ≤ x ∧ x ≤ 0.4178473 at h
    obtain ⟨a,b⟩ := left_test (p:=middle) h.2 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨d,e⟩ := right_test (p:=first) h.1 (by norm_num [first]) (by norm_num [first,noise,kB])
    obtain ⟨f,g⟩ := right_test (p:=fine) h.1 (by norm_num [fine]) (by norm_num [fine,noise,kB])
    simp [reader,ok,eval,trail,fees,ProbeTree.next,receipt,cost,a,b,d,e,f,g]
    norm_num [middle,first,fine]
  | sixteen =>
    change 1.023 ≤ x ∧ x ≤ 1.024 at h
    obtain ⟨a,b⟩ := right_test (p:=middle) h.1 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨d,e⟩ := left_test (p:=last) h.2 (by norm_num [last]) (by norm_num [last,noise,kB])
    simp [reader,ok,eval,trail,fees,ProbeTree.next,receipt,cost,a,b,d,e]
    norm_num [middle,last]
  | both =>
    change 1.027 ≤ x ∧ x ≤ 1.028 at h
    obtain ⟨a,b⟩ := right_test (p:=middle) h.1 (by norm_num [middle]) (by norm_num [middle,noise,kB])
    obtain ⟨d,e⟩ := right_test (p:=last) h.1 (by norm_num [last]) (by norm_num [last,noise,kB])
    simp [reader,ok,eval,trail,fees,ProbeTree.next,receipt,cost,a,b,d,e]
    norm_num [middle,last]

theorem prices (c : Cell) : cost c ≤ 0.625084 := by cases c <;> norm_num [cost]

theorem valid : certified cell reader := by
  intro m j x h
  obtain ⟨ok,ans,_,pay⟩ := route (within h)
  exact ⟨ok,by linarith only [pay,prices (cell m j),bank_floor m],ans⟩

theorem depth_three : ProbeTree.depth reader = 3 := by rfl

theorem classification {α : Type} (q : Mask → Bool → α) :
    (∃ t, certified q t) ↔ stable q := by
  constructor
  · rintro ⟨t,h⟩
    exact necessary h
  · intro h
    have c := relabeled valid (decode q)
    have e : (fun m j => decode q (cell m j)) = q :=
      funext fun m => funext fun j => collapse h m j
    exact ⟨_,e ▸ c⟩

end Branching
