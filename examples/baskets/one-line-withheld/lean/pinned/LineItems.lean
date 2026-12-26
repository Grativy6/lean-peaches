import RunNames

/-! A line may be inspected with other lines. A quote has to agree on
    the whole view to pass. Repeated choices and blank slots are allowed. -/
namespace LineItems
open RunNames

abbrev Menu := Nat → Nat → Bool
abbrev View := Nat → Nat
def allMenu (p : Menu → Prop) := ∀ d,p d
def someMenu (p : Menu → Prop) := ∃ d,p d
def someN (p : Nat → Prop) := ∃ i,p i
def either (p q : Prop) := p ∨ q
def least (a b : Nat) := min a b

def Miss : Menu → Nat → Nat → Prop :=
fun d i x => eqB (d i x) lit

def Whole : Nat → Nat → Menu → Prop :=
fun t m d => someN (fun i => both (ltN i m)
  (allN (fun x => implies (ltN x t) (eqB (d i x) off))))

def Dirty : Nat → Nat → Menu → Prop :=
fun t m d => allN (fun i => implies (ltN i m)
  (someN (fun x => both (ltN x t) (Miss d i x))))

def FitsView : Nat → Nat → Menu → View → Nat → Prop :=
fun t k d w i => allN (fun a => implies (ltN a k)
  (implies (ltN (w a) t) (eqB (d i (w a)) off)))

def Hit : Nat → Nat → Menu → View → Nat → Prop :=
fun t k d w i => someN (fun a => both (ltN a k)
  (both (ltN (w a) t) (Miss d i (w a))))

def Exposes : Nat → Nat → Nat → Menu → View → Prop :=
fun t m k d w => allN (fun i => implies (ltN i m) (Hit t k d w i))

def Passes : Nat → Nat → Nat → Menu → Prop :=
fun t m k d => allMap (fun w => someN (fun i => both (ltN i m)
  (FitsView t k d w i)))

def Gap : Nat → Nat → Nat → Menu → Prop :=
fun t m k d => both (Passes t m k d) (deny (Whole t m d))

def Apart : Nat → Nat → Menu → Prop :=
fun t m d => allN (fun i => allN (fun j => allN (fun x =>
  implies (ltN i m) (implies (ltN j m) (implies (ltN x t)
    (implies (Miss d i x) (implies (Miss d j x) (eqN i j))))))))

def OnlyHere : Nat → Menu → Nat → Nat → Prop :=
fun t d i x => both (Miss d i x) (allN (fun y => implies (ltN y t)
  (implies (Miss d i y) (eqN y x))))

def Dedicated : Nat → Nat → Menu → Prop :=
fun t m d => allN (fun x => implies (ltN x t)
  (someN (fun i => both (ltN i m) (OnlyHere t d i x))))

def Permutation : Nat → Menu → Prop :=
fun t d => both (both (Dirty t t d) (Apart t t d))
  (both (allN (fun x => implies (ltN x t) (someN (fun i => both (ltN i t) (Miss d i x)))))
    (allN (fun i => allN (fun x => allN (fun y =>
      implies (ltN i t) (implies (ltN x t) (implies (ltN y t)
        (implies (Miss d i x) (implies (Miss d i y) (eqN x y))))))))))

def Omit : Nat → Nat → View :=
fun k j a => choose (sameN a j) k a

def Demo : Nat → Menu :=
fun k i x => sameN (least i k) x

def Sufficient : Nat → Nat → Nat → Prop :=
fun t m k => allMenu (fun d => iffP (Passes t m k d) (Whole t m d))

def WholeLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d =>
  iffP (deny (Whole t m d)) (Dirty t m d))))

def ViewLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allMap (fun w =>
  iffP (deny (someN (fun i => both (ltN i m) (FitsView t k d w i))))
    (Exposes t m k d w))))))

def ItemLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d =>
  implies (Gap t m k d) (ltN k t)))))

def QuoteLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d =>
  implies (Gap t m k d) (ltN k m)))))

def SharingLaw : Prop :=
allN (fun t => allN (fun k => allMenu (fun d =>
  implies (Gap t (successor k) k d) (Apart t (successor k) d))))

def DisjointLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d =>
  implies (ltN k m) (implies (Apart t m d) (Passes t m k d))))))

def MinimalLaw : Prop :=
allN (fun t => allN (fun k => allMenu (fun d =>
  iffP (Gap t (successor k) k d)
    (both (Dirty t (successor k) d) (Apart t (successor k) d)))))

def ItemsLaw : Prop :=
allN (fun m => allN (fun k => allMenu (fun d =>
  iffP (Gap (successor k) m k d)
    (both (Dirty (successor k) m d) (Dedicated (successor k) m d)))))

def SquareLaw : Prop :=
allN (fun k => allMenu (fun d =>
  iffP (Gap (successor k) (successor k) k d) (Permutation (successor k) d)))

def BuildLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k =>
  implies (ltN k t) (implies (ltN k m) (Gap t m k (Demo k))))))

def PriceLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k =>
  iffP (someMenu (fun d => Gap t m k d)) (both (ltN k t) (ltN k m)))))

def ThresholdLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k =>
  iffP (Sufficient t m k) (leN (least t m) k))))

def ZeroLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d =>
  iffP (Passes t m zero d) (ltN zero m))))

private theorem cannot {b : Bool} (h : b=false) (e : b=true) : False :=
  Bool.noConfusion (h.symm.trans e)

private theorem choose_all {r : Nat} {p : Nat → Nat → Prop}
    (h : ∀ j,j<r → ∃ x,p j x) : ∃ f : View, ∀ j,j<r → p j (f j) := by
  induction r with
  | zero => exact ⟨id,fun _ u => (Nat.not_lt_zero _ u).elim⟩
  | succ r ih =>
    obtain ⟨g,a⟩ := ih (fun j e => h j (Nat.lt_succ_of_lt e))
    obtain ⟨x,b⟩ := h r (Nat.lt_succ_self r)
    refine ⟨fun k => if k=r then x else g k,?_⟩
    intro k hk
    by_cases eq : k=r
    · subst k;simpa using b
    · simpa [eq] using a k (by omega)

theorem whole_law : WholeLaw := by
  intro t m d
  constructor
  · intro bad i hi
    apply Classical.byContradiction
    intro none
    refine bad ⟨i,hi,?_⟩
    intro x hx
    cases e : d i x
    · rfl
    · exact (none ⟨x,hx,e⟩).elim
  · rintro dirty ⟨i,hi,h⟩
    obtain ⟨x,hx,e⟩ := dirty i hi
    exact cannot (h x hx) e

theorem view_law : ViewLaw := by
  intro t m k d w
  constructor
  · intro no i hi
    apply Classical.byContradiction
    intro absent
    refine no ⟨i,hi,?_⟩
    intro a ha h
    cases e : d i (w a)
    · rfl
    · exact (absent ⟨a,ha,h,e⟩).elim
  · rintro fail ⟨i,hi,u⟩
    obtain ⟨a,ha,l,h⟩ := fail _ hi
    exact cannot (u a ha l) h

theorem item_law : ItemLaw := by
  rintro t m k d ⟨ok,fail⟩
  by_cases h : k<t
  · exact h
  · obtain ⟨i,hi,e⟩ := ok id
    exact (fail ⟨i,hi,fun x hx => e x (Nat.lt_of_lt_of_le hx (Nat.le_of_not_gt h)) hx⟩).elim

private theorem selected {t m : Nat} {d : Menu} (bad : ¬Whole t m d) :
    ∃ v : View,∀ i,i<m → v i<t ∧ Miss d i (v i) :=
  choose_all (p:=fun i x => x<t ∧ Miss d i x) ((whole_law t m d).mp bad)

theorem quote_law : QuoteLaw := by
  rintro t m k d ⟨ok,bad⟩
  obtain ⟨v,p⟩ := selected bad
  obtain ⟨i,h,e⟩ := ok v
  by_cases z : k<m
  · exact z
  · exact (cannot (e i (Nat.lt_of_lt_of_le h (Nat.le_of_not_gt z)) (p i h).1)
        (p i h).2).elim

private theorem omitted {k j y : Nat} (h : y<k+1) (u : j<k+1) (ne : y≠j) :
    ∃ a,a<k ∧ Omit k j a=y := by
  by_cases b : y=k
  · exact ⟨j,by omega,by simp [Omit,choose,sameN,b]⟩
  · exact ⟨y,by omega,by simp [Omit,choose,sameN,ne]⟩

theorem sharing_law : SharingLaw := by
  rintro t k d ⟨ok,bad⟩ i j x hi hj hx u v
  by_cases h : i=j
  · exact h
  obtain ⟨g,b⟩ := selected bad
  let w := fun a => if Omit k j a=i then x else g (Omit k j a)
  have all : Exposes t (successor k) k d w := by
    intro q hq
    by_cases a : q=j
    · subst q
      obtain ⟨l,hl,p⟩ := omitted hi hj h
      have e : w l=x := by simp [w,p]
      exact ⟨l,hl,e ▸ hx,by rw [e];exact v⟩
    · obtain ⟨l,hl,p⟩ := omitted hq hj a
      refine ⟨l,hl,?_⟩
      by_cases z : q=i
      · rw [z]
        rw [show w l=x from by simp [w,p,z]]
        exact ⟨hx,u⟩
      · rw [show w l=g q from by simp [w,p,z]]
        exact b _ hq
  exact ((view_law _ _ _ _ _).mpr all (ok w)).elim

private theorem injective_count {m k : Nat} {x : Nat → Nat → Prop}
    (hits : ∀ i,i<m → ∃ a,a<k ∧ x i a)
    (uniq : ∀ i j a, i<m → j<m → x i a → x j a → i=j) : m≤k := by
  obtain ⟨tag,p⟩ := choose_all (p:=fun i a => a<k ∧ x i a) hits
  apply (capacity_law _ _).mp
  refine ⟨tag,fun i h => (p i h).1,(label_law m tag).mpr ?_⟩
  intro i j hi hj e
  have u := (p i hi).2
  rw [show tag i=tag j from e] at u
  exact uniq i j (tag j) hi hj u (p j hj).2

theorem disjoint_law : DisjointLaw := by
  intro t m k d h a w
  apply Classical.byContradiction
  intro bad
  have kill := (view_law t m k d w).mp bad
  have lim : m≤k := injective_count (x:=fun i y => w y<t ∧ Miss d i (w y)) kill
    (fun i j b hi hj u v => a i j _ hi hj u.1 u.2 v.2)
  exact Nat.not_le_of_gt h lim

theorem minimal_law : MinimalLaw := by
  intro t k d
  constructor
  · intro trap
    exact ⟨(whole_law _ _ _).mp trap.2,sharing_law t k d trap⟩
  · rintro ⟨x,y⟩
    exact ⟨disjoint_law _ _ k d (Nat.lt_succ_self _) y,(whole_law _ _ _).mpr x⟩

private theorem unseen (k : Nat) (w : View) : ∃ x,x<k+1 ∧ ∀ a,a<k → w a≠x := by
  apply Classical.byContradiction
  intro no
  have all : ∀ x,x<k+1 → ∃ a,a<k ∧ w a=x := by
    intro x hx
    apply Classical.byContradiction
    intro e
    exact no ⟨x,hx,fun a ha z => e ⟨a,ha,z⟩⟩
  have b := injective_count (m:=k+1) (k:=k) (x:=fun x a => w a=x) all
    (fun _ _ _ _ _ e f => Eq.trans (Eq.symm e) f)
  omega

theorem items_law : ItemsLaw := by
  intro m k d
  constructor
  · rintro ⟨ok,bad⟩
    have dirty := (whole_law _ _ _).mp bad
    refine ⟨dirty,?_⟩
    intro x hx
    obtain ⟨i,hi,good⟩ := ok (Omit k x)
    have only : ∀ y,y<k+1 → Miss d i y → y=x := by
      intro y hy u
      by_cases e : y=x
      · exact e
      · obtain ⟨a,ha,z⟩ := omitted hy hx e
        have matchy := good a ha (z.symm ▸ hy)
        rw [z] at matchy
        exact (cannot matchy u).elim
    obtain ⟨l,h,f⟩ := dirty _ hi
    rw [only _ h f] at f
    exact ⟨i,hi,f,only⟩
  · rintro ⟨bad,each⟩
    refine ⟨?_,(whole_law _ _ _).mpr bad⟩
    intro w
    obtain ⟨x,hx,skip⟩ := unseen k w
    obtain ⟨i,hi,_,only⟩ := each x hx
    refine ⟨i,hi,?_⟩
    intro a ha lt
    cases z : d i (w a)
    · rfl
    · exact (skip a ha (only _ lt z)).elim

theorem square_law : SquareLaw := by
  intro k d
  constructor
  · intro p
    have red := (items_law (successor k) k d).mp p
    have sep := sharing_law _ _ _ p
    refine ⟨⟨red.1,sep⟩,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,u,_⟩ := red.2 x hx
      exact ⟨i,hi,u⟩
    · intro i x y hi hx hy u v
      obtain ⟨j,hj,e,only⟩ := red.2 y hy
      have same : i=j := sep i j y hi hj hy v e
      subst j
      exact only x hx u
  · rintro ⟨dirty,_⟩
    exact (minimal_law _ _ _).mpr dirty

theorem build_law : BuildLaw := by
  intro t m k ht hm
  have apart : Apart t (successor k) (Demo k) := by
    intro i j x hi hj _ a b
    change i<k+1 at hi
    change j<k+1 at hj
    have e : min i k=x := of_decide_eq_true a
    have f : min j k=x := of_decide_eq_true b
    change i=j
    omega
  constructor
  · intro w
    obtain ⟨i,hi,f⟩ := disjoint_law t (k+1) k _ (Nat.lt_succ_self _) apart w
    exact ⟨i,Nat.lt_of_lt_of_le hi hm,f⟩
  · apply (whole_law _ _ _).mpr
    intro i _
    exact ⟨min i k,Nat.lt_of_le_of_lt (Nat.min_le_right _ _) ht,
      by simp [Miss,eqB,lit,Demo,sameN,least]⟩

theorem price_law : PriceLaw := by
  intro t m k
  constructor
  · rintro ⟨d,p⟩
    exact ⟨item_law _ _ _ _ p,quote_law _ _ _ _ p⟩
  · rintro ⟨a,b⟩
    exact ⟨_,build_law _ _ _ a b⟩

theorem threshold_law : ThresholdLaw := by
  intro t m k
  change Sufficient t m k ↔ min t m ≤ k
  constructor
  · intro s
    by_cases ht : k<t
    · by_cases hm : k<m
      · have p := build_law _ _ _ ht hm
        exact (p.2 ((s _).mp p.1)).elim
      · omega
    · omega
  · intro lim d
    constructor
    · intro h
      apply Classical.byContradiction
      intro bad
      obtain ⟨a,b⟩ := (price_law t m k).mp ⟨d,h,bad⟩
      change k<t at a
      change k<m at b
      omega
    · rintro ⟨i,hi,a⟩ w
      exact ⟨i,hi,fun _ _ h => a _ h⟩

theorem zero_law : ZeroLaw := by
  intro t m d
  constructor
  · intro good
    obtain ⟨i,hi,_⟩ := good id
    exact Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  · intro h _
    exact ⟨0,h,fun _ x => (Nat.not_lt_zero _ x).elim⟩

end LineItems
