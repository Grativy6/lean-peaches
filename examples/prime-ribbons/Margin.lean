import Window

/-! Recovering 2332 or 3223 with bounded position error and an unknown
common translation. The error is measured in the observed Euclidean
plane. A squared distance avoids rounding and square roots. -/
noncomputable section
namespace PrimeRibbon.Margin
open CleanPeaches.CorpusReceipt
variable {k i : ℕ} {f : ℕ → Pt} {e : ℝ}

def sq (p q : Pt) := (p.1-q.1)^2 + (p.2-q.2)^2
def mid (p q : Pt) : Pt := ((p.1+q.1)/2,(p.2+q.2)/2)
def half (p : Pt) : Pt := (p.1/2,p.2/2)

theorem intersection (p q : Pt) (e : ℝ) :
    (∃ a, sq a p≤e^2 ∧ sq a q≤e^2) ↔ sq p q≤4*e^2 := by
  constructor
  · rintro ⟨a,h,g⟩
    unfold sq at *
    nlinarith [sq_nonneg (2*a.1-p.1-q.1),sq_nonneg (2*a.2-p.2-q.2)]
  intro h
  refine ⟨mid p q,?_,?_⟩ <;> simp only [sq,mid] at * <;> nlinarith

def inside (f : ℕ → Pt) (b : Bool) := if b then f 2 else f 3

private theorem gap_list (x : List Bool) (h : i<x.length) :
    position f (blocks x) (4*i+3) =
    position f (blocks x) (4*i+1)+inside f x[i]+inside f x[i] := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => simp at h
    | cons a xs => cases a <;> simp [blocks,position,source36,inside] <;> abel
  | succ i ih =>
    cases x with
    | nil => simp at h
    | cons a xs =>
      rw [show 4*(i+1)+3=4+(4*i+3) by omega,show 4*(i+1)+1=4+(4*i+1) by omega,
        skip,skip,ih xs (by simpa using h),List.getElem_cons_succ]
      abel

/-- Subtract the first sample from the third. Everything outside
this block disappears along with the unrecorded point of origin. -/
theorem gap (f : ℕ → Pt) (x : Choices k) (b : Fin k) :
    atStep f x b 3 = atStep f x b 1 + inside f (x b) + inside f (x b) := by
  have h := gap_list (f:=f) (i:=b.val) (List.ofFn x) (by simp)
  simp only [List.getElem_ofFn,Fin.eta] at h
  change position f (history x) (1+4*b.val+3) =
    position f (history x) (1+4*b.val+1)+inside f (x b)+inside f (x b)
  rw [show 1+4*b.val+3=4*b.val+3+1 by omega,show 1+4*b.val+1=4*b.val+1+1 by omega]
  simp only [position,history,List.take_succ_cons,List.map_cons,List.sum_cons] at *
  rw [h]
  abel

def fits (v : Pt) (e : ℝ) (a c : Pt) :=
  ∃ p, sq a p ≤ e^2 ∧ sq c (p+v+v) ≤ e^2

theorem translate (x : Choices k) (b : Fin k) (a c : Pt) :
    (∃ shift : Pt, sq a (atStep f x b 1+shift)≤e^2 ∧
      sq c (atStep f x b 3+shift)≤e^2) ↔ fits (inside f (x b)) e a c := by
  rw [gap]
  constructor
  · rintro ⟨d,l,r⟩
    exact ⟨_,l,by convert r using 2;abel⟩
  rintro ⟨p,l,r⟩
  refine ⟨p-atStep f x b 1,?_,?_⟩
  · rwa [add_sub_cancel]
  convert r using 2
  abel

theorem half_gap (v : Pt) (e : ℝ) (a c : Pt) :
    fits v e a c ↔ sq (half (c-a)) v ≤ e^2 := by
  have h : fits v e a c ↔ ∃ p, sq p a ≤ e^2 ∧ sq p (c-v-v) ≤ e^2 := by
    have ha (p : Pt) : sq a p=sq p a := by unfold sq; ring
    have hc (p : Pt) : sq c (p+v+v)=sq p (c-v-v) := by
      simp only [sq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub];ring
    simp only [fits,ha,hc]
  rw [h,intersection]
  simp only [sq,half,Prod.fst_sub,Prod.snd_sub]
  constructor <;> intro le <;> nlinarith

theorem clash (f : ℕ → Pt) (e : ℝ) :
    (∃ a c, fits (inside f false) e a c ∧ fits (inside f true) e a c) ↔
      sq (f 2) (f 3)≤4*e^2 := by
  rw [←intersection]
  simp only [half_gap,inside,Bool.false_eq_true,if_false,if_true]
  constructor
  · rintro ⟨a,c,h,g⟩
    exact ⟨_,g,h⟩
  rintro ⟨p,h,g⟩
  refine ⟨0,p+p,?_⟩
  have eq : half (p+p)=p := by ext <;> simp [half]
  rw [sub_zero,eq];exact ⟨g,h⟩

/-- Independent shifts for different blocks are allowed. Within a
block the same shift affects both readings. Their errors need only
satisfy the stated per-sample bound. -/
structure Report (f : ℕ → Pt) (e : ℝ) (k : ℕ) where
  x : Choices k
  pair : Fin k → Pt × Pt
  valid : ∀ b, fits (inside f (x b)) e (pair b).1 (pair b).2

def floorView (a : Report f e k) := allViews a.x
def path (a : Report f e k) := history a.x

theorem can_read (f : ℕ → Pt) (e : ℝ) (k : ℕ) :
    Decodes floorView path (@Report.pair f e k) ↔ k=0 ∨ 4*e^2<sq (f 2) (f 3) := by
  rw [decodes_iff]
  constructor
  · intro yes
    by_contra! no
    obtain ⟨a,c,l,r⟩ := (clash f e).mpr no.2
    let x : Report f e k := ⟨fun _ => false,fun _ => (a,c),fun _ => l⟩
    let y : Report f e k := ⟨fun _ => true,fun _ => (a,c),fun _ => r⟩
    have eq : x.x=y.x := histories (yes x y (indistinguishable _ _) rfl)
    exact Bool.false_ne_true (congrFun eq ⟨0,by omega⟩)
  rintro bound x y _ same
  unfold path
  apply congrArg history
  funext b
  have yn := y.valid b
  rw [←same] at yn
  have xn := x.valid b
  have distinct : ¬∃ a c, fits (inside f false) e a c ∧ fits (inside f true) e a c := by
    rw [clash];rcases bound with h|h
    · have := b.isLt; omega
    exact not_le.mpr h
  cases hx : x.x b <;> cases hy : y.x b <;> try rfl
  · rw [hx] at xn
    rw [hy] at yn
    exact False.elim (distinct ⟨_,_,xn,yn⟩)
  rw [hx] at xn
  rw [hy] at yn
  exact False.elim (distinct ⟨_,_,yn,xn⟩)

theorem one_position (p a : Pt) (e : ℝ) : ∃ d : Pt, sq a (p+d)≤e^2 :=
  ⟨a-p,by rw [add_sub_cancel];simpa [sq] using sq_nonneg e⟩

/-- A particular report can be informative even if a different
report at the same accuracy would be ambiguous. A pair consistent
with neither route does not inhabit Observation. -/
structure Observation (f : ℕ → Pt) (e : ℝ) where
  choice : Bool
  a : Pt
  c : Pt
  valid : fits (inside f choice) e a c

def shown (x : Observation f e) := (x.a,x.c)
def blank (_ : Observation f e) := ()
def asks (x : Observation f e) := x.choice=true

open CleanPeaches.Layer

theorem feasible (x : Observation f e) (v : Bool) :
    (∃ y : Observation f e, shown y=shown x ∧ y.choice=v) ↔
      sq (half (x.c-x.a)) (inside f v) ≤ e^2 := by
  rw [←half_gap]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨a,c⟩ := Prod.mk.inj h
    rw [←a,←c]
    exact y.valid
  intro h
  exact ⟨⟨v,x.a,x.c,h⟩,rfl,rfl⟩

theorem here (x : Observation f e) :
    OpenAt shown blank asks x ↔
    sq (half (x.c-x.a)) (f 2) ≤ e^2 ∧ sq (half (x.c-x.a)) (f 3) ≤ e^2 := by
  change _ ↔ sq _ (inside f true) ≤ e^2 ∧ sq _ (inside f false) ≤ e^2
  rw [←feasible,←feasible]
  constructor
  · rintro ⟨noYes,noNo⟩
    constructor
    · by_contra missing
      exact noNo fun y same _ yes => missing ⟨y,same,yes⟩
    by_contra missing
    apply noYes
    intro y same _
    by_cases ok : y.choice=true
    · exact ok
    exact False.elim (missing ⟨y,same,Bool.eq_false_iff.mpr ok⟩)
  rintro ⟨⟨y,h,t⟩,⟨z,g,u⟩⟩
  exact ⟨fun yes => Bool.false_ne_true (u.symm.trans (yes z g rfl)),
         fun no => no y h rfl t⟩

#print axioms PrimeRibbon.Margin.here
#print axioms PrimeRibbon.Margin.gap
#print axioms PrimeRibbon.Margin.translate
#print axioms PrimeRibbon.Margin.half_gap
#print axioms PrimeRibbon.Margin.can_read
#print axioms PrimeRibbon.Margin.one_position

end PrimeRibbon.Margin
