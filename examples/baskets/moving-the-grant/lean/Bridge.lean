import Grants

/-! An absolute grant change. Each branch uses one of two plan versions.
    A barrier separates register-wide stages. Previously spent grants persist. -/
namespace Bridge
open RunNames Grants

def sameSize (x y : Row) := size x = size y
def mix : Row → Row → Row → Prop
  | [], [], [] => True
  | a::x, b::y, c::z => (c=a ∨ c=b) ∧ mix x y z
  | _,_,_ => False
def high : Row → Row → Row
  | a::x, b::y => max a b :: high x y
  | _,_ => []
def low : Row → Row → Row
  | a::x, b::y => min a b :: low x y
  | _,_ => []
def gap : Row → Row → Nat
  | a::x,b::y => ((a-b)+(b-a)) + gap x y
  | _,_ => 0
def subN (x y : Nat) := x-y
def twice (n : Nat) := n+n
def row4 (a b c d : Nat) : Row := [a,b,c,d]

def Safe : Nat → Row → Row → Prop :=
fun r x y => both (sameSize x y) (allRow (fun z => implies (mix x y z) (leN (total z) r)))

def Stage : Nat → Row → Row → Row → Prop :=
fun r x y w => both (Safe r x w) (Safe r w y)

def PaidStage : Nat → Row → Row → Row → Row → Prop :=
fun r x y u w => both (below u w) (Stage r x y w)

def Shift : Row → Row → Nat :=
fun x y => subN (total (high x y)) (total x)

def EdgeLaw : Prop :=
allRow (fun x => allRow (fun y => implies (sameSize x y)
  (both (mix x y (high x y)) (allRow (fun z => implies (mix x y z) (below z (high x y)))))))

def SafeLaw : Prop :=
allN (fun r => allRow (fun x => allRow (fun y =>
  iffP (Safe r x y) (both (sameSize x y) (leN (total (high x y)) r)))))

def DirectLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y) (iffP (Safe r x y) (eqR x y)))))))

def StageLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y)
    (allRow (fun w => iffP (Stage r x y w) (below w (low x y)))))))))

def SpendLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y => allRow (fun u =>
  implies (Full k r x) (implies (Full k r y) (implies (below u x)
    (iffP (someRow (fun w => PaidStage r x y u w)) (below u y)))))))))

def RealizeLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y) (Stage r x y (low x y)))))))

def PriceLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y)
    (both (eqN (twice (Shift x y)) (gap x y))
     (both (eqN (addN (total (low x y)) (Shift x y)) r)
       (eqN (total (high x y)) (addN r (Shift x y))))))))))

def OptimalLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun x => allRow (fun y =>
  implies (Full k r x) (implies (Full k r y) (allRow (fun w =>
    implies (Stage r x y w)
      (both (leN (addN (total w) (Shift x y)) r)
        (iffP (eqN (addN (total w) (Shift x y)) r) (eqR w (low x y)))))))))))

def Old : Row :=
row4 zero one seven one

def New : Row :=
row4 one one six one

def DeskLaw : Prop :=
both (both (Full three nine Old) (Full three nine New))
  (both (eqN (Shift Old New) one)
    (both (eqN (total (high Old New)) (addN nine one))
      (both (eqN (total (low Old New)) eight)
        (deny (someRow (fun w => PaidStage nine Old New Old w))))))

private theorem identical (x : Row) : below x x := by
  induction x with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.le_refl _,ih⟩

private theorem transitive {x y z : Row} (e : below x y) (f : below y z) : below x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> first | exact f | cases e
  | cons a x ih =>
    cases y with
    | nil => cases e
    | cons b y =>
      cases z with
      | nil => cases f
      | cons c z => exact ⟨Nat.le_trans e.1 f.1,ih e.2 f.2⟩

private theorem increase {x y : Row} (h : below x y) :
    sameSize x y ∧ total x ≤ total y ∧ (total y ≤ total x → x=y) := by
  unfold total
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,Nat.le_refl _,fun _ => rfl⟩
    | cons => cases h
  | cons a x ih =>
    cases y with
    | nil => cases h
    | cons b y =>
      obtain ⟨l,t⟩ := h
      obtain ⟨s,u,v⟩ := ih t
      rw [List.sum_cons,List.sum_cons]
      refine ⟨congrArg Nat.succ s,Nat.add_le_add l u,?_⟩
      intro h
      rw [show a=b by omega, v (by omega)]

private theorem components (x y : Row) (s : sameSize x y) :
    below x (high x y) ∧ below y (high x y) ∧ below (low x y) x ∧ below (low x y) y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨trivial,trivial,trivial,trivial⟩
    | cons => cases s
  | cons a x ih =>
    cases y with
    | nil => cases s
    | cons b y =>
      obtain ⟨l,h,c,d⟩ := ih y (Nat.succ.inj s)
      exact ⟨⟨Nat.le_max_left _ _,l⟩,⟨Nat.le_max_right _ _,h⟩,
        ⟨Nat.min_le_left _ _,c⟩,⟨Nat.min_le_right _ _,d⟩⟩

private theorem lower {x y w : Row} (a : below w x) (b : below w y) : below w (low x y) := by
  induction w generalizing x y with
  | nil =>
    cases x with
    | nil => trivial
    | cons => cases a
  | cons c w ih =>
    cases x with
    | nil => cases a
    | cons v x =>
      cases y with
      | nil => cases b
      | cons u y => exact ⟨Nat.le_min.mpr ⟨a.1,b.1⟩,ih a.2 b.2⟩

private theorem high_left {x y : Row} (a : below y x) : high x y=x ∧ high y x=x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,rfl⟩
    | cons => cases a
  | cons u x ih =>
    cases y with
    | nil => cases a
    | cons v y =>
      have l : v ≤ u := a.1
      obtain ⟨h,k⟩ := ih a.2
      simp [high,h,k,Nat.max_eq_left l,Nat.max_eq_right l]

theorem edge_law : EdgeLaw := by
  intro x y s
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      refine ⟨trivial,?_⟩
      intro z h
      cases z <;> first | trivial | cases h
    | cons => cases s
  | cons a x ih =>
    cases y with
    | nil => cases s
    | cons b y =>
      obtain ⟨m,v⟩ := ih y (Nat.succ.inj s)
      refine ⟨⟨?_,m⟩,?_⟩
      · omega
      · intro z h
        cases z with
        | nil => cases h
        | cons c z =>
          obtain ⟨p,q⟩ := h
          exact ⟨by omega,v z q⟩

theorem safe_law : SafeLaw := by
  intro r x y
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,h _ (edge_law _ _ s).1⟩
  · rintro ⟨s,h⟩
    exact ⟨s,fun z m => Nat.le_trans (increase ((edge_law _ _ s).2 z m)).2.1 h⟩

private theorem same {k r : Nat} {x y : Row} (a : Full k r x) (b : Full k r y) :
    sameSize x y := Eq.trans a.1 (Eq.symm b.1)

private theorem left_full {k r : Nat} {x : Row} (a : Full k r x) (w : Row) :
    Safe r x w ↔ below w x := by
  refine Iff.trans (safe_law _ _ _) ?_
  constructor
  · rintro ⟨s,b⟩
    obtain ⟨u,v,_⟩ := components x w s
    have e := (increase u).2.2 (Nat.le_trans b (Nat.le_of_eq (Eq.symm a.2)))
    rw [e]
    exact v
  · intro h
    refine ⟨Eq.symm (increase h).1,?_⟩
    rw [(high_left h).1]
    exact Nat.le_of_eq a.2

private theorem right_full {k r : Nat} {y : Row} (a : Full k r y) (w : Row) :
    Safe r w y ↔ below w y := by
  refine Iff.trans (safe_law _ _ _) ?_
  constructor
  · rintro ⟨s,b⟩
    obtain ⟨u,v,_⟩ := components w y s
    have e := (increase v).2.2 (Nat.le_trans b (Nat.le_of_eq (Eq.symm a.2)))
    rw [e]
    exact u
  · intro h
    refine ⟨(increase h).1,?_⟩
    rw [(high_left h).2]
    exact Nat.le_of_eq a.2

theorem direct_law : DirectLaw := by
  intro k r x y a b
  refine Iff.trans (left_full a y) ?_
  constructor
  · intro h
    exact Eq.symm (tight_law k r y x b ⟨a.1,Nat.le_of_eq a.2⟩ h)
  · intro e
    unfold eqR at e
    subst y
    exact identical _

theorem stage_law : StageLaw := by
  intro k r x y a b w
  obtain ⟨_,_,u,v⟩ := components _ _ (same a b)
  constructor
  · rintro ⟨e,f⟩
    exact lower ((left_full a _).mp e) ((right_full b _).mp f)
  · intro h
    exact ⟨(left_full a _).mpr (transitive h u),(right_full b _).mpr (transitive h v)⟩

theorem spend_law : SpendLaw := by
  intro k r x y u a b d
  constructor
  · rintro ⟨w,e,_,next⟩
    exact transitive e ((right_full b w).mp next)
  · intro v
    exact ⟨u,identical _,(left_full a _).mpr d,(right_full b _).mpr v⟩

theorem realize_law : RealizeLaw := by
  intro k r x y a b
  exact (stage_law k r x y a b _).mpr (identical _)

private theorem totals (x y : Row) (s : sameSize x y) :
    total (high x y) + total (low x y) = total x + total y ∧
    total (low x y) + gap x y = total (high x y) := by
  unfold total
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,rfl⟩
    | cons => cases s
  | cons a x ih =>
    cases y with
    | nil => cases s
    | cons b y =>
      have step := ih y (Nat.succ.inj s)
      simp only [high,low,gap,List.sum_cons]
      omega

theorem price_law : PriceLaw := by
  intro k r x y a b
  obtain ⟨p,q⟩ := totals x y (same a b)
  have l : total x=r := a.2
  have t : total y=r := b.2
  unfold both eqN addN twice Shift subN
  omega

theorem optimal_law : OptimalLaw := by
  intro k r x y a b w h
  obtain ⟨_,l,e⟩ := increase ((stage_law k r x y a b w).mp h)
  have amount : total (low x y) + Shift x y=r := (price_law k r x y a b).2.1
  unfold both iffP leN eqN eqR addN
  exact ⟨by omega,fun hit => e (by omega),fun v => v ▸ amount⟩

theorem desk_law : DeskLaw := by
  have a : Full three nine Old := ⟨rfl,rfl⟩
  have b : Full three nine New := ⟨rfl,rfl⟩
  refine ⟨⟨a,b⟩,rfl,rfl,rfl,?_⟩
  intro h
  have e := (spend_law three nine Old New Old a b (identical _)).mp h
  have bad : 7 ≤ 6 := e.2.2.1
  omega

end Bridge
