import Board

namespace SixQuestions
open Overlap Printer RunNames ThirdChoice
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def inside (p : Cell) := p.1 ∈ axis ∧ p.2 ∈ axis
def ink (t : Plan) (z : Cell) := path t (digit z.1) (digit z.2)
def clean (z : Cell) := clear 3 (digit z.1) (digit z.2)
def Closed (t : Plan) (s : Block) :=
  ∀ p ∈ s, inside p ∧ clean p = true ∧
    ∀ z, inside z → ink t z = ink t p → z ∈ s
def Fixed (t : Plan) (g : Block) :=
  ∀ z ∈ g, inside z ∧ ∀ u ∈ g, ink t z = ink t u
def Intact (t : Plan) (gs : Pattern) := ∀ g ∈ gs, Fixed t g

theorem axis_lt {i : Nat} : i ∈ axis ↔ i < 8 := by
  change i ∈ List.range 8 ↔ _
  exact List.mem_range

theorem opening {t : Plan} (ok : Correct three t) : Closed t board := by
  have h : board.all (fun p => (axis.contains p.1 && axis.contains p.2) && clean p) = true :=
    by decide +kernel
  have back : axis.all (fun i => axis.all (fun j =>
    !(clean (i,j)) || board.contains (i,j))) = true := by decide +kernel
  intro p hp
  obtain ⟨axes,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp axes
  refine ⟨⟨List.contains_iff_mem.mp a,List.contains_iff_mem.mp b⟩,c,?_⟩
  rintro ⟨i,j⟩ ⟨hi,hj⟩ eq
  have o : outcome t (digit i) (digit j) = outcome t (digit p.1) (digit p.2) :=
    (rectangle_law t _ _ _ _ eq).2
  have valid : clean (i,j) = true :=
    (Eq.symm (ok _ _)).trans (o.trans ((show outcome t (digit p.1) (digit p.2) = clean p from ok _ _).trans c))
  have found := List.all_eq_true.mp (List.all_eq_true.mp back i hi) j hj
  rw [valid] at found
  exact List.contains_iff_mem.mp found

theorem pick_filter (xs : List Nat) (f : Nat → Bool) : xs.filter f ∈ picks xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [picks,List.filter_cons]
    cases f x
    · exact List.mem_append_left _ ih
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem choose_axis (pivot : Nat) (inRange : pivot ∈ axis) (avail accept : Nat → Bool)
    (center : accept pivot = true)
    (live : ∀ j ∈ axis, accept j = true → avail j = true) :
    ∃ xs ∈ options pivot avail, ∀ j, j ∈ xs ↔ j ∈ axis ∧ accept j = true := by
  refine ⟨_,List.mem_map_of_mem (pick_filter (axis.filter
    (fun x => x != pivot && avail x)) accept),?_⟩
  intro j
  constructor
  · intro m
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨inRange,center⟩
    · have z := List.mem_filter.mp mem
      exact ⟨(List.mem_filter.mp z.1).1,z.2⟩
  · rintro ⟨a,b⟩
    by_cases e : j = pivot
    · exact List.mem_cons.mpr (Or.inl e)
    exact List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨a, Bool.and_eq_true_iff.mpr ⟨by simp [e],live j a b⟩⟩,b⟩))

theorem mem_tile {x y : List Nat} {z : Cell} :
    z ∈ tile x y ↔ z.1 ∈ x ∧ z.2 ∈ y := by
  cases z
  simp [tile]

theorem swap {t : Plan} {x y : Cell} (h : ink t x = ink t y) :
    ink t (x.1,y.2) = ink t x :=
  (rectangle_law t (digit x.1) (digit x.2) (digit y.1) (digit y.2) h).1

theorem three_in {t : Plan} {f g : Sheet} (sheets : Guaranteed three t three f g)
    {p : Cell} (c : clean p = true) {r : Block}
    (all : ∀ z, inside z → ink t z = ink t p → z ∈ r) : 3 ≤ r.length := by
  let entry := fun i => (f (ink t p) i,g (ink t p) i)
  have list : Listed 3 t 3 f g (ink t p) := sheets _ _ c
  have mem (i : Nat) (hi : i < 3) : entry i ∈ r := by
    have h : OnPath 3 t (ink t p) (entry i).1 (entry i).2 := list.1 i hi
    exact all _ ⟨axis_lt.mpr h.1.1,axis_lt.mpr h.1.2⟩ h.2.2
  have diff (i j : Nat) (hi : i < 3) (hj : j < 3) (hne : i ≠ j) : entry i ≠ entry j := by
    intro e
    exact hne (list.2 i j hi hj (congrArg Prod.fst e) (congrArg Prod.snd e))
  have uniq : [entry 0,entry 1,entry 2].Nodup := by
    simp [diff 0 1 (by decide) (by decide) (by decide),
      diff 0 2 (by decide) (by decide) (by decide),diff 1 2 (by decide) (by decide) (by decide)]
  have sub : [entry 0,entry 1,entry 2] ⊆ r := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> apply mem <;> decide
  exact uniq.length_le_of_subset sub

theorem peel {t : Plan} {f g : Sheet} (h : Guaranteed three t three f g)
    {s : Block} (stable : Closed t s) {p : Cell} (hp : p ∈ s) :
    ∃ r ∈ here s p, Fixed t r ∧ Closed t (remove s r) := by
  obtain ⟨⟨u,v⟩,good,whole⟩ := stable p hp
  obtain ⟨x,hx,X⟩ := choose_axis p.1 u (fun i => s.contains (i,p.2))
    (fun i => decide (ink t (i,p.2) = ink t p)) (by simp)
    (fun i hi z => List.contains_iff_mem.mpr (whole _ ⟨hi,v⟩ (of_decide_eq_true z)))
  obtain ⟨y,hy,Y⟩ := choose_axis p.2 v (fun j => s.contains (p.1,j))
    (fun j => decide (ink t (p.1,j) = ink t p)) (by simp)
    (fun j hj z => List.contains_iff_mem.mpr (whole _ ⟨u,hj⟩ (of_decide_eq_true z)))
  have on (z : Cell) (m : z ∈ tile x y) : inside z ∧ ink t z = ink t p := by
    obtain ⟨a,b⟩ := mem_tile.mp m
    obtain ⟨i,ci⟩ := (X _).mp a
    obtain ⟨j,cj⟩ := (Y _).mp b
    have e : ink t (z.1,p.2) = ink t p := of_decide_eq_true ci
    have e' : ink t (p.1,z.2) = ink t p := of_decide_eq_true cj
    exact ⟨⟨i,j⟩,(swap (e.trans e'.symm)).trans e⟩
  have all (z : Cell) (a : inside z) (e : ink t z = ink t p) : z ∈ tile x y := by
    exact mem_tile.mpr ⟨(X _).mpr ⟨a.1,decide_eq_true ((swap e).trans e)⟩,
      (Y _).mpr ⟨a.2,decide_eq_true (swap e.symm)⟩⟩
  refine ⟨tile x y,List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨x,hx,List.mem_map_of_mem hy⟩,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (three_in h good all),List.all_eq_true.mpr ?_⟩⟩,?_,?_⟩
  · exact fun z m => List.contains_iff_mem.mpr (whole z (on z m).1 (on z m).2)
  · exact fun z m => ⟨(on z m).1,fun w n => (on z m).2.trans (on w n).2.symm⟩
  · intro z hz
    obtain ⟨mem,absent⟩ := List.mem_filter.mp hz
    obtain ⟨insideZ,c,rest⟩ := stable z mem
    refine ⟨insideZ,c,?_⟩
    intro w ok eq
    refine List.mem_filter.mpr ⟨rest w ok eq,?_⟩
    have nw : w ∉ tile x y := by
      intro m
      have other := (on w m).2
      have existsZ := all z insideZ (eq.symm.trans other)
      simp [existsZ] at absent
    simp [nw]

theorem generated {t : Plan} {f g : Sheet} (h : Guaranteed three t three f g)
    (n : Nat) {s : Block} (stable : Closed t s) :
    ∃ u ∈ patterns n s, Intact t u := by
  induction n generalizing s with
  | zero => exact ⟨[],List.mem_cons_self,fun _ m => (List.not_mem_nil m).elim⟩
  | succ n ih =>
    cases s with
    | nil => exact ⟨[],List.mem_cons_self,fun _ m => (List.not_mem_nil m).elim⟩
    | cons p s =>
      obtain ⟨r,m,z,rest⟩ := peel h stable (p:=p) List.mem_cons_self
      obtain ⟨gs,mg,hg⟩ := ih rest
      refine ⟨r::gs,List.mem_flatMap.mpr ⟨r,m,List.mem_map_of_mem mg⟩,?_⟩
      intro block hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact z
      · exact hg block mem

end SixQuestions
