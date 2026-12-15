module
public import Mathlib.Data.List.MinMax

/-! A record for one observation and one requested value. Each history
has a nonnegative cost. The bound may be supplied after the record travels. -/
@[expose] public section
namespace CleanPeaches.FirstDifferent

variable {X A : Type*} (cost : X → ℕ) (value : X → A)

/-- With no exception this tests existence. With one proposed answer it
tests whether an affordable history disagrees. -/
def has (xs : List X) (budget : ℕ) (excluded : Option A) : Prop :=
  ∃ x ∈ xs, cost x ≤ budget ∧ some (value x) ≠ excluded

/-- A unique answer requires a witness even if every comparison agrees. -/
def resolves (xs : List X) (b : ℕ) (a : A) :=
  has cost value xs b none ∧ ¬ has cost value xs b (some a)

theorem resolves_iff (xs : List X) (b : ℕ) (a : A) :
    resolves cost value xs b a ↔
      (∃ x ∈ xs, cost x ≤ b) ∧ ∀ x ∈ xs, cost x ≤ b → value x = a := by
  simp [resolves,has]

def Equivalent (xs ys : List X) : Prop :=
  ∀ b e, has cost value xs b e ↔ has cost value ys b e

theorem equivalent_iff (xs ys : List X) :
    Equivalent cost value xs ys ↔
      (∀ b, has cost value xs b none ↔ has cost value ys b none) ∧
      (∀ b a, resolves cost value xs b a ↔ resolves cost value ys b a) := by
  constructor
  · intro h
    exact ⟨fun b => h b none, fun b a => by rw [resolves,resolves,h b none,h b (some a)]⟩
  · rintro ⟨e,r⟩ b (_|a)
    · exact e b
    have step (zs : List X) :
        has cost value zs b (some a) ↔ has cost value zs b none ∧ ¬resolves cost value zs b a := by
      constructor
      · intro k
        obtain ⟨x,hx,le,bad⟩ := k
        exact ⟨⟨x,hx,le,by simp⟩,fun h => h.2 ⟨x,hx,le,bad⟩⟩
      · rintro ⟨h,ne⟩
        exact Classical.byContradiction fun hn => ne ⟨h,hn⟩
    rw [step xs,step ys,e b,r b a]

theorem append (xs ys : List X) (b : ℕ) (e : Option A) :
    has cost value (xs ++ ys) b e ↔ has cost value xs b e ∨ has cost value ys b e := by
  simp [has, or_and_right, exists_or]

variable [DecidableEq A]

/-- Take a cheapest history, then a cheapest history giving any other answer. -/
def keep (xs : List X) : List X :=
  match xs.argmin cost with
  | none => []
  | some x => x :: ((xs.filter fun y => decide (value y ≠ value x)).argmin cost).toList

theorem short (xs : List X) : (keep cost value xs).length ≤ 2 := by
  unfold keep
  split
  · simp
  · rename_i x _
    cases (xs.filter fun y => decide (value y ≠ value x)).argmin cost <;> simp

theorem retained (xs : List X) : keep cost value xs ⊆ xs := by
  intro z hz
  unfold keep at hz
  split at hz
  · contradiction
  · rename_i x found
    rcases List.mem_cons.mp hz with rfl | alt
    · exact List.argmin_mem found
    · exact List.mem_of_mem_filter (List.argmin_mem (Option.mem_toList.mp alt))

theorem preserves (xs : List X) : Equivalent cost value (keep cost value xs) xs := by
  intro b e
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,retained cost value xs hz,h⟩
  · rintro ⟨z,hz,ok,ne⟩
    unfold keep
    cases found : xs.argmin cost with
    | none => simp [List.argmin_eq_none.mp found] at hz
    | some x =>
      by_cases test : some (value x) = e
      · let eligible := xs.filter fun y => decide (value y ≠ value x)
        have hz' : z ∈ eligible := List.mem_filter.mpr
          ⟨hz,decide_eq_true fun eq => ne ((congrArg some eq).trans test)⟩
        cases other : eligible.argmin cost with
        | none => simp [List.argmin_eq_none.mp other] at hz'
        | some y =>
          have hy := List.argmin_mem (m:=y) (l:=eligible) (f:=cost) other
          refine ⟨y,List.mem_cons_of_mem _ (Option.mem_toList.mpr other),
            (List.le_of_mem_argmin hz' other).trans ok,?_⟩
          exact fun eq => of_decide_eq_true (List.mem_filter.mp hy).2 (Option.some.inj (eq.trans test.symm))
      · exact ⟨x,by simp,(List.le_of_mem_argmin hz found).trans ok,test⟩

theorem merge (xs ys : List X) :
    Equivalent cost value (keep cost value (keep cost value xs ++ keep cost value ys)) (xs ++ ys) := by
  intro b e
  rw [preserves cost value _ b e,append,append,preserves cost value xs b e,preserves cost value ys b e]

/-- A two-witness receipt gives an inclusive lower bound and an exclusive
upper bound for determination. Equal costs leave an empty window. -/
theorem window {xs : List X} {u v : X}
    (kept : keep cost value xs = [u,v]) (le : cost u ≤ cost v)
    (ne : value u ≠ value v) (b : ℕ) :
    (has cost value xs b none ↔ cost u ≤ b) ∧
    (∀ a, resolves cost value xs b a ↔ cost u ≤ b ∧ b < cost v ∧ a = value u) := by
  obtain ⟨any,one⟩ := (equivalent_iff cost value _ _).mp (preserves cost value xs)
  rw [kept] at any one
  constructor
  · rw [←any]
    simp [has, or_iff_left_of_imp (show cost v ≤ b → cost u ≤ b from le.trans)]
  intro a
  rw [←one,resolves_iff]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨⟨x,hx,c⟩,unique⟩
    have lo : cost u ≤ b := by rcases hx with rfl|rfl; exact c; exact le.trans c
    have eq := unique u (Or.inl rfl) lo
    refine ⟨lo,lt_of_not_ge ?_,eq.symm⟩
    exact fun high => ne (eq.trans (unique v (Or.inr rfl) high).symm)
  · rintro ⟨lo,hi,rfl⟩
    refine ⟨⟨u,Or.inl rfl,lo⟩,?_⟩
    rintro x (rfl|rfl) c
    · rfl
    · exact False.elim (not_le.mpr hi c)

omit [DecidableEq A] in
/-- One retained history cannot witness a disagreement. -/
theorem needs_two (xs : List X) (b : ℕ)
    (someFit : has cost value xs b none) (split : ∀ a, ¬resolves cost value xs b a)
    (ys : List X) (enough : Equivalent cost value xs ys) : 2 ≤ ys.length := by
  obtain ⟨any,one⟩ := (equivalent_iff cost value _ _).mp enough
  have fit := (any b).mp someFit
  match ys with
  | [] => simp [has] at fit
  | [x] =>
    exact False.elim (split (value x) ((one b _).mpr ⟨fit,by simp [has]⟩))
  | _ :: _ :: _ => simp

section Tiers
variable {T : Type*} [DecidableEq T] (tier : X → T)

/-- Keep two histories within each value of the remaining costs. -/
def tiers (levels : List T) (xs : List X) : List X :=
  levels.flatMap fun v => keep cost value (xs.filter fun x => decide (tier x = v))

theorem tiers_length (levels : List T) (xs : List X) :
    (tiers cost value tier levels xs).length ≤ 2 * levels.length := by
  induction levels with
  | nil => simp [tiers]
  | cons v vs ih =>
    simp only [tiers,List.flatMap_cons,List.length_append,List.length_cons] at *
    have := short cost value (xs.filter fun x => decide (tier x = v))
    omega

/-- Any test on the other costs can be picked after the summaries travel.
The witnesses for all components of a cost must be the very same row. -/
theorem tiers_preserve (levels : List T) (xs : List X)
    (covers : ∀ x ∈ xs, tier x ∈ levels) (test : T → Bool) :
    Equivalent cost value
      ((tiers cost value tier levels xs).filter fun x => test (tier x))
      (xs.filter fun x => test (tier x)) := by
  intro b e
  constructor
  · rintro ⟨x,m,hit⟩
    obtain ⟨tagged,yes⟩ := List.mem_filter.mp m
    obtain ⟨v,_,row⟩ := List.mem_flatMap.mp tagged
    have inside := retained cost value (xs.filter fun x => decide (tier x = v)) row
    exact ⟨x,List.mem_filter.mpr ⟨List.mem_of_mem_filter inside,yes⟩,hit⟩
  · rintro ⟨x,m,hit⟩
    obtain ⟨base,yes⟩ := List.mem_filter.mp m
    let localRows := xs.filter fun z => decide (tier z = tier x)
    have mx : x ∈ localRows := List.mem_filter.mpr ⟨base,by simp⟩
    obtain ⟨y,inside,ok⟩ := (preserves cost value localRows b e).mpr ⟨x,mx,hit⟩
    have eq : tier y = tier x :=
      of_decide_eq_true (List.mem_filter.mp (retained cost value localRows inside)).2
    refine ⟨y,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨tier x,covers _ base,inside⟩,?_⟩,ok⟩
    exact eq.symm ▸ yes

end Tiers
end CleanPeaches.FirstDifferent
