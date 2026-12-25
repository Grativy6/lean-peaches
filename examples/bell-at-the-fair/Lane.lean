import Bell

/-!
# Open the ring
A lane of m+1 stalls has m real signs, one between each consecutive pair.
The two stalls at the ends occur once each. There is no sign across the gap.
-/
namespace Lane
open Bell
variable {m r : Nat} {u v : Card}

def Row (m : Nat) (x : Nat → Nat) (k : Nat) :=
  1 ≤ k ∧ k ≤ m ∧ (∀ i ≤ m, x i < 2) ∧
  ∀ i < m, (x i + x (i+1) ≠ 1 ↔ i+1 = k)

theorem row_iff (x : Nat → Nat) (k : Nat) :
    Row m x k ↔ Legal m ⟨x 0,k⟩ ∧ ∀ i ≤ m, x i = qty ⟨x 0,k⟩ i := by
  constructor
  · rintro ⟨hk,hm,binary,sign⟩
    have hu : Legal m ⟨x 0,k⟩ := ⟨binary 0 (by omega),hk,hm⟩
    refine ⟨hu, ?_⟩
    intro i
    induction i with
    | zero => exact fun _ => (first hu).symm
    | succ i ih =>
      intro hi
      have a := binary i (by omega)
      have b := binary (i+1) hi
      have c := sign i (by omega)
      have d := ih (by omega)
      simp only [qty] at d ⊢
      split at d <;> split <;> omega
  · rintro ⟨hu,h⟩
    refine ⟨hu.2.1,hu.2.2,?_,?_⟩
    · intro i hi
      rw [h i hi]
      unfold qty
      split <;> omega
    · intro i hi
      rw [h i (by omega),h (i+1) hi,edge]
      simp only [repair]
      split <;> omega

theorem ends (hu : Legal m u) :
    (qty u m = qty u 0 ↔ m % 2 = 1) ∧
    (qty u m + qty u 0 = 1 ↔ m % 2 = 0) := by
  rw [first hu]
  unfold Legal at hu
  unfold qty
  split <;> omega

theorem total (hu : Legal m u) :
    2 * sold u (m+1) + 1 = m + repair u + qty u 0 + qty u m := by
  by_cases h : m%2 = 1
  · have t := total_law h hu
    have a := (ends hu).1.mpr h
    rw [sold]
    omega
  · have g := (ends hu).2.mpr (by omega)
    have t := total_law (n:=m+1) (by omega) (u:=u) ⟨hu.1,hu.2.1,by have := hu.2.2; omega⟩
    omega

theorem even_collision (h : m%2 = 1) (size : 3 ≤ m) :
    Legal m ⟨0,2⟩ ∧ Legal m ⟨1,2⟩ ∧
    sold ⟨0,2⟩ (m+1) = sold ⟨1,2⟩ (m+1) ∧ repair ⟨0,2⟩ ≠ repair ⟨1,2⟩ := by
  have a : Legal m ⟨0,2⟩ := ⟨by decide,by decide,show 2 ≤ m by omega⟩
  have b : Legal m ⟨1,2⟩ := ⟨by decide,by decide,show 2 ≤ m by omega⟩
  refine ⟨a,b,?_,by decide⟩
  have e := total a
  have f := total b
  rw [(ends a).1.mpr h,first a] at e
  rw [(ends b).1.mpr h,first b] at f
  simp only [repair] at e f
  omega

theorem total_iff :
    Knows m (fun u => sold u (m+1)) ↔ (m+1)%2 = 1 ∨ m ≤ 1 := by
  constructor
  · intro h
    by_cases s : 3 ≤ m ∧ m%2 = 1
    · obtain ⟨a,b,eq,ne⟩ := even_collision s.2 s.1
      exact False.elim (ne (h _ _ a b eq))
    · omega
  · rintro (odd|small) i j a b eq
    · dsimp only at eq
      have e := total a
      have f := total b
      have c := (ends a).2.mpr (by omega)
      have d := (ends b).2.mpr (by omega)
      omega
    · have x : m = 1 := by unfold Legal at a; omega
      subst m
      have e := Bell.edge i 0
      have f := Bell.edge j 0
      simp only [sold] at eq
      simp only [Nat.zero_add] at e f
      unfold Legal at a b
      split at e <;> split at f <;> omega

theorem half_iff :
    Knows m (bell (m+1)) ↔ (m+1)%2 = 1 ∨ m ≤ 1 := by
  constructor
  · intro h
    apply total_iff.mp
    intro i j a b eq
    dsimp only at eq
    exact h i j a b (by unfold bell; rw [eq])
  · intro ok
    have enough := total_iff.mpr ok
    intro i j a b eq
    apply enough _ _ a b
    dsimp only
    unfold bell at eq
    have e := total a
    have f := total b
    have odd := ok
    cases odd with
    | inl o =>
      have c := (ends a).2.mpr (by omega)
      have d := (ends b).2.mpr (by omega)
      unfold repair at e f
      simp only [decide_eq_decide] at eq
      omega
    | inr s =>
      have x : m = 1 := by unfold Legal at a; omega
      subst m
      rw [(ends a).1.mpr rfl,first a] at e
      rw [(ends b).1.mpr rfl,first b] at f
      unfold Legal at a b
      unfold repair at e f
      simp only [decide_eq_decide] at eq
      omega

/- m = r+1 signs and r+2 stalls, with r odd. Close the r interior
   stalls into their own ring. A defect at either end maps to the seam. -/

def core (r : Nat) (u : Card) : Card :=
  if u.k = 1 then ⟨u.b,r⟩ else ⟨1-u.b,u.k-1⟩

def extend (u : Card) : Card := ⟨1-u.b,u.k+1⟩

theorem core_spec (odd : r%2 = 1) (hu : Legal (r+1) u) :
    Legal r (core r u) ∧ repair (core r u) = repair u ∧
    ∀ i < r, qty (core r u) i = qty u (i+1) := by
  unfold Legal at hu
  unfold core
  split <;> refine ⟨?_,?_,?_⟩
  all_goals first
    | (intro i hi; simp only [qty]; (repeat' split) <;> omega)
    | (simp only [Legal,repair] <;> omega)

theorem extend_spec (odd : r%2 = 1) (hu : Legal r u) :
    Legal (r+1) (extend u) ∧ repair (extend u) = repair u ∧
    qty (extend u) 0 + qty u 0 = 1 ∧ qty (extend u) (r+1) = qty u 0 ∧
    ∀ i < r, qty (extend u) (i+1) = qty u i := by
  unfold Legal at hu
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [Legal,extend]; omega
  · simp only [repair,extend]; omega
  · unfold extend
    simp only [qty]
    split <;> split <;> omega
  · unfold extend
    simp only [qty]
    split <;> split <;> omega
  · intro i _
    unfold extend
    simp only [qty]
    split <;> split <;> omega

theorem fixed_interior (odd : r%2 = 1) (s : Nat → Prop) :
    Knows (r+1) (panel (r+2) s) ↔ ∀ i, 1 ≤ i → i ≤ r → s i := by
  constructor
  · intro known i a b
    apply Classical.byContradiction
    intro missed
    have eq : panel (r+2) s ⟨0,i⟩ = panel (r+2) s ⟨0,i+1⟩ := by
      funext j
      by_cases e : j = i
      · subst j
        simp [panel,missed]
      have t : qty ⟨0,i⟩ j = qty ⟨0,i+1⟩ j := by
        simp only [qty]
        (repeat' split) <;> omega
      unfold panel
      rw [t]
    have bad := known ⟨0,i⟩ ⟨0,i+1⟩ (by simp only [Legal]; omega)
      (by simp only [Legal]; omega) eq
    simp only [repair] at bad
    omega
  · intro inside i j a b e
    obtain ⟨x,p,f⟩ := core_spec odd a
    obtain ⟨y,q,g⟩ := core_spec odd b
    rw [← p, ← q]
    apply congrArg repair
    apply card_unique x y
    intro k hk
    rw [f k hk,g k hk]
    have eq := congrFun e (k+1)
    have l : k+1 < r+2 := by omega
    simp only [panel, l, inside (k+1) (by omega) hk, true_and, eq_iff_iff] at eq
    have bit : ∀ w, qty w (k+1) < 2 := by intro w; unfold qty; split <;> omega
    have bi := bit i
    have bj := bit j
    omega

theorem ends_still_open (odd : r%2 = 1) (b : Nat) (bit : b < 2) :
    Legal (r+1) ⟨b,1⟩ ∧ Legal (r+1) ⟨1-b,r+1⟩ ∧
    repair ⟨b,1⟩ = repair ⟨1-b,r+1⟩ ∧
    (∀ i, 1 ≤ i → i ≤ r → qty ⟨b,1⟩ i = qty ⟨1-b,r+1⟩ i) ∧
    qty ⟨b,1⟩ 0 ≠ qty ⟨1-b,r+1⟩ 0 ∧
    qty ⟨b,1⟩ (r+1) ≠ qty ⟨1-b,r+1⟩ (r+1) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [Legal]; omega
  · simp only [Legal]; omega
  · simp only [repair]; omega
  · intro i hl hh
    simp only [qty]
    (repeat' split) <;> omega
  · simp only [qty]; (repeat' split) <;> omega
  · simp only [qty]; (repeat' split) <;> omega

/-- Read only the interior. Out-of-range queries stay out of range. -/
def push (r : Nat) : Tree → Tree
  | .leaf => .leaf
  | .ask i l t => .ask (if i < r then i+1 else r+2) (push r l) (push r t)

theorem push_sound (odd : r%2 = 1) (hu : Legal (r+1) u) (t : Tree) :
    height (push r t) = height t ∧
    logAt (r+2) u (push r t) = logAt r (core r u) t := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask i l t hl ht =>
    simp only [push, height, hl.1, ht.1, logAt, hl.2, ht.2, true_and]
    by_cases hi : i < r
    · have a : i+1 < r+2 := by omega
      simp only [hi, a, ↓reduceIte, (core_spec odd hu).2.2 i hi]
    · simp [hi]

/-- Simulate the lane on the subfamily extend. Its first book is a
complemented read of the first interior stall. Its last book is a copy. -/
def pull (r : Nat) : Tree → Tree
  | .leaf => .leaf
  | .ask i l t =>
    if i = 0 then .ask 0 (pull r t) (pull r l)
    else .ask (if i = r+1 then 0 else i-1) (pull r l) (pull r t)

theorem pull_height (r : Nat) (t : Tree) : height (pull r t) = height t := by
  induction t with
  | leaf => rfl
  | ask i l t hl ht =>
    rw [pull]
    split <;> simp only [height,hl,ht] <;> omega

theorem pull_sound (odd : r%2 = 1) (hu : Legal r u) (hv : Legal r v) (t : Tree)
    (eq : logAt r u (pull r t) = logAt r v (pull r t)) :
    logAt (r+2) (extend u) t = logAt (r+2) (extend v) t := by
  have a := extend_spec odd hu
  have b := extend_spec odd hv
  induction t with
  | leaf => rfl
  | ask i l t hl ht =>
    rw [pull] at eq
    rw [logAt, logAt]
    by_cases z : i = 0
    · subst i
      rw [ite_eq_left (show 0 = (0 : Nat) by rfl), logAt, logAt] at eq
      have x := a.2.2.1
      have y := b.2.2.1
      split at eq <;> split at eq <;> try omega
      · have g := hl (by omega)
        split <;> split <;> omega
      · have g := ht (by omega)
        split <;> split <;> omega
    · rw [ite_eq_right z] at eq
      let j := if i = r+1 then 0 else i-1
      have iffQ : ∀ w, Legal r w →
          (i < r+2 ∧ qty (extend w) i = 1 ↔ j < r ∧ qty w j = 1) := by
        intro w legal
        obtain ⟨_,_,_,last,mid⟩ := extend_spec odd legal
        by_cases h : i = r+1
        · subst i
          simp only [j,ite_eq_left rfl,last]
          omega
        · have hj : j = i-1 := ite_eq_right h
          rw [hj]
          by_cases small : i < r+2
          · have f := mid (i-1) (by omega)
            rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at f
            rw [f]
            omega
          · omega
      have x := iffQ u hu
      have y := iffQ v hv
      change logAt r u (.ask j (pull r l) (pull r t)) =
        logAt r v (.ask j (pull r l) (pull r t)) at eq
      rw [logAt,logAt] at eq
      split at eq <;> split at eq <;> try omega
      · have g := ht (by omega)
        split <;> split <;> omega
      · have g := hl (by omega)
        split <;> split <;> omega

theorem lane_budget (odd : r%2 = 1) (q : Nat) :
    (∃ t, height t ≤ q ∧ Knows (r+1) (record (r+2) t)) ↔ 2*r ≤ 2^q := by
  rw [← adaptive_iff odd q]
  constructor
  · rintro ⟨t,d,h⟩
    refine ⟨pull r t, by rw [pull_height]; exact d, ?_⟩
    intro i j hi hj eq
    obtain ⟨a,p,_⟩ := extend_spec odd hi
    obtain ⟨b,f,_⟩ := extend_spec odd hj
    rw [← p, ← f]
    exact h _ _ a b (pull_sound odd hi hj t eq)
  · rintro ⟨t,d,h⟩
    have aux : height (push r t) = height t := (push_sound odd
      (u:=⟨0,1⟩) (by simp only [Legal]; omega) t).1
    refine ⟨push r t, by omega, ?_⟩
    intro i j hi hj eq
    obtain ⟨a,p,_⟩ := core_spec odd hi
    obtain ⟨b,f,_⟩ := core_spec odd hj
    rw [← p, ← f]
    unfold record at eq
    rw [(push_sound odd hi t).2, (push_sound odd hj t).2] at eq
    exact h _ _ a b eq

theorem open_seventeen :
    (∃ t, height t ≤ 5 ∧ Knows 16 (record 17 t)) ∧
    ¬(∃ t, height t ≤ 4 ∧ Knows 16 (record 17 t)) := by
  rw [lane_budget (r:=15) (by decide),lane_budget (r:=15) (by decide)]
  decide

/- An even line has a simpler reduction. The last book duplicates the
first, so retain one copy and run the odd-ring audit unchanged. -/

def omitLast (m : Nat) : Tree → Tree
  | .leaf => .leaf
  | .ask i l t => .ask (if i = m then m+1 else i) (omitLast m l) (omitLast m t)

def repeatFirst (m : Nat) : Tree → Tree
  | .leaf => .leaf
  | .ask i l t => .ask (if i = m then 0 else i) (repeatFirst m l) (repeatFirst m t)

theorem duplicate (odd : m%2 = 1) (hu : Legal m u) (t : Tree) :
    height (omitLast m t) = height t ∧ height (repeatFirst m t) = height t ∧
    logAt (m+1) u (omitLast m t) = logAt m u t ∧
    logAt m u (repeatFirst m t) = logAt (m+1) u t := by
  induction t with
  | leaf => exact ⟨rfl,rfl,rfl,rfl⟩
  | ask i l t hl ht =>
    simp only [omitLast,repeatFirst,height,hl.1,ht.1,hl.2.1,ht.2.1,logAt,hl.2.2.1,
      ht.2.2.1,hl.2.2.2,ht.2.2.2,true_and]
    by_cases e : i = m
    · subst i
      simp [(ends hu).1.mpr odd,show 0 < m by omega]
    · have g : i < m+1 ↔ i < m := by omega
      simp [e,g]

theorem even_budget (odd : m%2 = 1) (q : Nat) :
    (∃ t, height t ≤ q ∧ Knows m (record (m+1) t)) ↔ 2*m ≤ 2^q := by
  rw [← adaptive_iff odd q]
  have a : Legal m ⟨0,1⟩ := by simp only [Legal]; omega
  constructor
  · rintro ⟨t,d,h⟩
    refine ⟨repeatFirst m t, by rw [(duplicate odd a t).2.1]; exact d,?_⟩
    intro i j hi hj eq
    unfold record at eq
    rw [(duplicate odd hi t).2.2.2,(duplicate odd hj t).2.2.2] at eq
    exact h _ _ hi hj eq
  · rintro ⟨t,d,h⟩
    refine ⟨omitLast m t, by rw [(duplicate odd a t).1]; exact d,?_⟩
    intro i j hi hj eq
    unfold record at eq
    rw [(duplicate odd hi t).2.2.1,(duplicate odd hj t).2.2.1] at eq
    exact h _ _ hi hj eq

theorem even_fixed (odd : m%2 = 1) (s : Nat → Prop) :
    Knows m (panel (m+1) s) ↔
      (s 0 ∨ s m) ∧ ∀ i, 1 ≤ i → i < m → s i := by
  let f : Nat → Prop := fun i => s i ∨ (i = 0 ∧ s m)
  have readEq : ∀ a b, Legal m a → Legal m b →
      (panel (m+1) s a = panel (m+1) s b ↔ panel m f a = panel m f b) := by
    intro a b ha hb
    constructor
    · intro eq
      funext i
      have g := congrFun eq i
      have last := congrFun eq m
      simp only [panel,(ends ha).1.mpr odd,(ends hb).1.mpr odd,eq_iff_iff] at last
      simp only [panel,eq_iff_iff] at g
      simp only [panel,f,eq_iff_iff]
      by_cases h : i = 0
      · subst i; grind only
      · grind only
    · intro eq
      funext i
      have g := congrFun eq i
      have firstEq := congrFun eq 0
      simp only [panel,f,eq_iff_iff] at g firstEq ⊢
      by_cases h : i = m
      · subst i
        rw [(ends ha).1.mpr odd,(ends hb).1.mpr odd]
        grind only
      · by_cases z : i = 0
        · subst i; grind only
        · grind only
  have eq : Knows m (panel (m+1) s) ↔ Knows m (panel m f) := by
    constructor
    · exact fun h a b ha hb e => h a b ha hb ((readEq a b ha hb).mpr e)
    · exact fun h a b ha hb e => h a b ha hb ((readEq a b ha hb).mp e)
  rw [eq, fixed_iff odd]
  unfold f
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by omega), fun i a b => (h i b).resolve_right (by omega)⟩
  · rintro ⟨a,b⟩ i hi
    by_cases z : i = 0
    · subst i; simpa
    · exact Or.inl (b i (by omega) hi)

end Lane
