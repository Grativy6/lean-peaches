import Bell

/-!
# Under the cloth

Zero-based sign j is Bell's cut j+1. There are m signs and n stalls.
Use n = m on an odd ring, n = m+1 on a line. The corrected pair
sold 2*s pies. An observer knows s and the public cover rule, sees the
covered locations, and sees no action under the cloth.
-/

namespace Covers
open Bell

def card (s j : Nat) : Card := ⟨(s+j)%2,j+1⟩
def sale (s j i : Nat) := qty (card s j) i

variable {m n s budget : Nat}

theorem valid (hs : s < 2) (j : Nat) :
    (Legal m (card s j) ↔ j < m) ∧ repair (card s j) = 2*s := by
  simp only [card, Legal, repair]
  omega

theorem exhaustive {u : Card} (h : Legal m u) :
    ∃ s j, s < 2 ∧ j < m ∧ u = card s j ∧ repair u = 2*s := by
  cases u with
  | mk b k =>
    simp only [Legal] at h
    refine ⟨(b+k-1)%2,k-1,by omega,by omega,?_,rfl⟩
    simp only [card,Card.mk.injEq]
    omega

theorem formula (s j i : Nat) :
    sale s j i = if i ≤ j then (s+j+i)%2 else (s+j+i+1)%2 := by
  unfold sale card qty
  dsimp only
  (repeat' split) <;> omega

theorem binary (s j i : Nat) : sale s j i < 2 := by
  rw [formula]
  split <;> omega

/-- Privacy here means both sales remain possible at each individual stall.
Different stalls may use different witnesses. -/
def Private (n s : Nat) (P : Nat → Prop) :=
  ∀ i < n, ∃ j k, P j ∧ P k ∧ sale s j i ≠ sale s k i

def Triple (P : Nat → Prop) :=
  ∃ a b c, P a ∧ P b ∧ P c ∧ a < b ∧ b < c ∧
    a%2 ≠ b%2 ∧ b%2 ≠ c%2

private theorem least {P : Nat → Prop} (existsP : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i,hi⟩ := existsP
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases smaller : ∃ j, P j ∧ j < i
    · obtain ⟨j,hj,lt⟩ := smaller
      exact ih j lt hj
    · exact ⟨i,hi,fun j hj => Nat.le_of_not_gt (fun lt => smaller ⟨j,hj,lt⟩)⟩

private theorem alternative {P : Nat → Prop} (h : Private n s P)
    {i : Nat} (hi : i < n) (a : Nat) : ∃ j, P j ∧ sale s a i ≠ sale s j i := by
  obtain ⟨j,k,hj,hk,ne⟩ := h i hi
  by_cases e : sale s a i = sale s j i
  · exact ⟨k,hk,by rw [e]; exact ne⟩
  · exact ⟨j,hj,e⟩

/-- The observer's actual set of possible faults must contain three signs
in increasing order with two odd gaps. Counting covered signs alone can fail. -/
theorem private_iff {P : Nat → Prop} (pos : 0 < n) (bound : ∀ i, P i → i < n) :
    Private n s P ↔ Triple P := by
  constructor
  · intro h
    obtain ⟨j,_,hj,_,_⟩ := h 0 pos
    obtain ⟨a,ha,amin⟩ := least (P:=P) ⟨j,hj⟩
    obtain ⟨b,⟨hb,db⟩,bmin⟩ := least (alternative h pos a)
    have ab := amin b hb
    rw [formula,formula] at db
    simp only [Nat.zero_le, ↓reduceIte] at db
    obtain ⟨c,hc,dc⟩ := alternative h (bound b hb) b
    have step : c < b → a%2 = c%2 := by
      intro lt
      by_cases e : sale s a 0 = sale s c 0
      · rw [formula,formula] at e
        simp only [Nat.zero_le, ↓reduceIte] at e
        omega
      · exact False.elim (Nat.not_le_of_gt lt (bmin c ⟨hc,e⟩))
    rw [formula,formula] at dc
    simp only [Nat.le_refl, ↓reduceIte] at dc
    refine ⟨a,b,c,ha,hb,hc,by omega,?_⟩
    split at dc <;> omega
  · rintro ⟨a,b,c,ha,hb,hc,ab,bc,p,q⟩ i _
    by_cases eq : sale s a i = sale s b i
    · refine ⟨b,c,hb,hc,?_⟩
      rw [formula,formula] at eq ⊢
      split at eq <;> split at eq <;> (repeat' split) <;> omega
    · exact ⟨a,b,ha,hb,eq⟩

/-- A report lists all covered signs. The public rule may allow several reports
at the same fault location. Only reports it can actually produce are tested. -/
def Works (m n s budget : Nat) (R : Nat → List Nat → Prop) :=
  (∀ j < m, ∃ mask, R j mask) ∧
  (∀ j < m, ∀ mask, R j mask → j ∈ mask ∧ mask.length ≤ budget ∧
    Private n s (fun k => k < m ∧ R k mask))

private theorem space {P : Nat → Prop} {mask : List Nat}
    (t : Triple P) (covered : ∀ j, P j → j ∈ mask) : 3 ≤ mask.length := by
  obtain ⟨a,b,c,ha,hb,hc,h,k,_⟩ := t
  have distinct : [a,b,c].Nodup := by simp; omega
  have sub : [a,b,c] ⊆ mask := by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl
    · exact covered _ ha
    · exact covered _ hb
    · exact covered _ hc
  exact distinct.length_le_of_subset sub

def slide (m j : Nat) (mask : List Nat) :=
  j ∈ mask ∧ ∃ a, a+2 < m ∧ mask = [a,a+1,a+2]

theorem moving_iff (pos : 0 < m) (size : m ≤ n) :
    (∃ R, Works m n s budget R) ↔ 3 ≤ m ∧ 3 ≤ budget := by
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨L,hL⟩ := h.1 0 pos
    obtain ⟨_,cost,privacy⟩ := h.2 0 pos L hL
    have triple := (private_iff (by omega) (fun k hk => Nat.lt_of_lt_of_le hk.1 size)).mp privacy
    have low := space (mask:=L) triple (fun j hj => (h.2 j hj.1 L hj.2).1)
    obtain ⟨a,b,c,_,_,⟨cfit,_⟩,ab,bc,_⟩ := triple
    omega
  · rintro ⟨len,cost⟩
    refine ⟨slide m,?_,?_⟩
    · intro j hj
      let a := min j (m-3)
      refine ⟨[a,a+1,a+2],?_,a,by unfold a; omega,rfl⟩
      simp only [List.mem_cons, List.not_mem_nil]
      unfold a
      omega
    · rintro j _ L ⟨inside,a,fit,rfl⟩
      refine ⟨inside,cost,?_⟩
      apply (private_iff (by omega) (fun k hk => Nat.lt_of_lt_of_le hk.1 size)).mpr
      refine ⟨a,a+1,a+2,?_,?_,?_,by omega,by omega,by omega,by omega⟩
      all_goals exact ⟨by omega,by simp,a,fit,rfl⟩

/-- A public deterministic choice. Its fibres partition the possible locations. -/
def Fixed (m n s budget : Nat) :=
  ∃ f : Nat → List Nat, Works m n s budget (fun j mask => f j = mask)

private theorem split_count (L : List Nat) (p : Nat → Bool) :
    (L.filter p).length + (L.filter (fun i => !(p i))).length = L.length := by
  induction L with
  | nil => rfl
  | cons i t ih =>
    cases h : p i <;> simp [List.filter,h] <;> omega

private theorem count_groups {f : Nat → List Nat}
    (h : Works m n s budget (fun j mask => f j = mask)) (pos : 0 < n)
    (size : m ≤ n) (xs : List Nat) (unique : xs.Nodup)
    (bounded : ∀ j ∈ xs, j < m)
    (closed : ∀ j ∈ xs, ∀ k < m, f k = f j → k ∈ xs) :
    ∃ g : Nat, 3*g ≤ xs.length ∧ xs.length ≤ budget*g := by
  by_cases empty : xs = []
  · subst xs; exact ⟨0,by simp,by simp⟩
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil xs empty
  let p := fun k => decide (f k = f j)
  let block := xs.filter p
  let rest := xs.filter (fun k => !(p k))
  have splitSize : block.length + rest.length = xs.length := split_count xs p
  obtain ⟨_,cost,privacy⟩ := h.2 j (bounded j hj) (f j) rfl
  have triple := (private_iff pos (fun i hi => Nat.lt_of_lt_of_le hi.1 size)).mp privacy
  have low : 3 ≤ block.length := by
    apply space triple
    intro i hi
    exact List.mem_filter.mpr ⟨closed j hj i hi.1 hi.2,decide_eq_true hi.2⟩
  have sub : block ⊆ f j := by
    intro k hk
    obtain ⟨a,b⟩ := List.mem_filter.mp hk
    exact (h.2 k (bounded k a) (f j) (of_decide_eq_true b)).1
  have distinct : block.Nodup := List.filter_sublist.nodup unique
  have high := Nat.le_trans (distinct.length_le_of_subset sub) cost
  have short : rest.length < xs.length := by omega
  have bd : ∀ i ∈ rest, i < m := fun i hi => bounded i (List.mem_filter.mp hi).1
  have cl : ∀ i ∈ rest, ∀ k < m, f k = f i → k ∈ rest := by
    intro i hi k hk eq
    obtain ⟨a,b⟩ := List.mem_filter.mp hi
    exact List.mem_filter.mpr ⟨closed i a k hk eq, by simp only [p,eq]; exact b⟩
  obtain ⟨g,l,r⟩ := count_groups h pos size rest (List.filter_sublist.nodup unique) bd cl
  refine ⟨g+1,by omega,?_⟩
  rw [Nat.mul_succ]
  omega
termination_by xs.length
decreasing_by exact short

private theorem construct (g : Nat) (lo : 3*g ≤ m) (hi : m ≤ budget*g)
    (size : m ≤ n) (pos : 0 < n) : Fixed m n s budget := by
  induction g generalizing m with
  | zero =>
    simp only [Nat.mul_zero] at hi
    exact ⟨fun _ => [],by intro j hj; omega,by intro j hj; omega⟩
  | succ g ih =>
    rw [Nat.mul_succ] at hi
    have base : 3 ≤ budget := by
      by_cases h : 3 ≤ budget
      · exact h
      · have e := Nat.mul_le_mul_right g (show budget ≤ 2 by omega)
        omega
    let start := max (3*g) (m-budget)
    have low : 3*g ≤ start := by unfold start; omega
    have high : start ≤ budget*g := by
      have k := Nat.mul_le_mul_right g base
      unfold start
      omega
    have wide : start+3 ≤ m := by unfold start; omega
    have narrow : m-start ≤ budget := by unfold start; omega
    obtain ⟨f,h⟩ := ih low high (by omega)
    let L := List.range' start (m-start)
    let F := fun i => if i < start then f i else L
    refine ⟨F,fun j _ => ⟨F j,rfl⟩,?_⟩
    rintro j hj M rfl
    by_cases left : j < start
    · obtain ⟨inside,cost,priv⟩ := h.2 j left (f j) rfl
      have same : F j = f j := ite_eq_left left
      rw [same]
      refine ⟨inside,cost,?_⟩
      intro i hi'
      obtain ⟨a,b,⟨ha,fa⟩,⟨hb,fb⟩,ne⟩ := priv i hi'
      exact ⟨a,b,⟨by omega,(ite_eq_left ha).trans fa⟩,⟨by omega,(ite_eq_left hb).trans fb⟩,ne⟩
    · have same : F j = L := ite_eq_right left
      rw [same]
      refine ⟨?_,?_,?_⟩
      · simp only [L,List.mem_range'_1]
        omega
      · simpa only [L,List.length_range'] using narrow
      · apply (private_iff pos (fun k hk => Nat.lt_of_lt_of_le hk.1 size)).mpr
        refine ⟨start,start+1,start+2,?_,?_,?_,by omega,by omega,by omega,by omega⟩
        all_goals exact ⟨by omega,ite_eq_right (by omega)⟩

/-- A sharp capacity rule even for masks with gaps and nonlocal public rules. -/
theorem fixed_iff (pos : 0 < m) (size : m ≤ n) :
    Fixed m n s budget ↔ m ≤ budget * (m/3) := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨g,a,b⟩ := count_groups h (by omega) size (List.range m) List.nodup_range
      (fun _ hj => List.mem_range.mp hj) (fun _ _ _ hk _ => List.mem_range.mpr hk)
    simp only [List.length_range] at a b
    exact Nat.le_trans b (Nat.mul_le_mul_left _ (by omega))
  · intro hi
    exact construct (m/3) (by omega) hi size (by omega)

theorem christmas (s : Nat) :
    (∃ R, Works 17 17 s 3 R) ∧ ¬(∃ R, Works 17 17 s 2 R) ∧
    Fixed 17 17 s 4 ∧ ¬ Fixed 17 17 s 3 ∧
    Fixed 16 17 s 4 ∧ ¬ Fixed 16 17 s 3 := by
  simp only [moving_iff (m:=17) (n:=17) (by decide) (by decide),
    fixed_iff (m:=17) (n:=17) (by decide) (by decide),
    fixed_iff (m:=16) (n:=17) (by decide) (by decide)]
  decide

/-- If the correction itself was never announced, leave just the repaired
sign covered. The two opposite sales patterns agree on everything visible. -/
theorem silent (j i : Nat) : sale 0 j i + sale 1 j i = 1 := by
  rw [formula,formula]
  split <;> omega

theorem uncovered (pos : 0 < n) (s j : Nat) :
    ¬Private n s (fun k => k = j) := by
  intro h
  obtain ⟨a,b,rfl,rfl,ne⟩ := h 0 pos
  contradiction

/- A stricter standard. A weight is the number of equal tickets for a fault
location. Give both distributions the same positive total by taking a common
denominator. Each sale total below is the number of tickets with that sale.
Index m repeats the first stall on a ring and is the last stall on a line. -/

def tickets (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tickets w k + w k

def soldOn (s : Nat) (w : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => soldOn s w i k + w k * sale s k i

theorem seam (odd : m%2 = 1) (hs : s < 2) (w : Nat → Nat) :
    soldOn s w m m = soldOn s w 0 m := by
  suffices ∀ k ≤ m, soldOn s w m k = soldOn s w 0 k from this m (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have e := (encoded odd ((valid hs k).1.mpr h)).2.2.1
    rw [soldOn, soldOn, ih (by omega)]
    unfold sale
    rw [e]

private theorem ticket_balance (hs : s < 2) (w : Nat → Nat) (i k : Nat) :
    soldOn s w i k + soldOn s w (i+1) k + (if i < k then w i else 0) =
      tickets w k + (if i < k then w i * (2*s) else 0) := by
  induction k with
  | zero => simp [soldOn,tickets]
  | succ k ih =>
    have e := edge (card s k) i
    rw [(valid (m:=k+1) hs k).2] at e
    have f := congrArg (fun t => w k * t) e
    simp only [Nat.mul_add,show (card s k).k = k+1 from rfl] at f
    rw [soldOn,soldOn,tickets]
    unfold sale
    by_cases a : i = k
    · subst i
      simp only [↓reduceIte] at f
      split at ih <;> split <;> omega
    · have ne : i+1 ≠ k+1 := by omega
      rw [ite_eq_right ne,Nat.mul_one] at f
      split at ih <;> split <;> omega

/-- If every baker keeps exactly the same odds, no location can lose weight. -/
theorem same_odds_iff (hs : s < 2) (w v : Nat → Nat)
    (sameSize : tickets w m = tickets v m) :
    (∀ i ≤ m, soldOn s w i m = soldOn s v i m) ↔ (∀ j < m, w j = v j) := by
  constructor
  · intro keep j hj
    have x := ticket_balance hs w j m
    have y := ticket_balance hs v j m
    rw [ite_eq_left hj,ite_eq_left hj,keep j (by omega),keep (j+1) hj,sameSize] at x
    rw [ite_eq_left hj,ite_eq_left hj] at y
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl|rfl <;> simp only [Nat.mul_zero, Nat.mul_one] at x y <;> omega
  · intro all i _
    suffices ∀ k ≤ m, soldOn s w i k = soldOn s v i k from this m (Nat.le_refl _)
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro h
      rw [soldOn,soldOn,ih (by omega),all k h]

theorem odds_need_all (hs : s < 2) (w v : Nat → Nat) (mask : List Nat)
    (full : ∀ j < m, 0 < w j) (possible : ∀ j < m, 0 < v j → j ∈ mask)
    (sameSize : tickets w m = tickets v m)
    (sameSales : ∀ i ≤ m, soldOn s w i m = soldOn s v i m) : m ≤ mask.length := by
  have sub : List.range m ⊆ mask := by
    intro j h
    have hj := List.mem_range.mp h
    apply possible j hj
    rw [← (same_odds_iff hs w v sameSize).mp sameSales j hj]
    exact full j hj
  simpa using List.nodup_range.length_le_of_subset sub

/-- If the repaired numeral remains in view, every other card with
the same visible value on that sign is identical, regardless of other covers. -/
theorem visible_repair {u v : Card} (hu : Legal m u) (hv : Legal m v)
    (shown : qty u (u.k-1) + qty u (u.k-1+1) =
             qty v (u.k-1) + qty v (u.k-1+1)) : u = v := by
  have k := Nat.sub_add_cancel hu.2.1
  rw [edge,edge,ite_eq_left k] at shown
  unfold Legal at hu hv
  unfold repair at shown
  cases u
  cases v
  simp only [Card.mk.injEq] at *
  split at shown <;> omega

/-- A known instruction to start at the bad sign defeats even a wide cloth. -/
theorem anchored (pos : 0 < n) (s j extra : Nat) :
    ¬ Private n s (fun k => List.range' k (extra+1) = List.range' j (extra+1)) := by
  intro h
  apply uncovered pos s j
  intro i hi
  obtain ⟨a,b,x,y,d⟩ := h i hi
  refine ⟨a,b,?_,?_,d⟩
  · rw [List.range'_succ, List.range'_succ] at x
    exact (List.cons.inj x).1
  · rw [List.range'_succ, List.range'_succ] at y
    exact (List.cons.inj y).1

end Covers
