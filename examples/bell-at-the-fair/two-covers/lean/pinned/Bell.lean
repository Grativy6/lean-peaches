import Std

/-!
# The Bell at the Pie Fair
The binary fair, 25 December 2026.

Stalls are indexed from 0. Sign k (1 through n) adds stalls k-1 and k,
where stall n repeats stall 0. The public signs all say one. Exactly one
is wrong. Sales are binary and reads are exact. The observer may only open
one stall book at a time. No claims are made about other observation laws.
-/

namespace Bell

structure Card where
  b : Nat
  k : Nat
  deriving DecidableEq, Repr

def Legal (n : Nat) (u : Card) := u.b < 2 ∧ 1 ≤ u.k ∧ u.k ≤ n
def qty (u : Card) (i : Nat) :=
  if i < u.k then (u.b + i) % 2 else (u.b + i + 1) % 2
def repair (u : Card) := 2 * ((u.b + u.k - 1) % 2)

def Ledger (n : Nat) (x : Nat → Nat) (k : Nat) :=
  1 ≤ k ∧ k ≤ n ∧ x n = x 0 ∧ (∀ i ≤ n, x i < 2) ∧
  ∀ i < n, (x i + x (i+1) ≠ 1 ↔ i+1 = k)

variable {n : Nat} {u v : Card}

theorem edge (u : Card) (i : Nat) :
    qty u i + qty u (i+1) = if i+1 = u.k then repair u else 1 := by
  unfold qty repair
  split <;> split <;> split <;> omega

theorem first (hu : Legal n u) : qty u 0 = u.b := by
  unfold Legal at hu
  unfold qty
  split <;> omega

theorem encoded (odd : n % 2 = 1) (hu : Legal n u) :
    Ledger n (qty u) u.k := by
  obtain ⟨hb,hk,hn⟩ := hu
  refine ⟨hk, hn, ?_, ?_, ?_⟩
  · unfold qty
    split <;> split <;> omega
  · intro i _
    unfold qty
    split <;> omega
  · intro i _
    rw [edge]
    unfold repair
    split <;> omega

theorem recovered {x : Nat → Nat} {k : Nat} (h : Ledger n x k) :
    Legal n ⟨x 0,k⟩ ∧ ∀ i ≤ n, x i = qty ⟨x 0,k⟩ i := by
  obtain ⟨hk,hn,_,binary,sign⟩ := h
  have hu : Legal n ⟨x 0,k⟩ := ⟨binary 0 (by omega),hk,hn⟩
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
    unfold qty at d ⊢
    simp only at d ⊢
    split at d <;> split <;> omega

theorem ledger_iff (odd : n % 2 = 1) (x : Nat → Nat) (k : Nat) :
    Ledger n x k ↔ Legal n ⟨x 0,k⟩ ∧ ∀ i ≤ n, x i = qty ⟨x 0,k⟩ i := by
  refine ⟨recovered, ?_⟩
  rintro ⟨hu,hx⟩
  obtain ⟨a,b,c,d,e⟩ := encoded odd hu
  refine ⟨a,b,?_,?_,?_⟩
  · exact (hx n (by omega)).trans (c.trans (hx 0 (by omega)).symm)
  · intro i hi
    rw [hx i hi]
    exact d i hi
  · intro i hi
    rw [hx i (by omega), hx (i+1) hi]
    exact e i hi

theorem card_unique (hu : Legal n u) (hv : Legal n v)
    (h : ∀ i < n, qty u i = qty v i) : u = v := by
  unfold Legal at hu hv
  have f := h 0 (by omega)
  rw [first hu, first hv] at f
  have g : u.k = v.k := by
    apply Classical.byContradiction
    intro bad
    have m := h (min u.k v.k) (by omega)
    unfold qty at m
    split at m <;> split at m <;> omega
  cases u
  cases v
  simp_all

/-- Labels in [0,2n) interleave both starting bits at each cut. -/
def fromIndex (i : Nat) : Card := ⟨i % 2,i / 2 + 1⟩
def toIndex (u : Card) := 2 * (u.k - 1) + u.b

theorem indices (i : Nat) :
    (Legal n (fromIndex i) ↔ i < 2*n) ∧ toIndex (fromIndex i) = i := by
  simp only [Legal, fromIndex, toIndex]
  omega

theorem inverse (hu : Legal n u) : fromIndex (toIndex u) = u := by
  cases u
  simp only [Legal, fromIndex, toIndex, Card.mk.injEq] at *
  omega

/-- A transcript cannot separate a third ledger which gives the same answers
at every coordinate shared by two ledgers already in one transcript class. -/
def Direct {α : Type} (n : Nat) (log : Card → α) :=
  ∀ u v w, log u = log v →
    (∀ i < n, qty u i = qty v i → qty u i = qty w i) → log u = log w

def Knows {α : Type} (n : Nat) (log : Card → α) :=
  ∀ u v, Legal n u → Legal n v → log u = log v → repair u = repair v

def Identifies {α : Type} (n : Nat) (log : Card → α) :=
  ∀ u v, Legal n u → Legal n v → log u = log v → u = v

private theorem ordered {α : Type} {log : Card → α} (odd : n % 2 = 1)
    (probe : Direct n log) (h : ∀ i j, Legal n i → Legal n j → log u = log i → log u = log j → repair i = repair j)
    (hu : Legal n u) (hv : Legal n v) (same : log u = log v) (ord : u.k ≤ v.k) :
    u = v := by
  unfold Legal at hu hv
  by_cases b : u.b = v.b
  · by_cases k : u.k = v.k
    · cases u
      cases v
      simp_all
    · have t : log u = log ⟨u.b,u.k+1⟩ := by
        apply probe u v _ same
        intro i _ eq
        simp only [qty] at eq ⊢
        split at eq <;> split at eq <;> (repeat' split) <;> omega
      have bad := h u ⟨u.b,u.k+1⟩ hu (by simp only [Legal]; omega) rfl t
      simp only [repair] at bad
      omega
  · have t : log u = log ⟨u.b,1⟩ := by
      apply probe u v _ same
      intro i _ eq
      simp only [qty] at eq ⊢
      split at eq <;> split at eq <;> (repeat' split) <;> omega
    have r : log u = log ⟨v.b,n⟩ := by
      apply probe u v _ same
      intro i _ eq
      simp only [qty] at eq ⊢
      split at eq <;> split at eq <;> (repeat' split) <;> omega
    have bad := h ⟨u.b,1⟩ ⟨v.b,n⟩ (by simp only [Legal]; omega)
      (by simp only [Legal]; omega) t r
    simp only [repair] at bad
    omega

/-- Even an individual transcript with a settled correction identifies a full ledger. -/
theorem local_disclosure {α : Type} {log : Card → α}
    (odd : n % 2 = 1) (p : Direct n log) (a : α)
    (settled : ∀ i j, Legal n i → Legal n j → log i = a → log j = a →
      repair i = repair j) (hu : Legal n u) (hv : Legal n v)
    (x : log u = a) (y : log v = a) : u = v := by
  cases Nat.le_total u.k v.k with
  | inl l =>
    exact ordered (u := u) (v := v) odd p
      (fun i j hi hj ei ej => settled i j hi hj (ei.symm.trans x) (ej.symm.trans x))
      hu hv (x.trans y.symm) l
  | inr r =>
    exact (ordered (u := v) (v := u) odd p
      (fun i j hi hj ei ej => settled i j hi hj (ei.symm.trans y) (ej.symm.trans y))
      hv hu (y.trans x.symm) r).symm

theorem disclosure_iff {α : Type} {log : Card → α} (odd : n % 2 = 1) (p : Direct n log) :
    Knows n log ↔ Identifies n log := by
  constructor
  · intro h i j hi hj e
    exact local_disclosure odd p (log i)
      (fun a b ha hb ea eb => h a b ha hb (ea.trans eb.symm)) hi hj rfl e.symm
  · intro h i j hi hj e
    exact congrArg repair (h i j hi hj e)

/-- A fixed set of direct readings, in any order. -/
def panel (n : Nat) (s : Nat → Prop) (u : Card) (i : Nat) : Prop :=
  i < n ∧ s i ∧ qty u i = 1

private theorem same_panel {s : Nat → Prop}
    (f : ∀ i < n, s i → qty u i = qty v i) : panel n s u = panel n s v := by
  funext i
  apply propext
  unfold panel
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,(f i a b).symm.trans c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,(f i a b).trans c⟩

theorem fixed_iff (odd : n % 2 = 1) (s : Nat → Prop) :
    Knows n (panel n s) ↔ ∀ i < n, s i := by
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro no
    by_cases z : i = 0
    · have pair : panel n s ⟨0,1⟩ = panel n s ⟨1,n⟩ := by
        apply same_panel
        intro j hj sj
        have d : j ≠ i := by intro e; exact no (e ▸ sj)
        simp only [qty]
        split <;> omega
      have bad := h ⟨0,1⟩ ⟨1,n⟩ (by simp only [Legal]; omega)
        (by simp only [Legal]; omega) pair
      simp only [repair] at bad
      omega
    · have pair : panel n s ⟨0,i⟩ = panel n s ⟨0,i+1⟩ := by
        apply same_panel
        intro j hj sj
        have d : j ≠ i := by intro e; exact no (e ▸ sj)
        simp only [qty]
        split <;> split <;> omega
      have bad := h ⟨0,i⟩ ⟨0,i+1⟩ (by simp only [Legal]; omega)
        (by simp only [Legal]; omega) pair
      simp only [repair] at bad
      omega
  · intro all i j hi hj eq
    apply congrArg repair
    apply card_unique hi hj
    intro k hk
    have e := congrFun eq k
    have a := (encoded odd hi).2.2.2.1 k (by omega)
    have b := (encoded odd hj).2.2.2.1 k (by omega)
    simp only [panel, hk, all k hk, true_and, eq_iff_iff] at e
    omega

/- Finite deterministic trees. At an internal node read just stall i.
   Out-of-range queries return the same dummy value for every ledger. -/
inductive Tree where
  | leaf
  | ask (i : Nat) (left right : Tree)

def height : Tree → Nat
  | .leaf => 0
  | .ask _ l r => max (height l) (height r) + 1

def logAt (n : Nat) (u : Card) : Tree → Nat
  | .leaf => 0
  | .ask i l r =>
    if i < n ∧ qty u i = 1 then 2 * logAt n u r + 1 else 2 * logAt n u l

def record (n : Nat) (t : Tree) (u : Card) := logAt n u t

theorem tree_direct (n : Nat) (t : Tree) : Direct n (record n t) := by
  unfold Direct record
  induction t with
  | leaf => intros; rfl
  | ask i l r il ir =>
    intro a b c same mid
    simp only [logAt] at same ⊢
    have p : (i < n ∧ qty a i = 1) ↔ (i < n ∧ qty b i = 1) := by
      split at same <;> split at same <;> omega
    have e : (i < n ∧ qty a i = 1) ↔ (i < n ∧ qty c i = 1) := by
      by_cases hi : i < n
      · have bit : ∀ u, qty u i < 2 := by intro u; unfold qty; split <;> omega
        have ba := bit a
        have bb := bit b
        rw [mid i hi (by omega)]
      · simp [hi]
    by_cases h : i < n ∧ qty a i = 1
    · rw [ite_eq_left h, ite_eq_left (p.mp h)] at same
      rw [ite_eq_left h, ite_eq_left (e.mp h), ir a b c (by omega) mid]
    · rw [ite_eq_right h, ite_eq_right (mt p.mpr h)] at same
      rw [ite_eq_right h, ite_eq_right (mt e.mpr h), il a b c (by omega) mid]

theorem tree_range (n : Nat) (t : Tree) (u : Card) (q : Nat) (hq : height t ≤ q) :
    logAt n u t < 2^q := by
  induction t generalizing q with
  | leaf => simp [logAt, Nat.two_pow_pos]
  | ask i l r il ir =>
    simp only [height] at hq
    cases q with
    | zero => omega
    | succ q =>
      have a := il q (by omega)
      have b := ir q (by omega)
      rw [Nat.pow_succ, logAt]
      split <;> omega

theorem capacity (odd : n % 2 = 1) (t : Tree) (q : Nat) (d : height t ≤ q)
    (h : Knows n (record n t)) : 2*n ≤ 2^q := by
  let e : Fin (2*n) → Fin (2^q) := fun i =>
    ⟨logAt n (fromIndex i.val) t, tree_range n t _ q d⟩
  have inj : Function.Injective e := by
    intro i j h'
    have f := (disclosure_iff odd (tree_direct n t)).mp h _ _
      ((indices _).1.mpr i.isLt) ((indices _).1.mpr j.isLt)
      (congrArg Fin.val h')
    apply Fin.ext
    exact ((indices (n:=n) i.val).2.symm.trans (congrArg toIndex f)).trans
      (indices (n:=n) j.val).2
  have unique : ((List.finRange (2*n)).map e).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp inj.ne)
  have incl : (List.finRange (2*n)).map e ⊆ List.finRange (2^q) :=
    fun a _ => List.mem_finRange a
  simpa using unique.length_le_of_subset incl

/- A different question. Only the fair sees the actual sum. -/
def sold (u : Card) : Nat → Nat
  | 0 => 0
  | i+1 => sold u i + qty u i

private theorem balance (hu : Legal n u) (i : Nat) :
    2 * sold u i + qty u i + (if u.k ≤ i then 1 else 0) =
      i + u.b + (if u.k ≤ i then repair u else 0) := by
  induction i with
  | zero =>
    rw [sold, first hu]
    unfold Legal at hu
    split <;> omega
  | succ i ih =>
    rw [sold]
    have e := edge u i
    split at e <;> split at ih <;> split <;> omega

theorem total_law (odd : n % 2 = 1) (hu : Legal n u) :
    2 * sold u n + 1 = n + repair u := by
  have e := balance hu n
  rw [(encoded odd hu).2.2.1, first hu, ite_eq_left hu.2.2, ite_eq_left hu.2.2] at e
  omega

def bell (n : Nat) (u : Card) : Bool := decide (n < 2 * sold u n)

theorem bell_law (odd : n % 2 = 1) (hu : Legal n u) :
    repair u = if bell n u then 2 else 0 := by
  have h := total_law odd hu
  unfold bell
  simp only [decide_eq_true_eq]
  unfold repair at *
  split <;> omega

/-- For either sound, every fault location remains possible with a unique starting bit. -/
theorem all_locations (odd : n % 2 = 1) (sound : Bool) (k : Nat)
    (hk : 1 ≤ k) (kn : k ≤ n) :
    ∃ b, Legal n ⟨b,k⟩ ∧ bell n ⟨b,k⟩ = sound ∧
      ∀ c, Legal n ⟨c,k⟩ → bell n ⟨c,k⟩ = sound → c = b := by
  have h0 : Legal n ⟨0,k⟩ := ⟨by simp,hk,kn⟩
  have h1 : Legal n ⟨1,k⟩ := ⟨by simp,hk,kn⟩
  have opposite : bell n ⟨0,k⟩ ≠ bell n ⟨1,k⟩ := by
    intro eq
    have f := bell_law odd h0
    rw [eq, ← bell_law odd h1] at f
    simp only [repair] at f
    omega
  by_cases e : bell n ⟨0,k⟩ = sound
  · refine ⟨0,h0,e,?_⟩
    intro c hc same
    have lt : c < 2 := hc.1
    by_cases t : c = 1
    · subst c
      exact False.elim (opposite (e.trans same.symm))
    · omega
  · have f : bell n ⟨1,k⟩ = sound := by
      cases sound <;> cases h : bell n ⟨0,k⟩ <;> cases g : bell n ⟨1,k⟩ <;>
        simp_all
    refine ⟨1,h1,f,?_⟩
    intro c hc same
    have lt : c < 2 := hc.1
    by_cases t : c = 0
    · subst c
      contradiction
    · omega

theorem repaint (odd : n % 2 = 1) (hu : Legal n u) (hv : Legal n v)
    (place : u.k = v.k) (ring : bell n u = bell n v) : u = v := by
  obtain ⟨b,_,_,uniq⟩ := all_locations odd (bell n v) u.k hu.2.1 hu.2.2
  have a := uniq u.b hu ring
  have c := uniq v.b (by rw [place]; exact hv) (by rw [place])
  cases u
  cases v
  simp_all

/-- Even the value at a preselected stall stays open on *both* sounds. -/
theorem no_stall_settled (odd : n % 2 = 1) (large : 3 ≤ n) (sound : Bool)
    (i : Nat) (_hi : i < n) :
    ∃ u v, Legal n u ∧ Legal n v ∧ bell n u = sound ∧ bell n v = sound ∧
      qty u i ≠ qty v i := by
  let k := if i = 1 then 2 else 1
  have low : 1 ≤ k := by unfold k; split <;> omega
  have high : k+1 ≤ n := by unfold k; split <;> omega
  have skip : i ≠ k := by unfold k; split <;> omega
  obtain ⟨b,hb,sb,_⟩ := all_locations odd sound k low (by omega)
  obtain ⟨c,hc,sc,_⟩ := all_locations odd sound (k+1) (by omega) high
  refine ⟨⟨b,k⟩,⟨c,k+1⟩,hb,hc,sb,sc,?_⟩
  have e := bell_law odd hb
  rw [sb, ← sc, ← bell_law odd hc] at e
  simp only [repair] at e
  simp only [qty]
  split <;> split <;> omega

/-- After the first book, every other book is a threshold test on the cut. -/
private theorem search (n b q lo hi : Nat) (hn : hi ≤ n) (len : hi ≤ lo+2^q) :
    ∃ t, height t ≤ q ∧ ∀ u v, u.b = b → v.b = b →
      lo < u.k → u.k ≤ hi → lo < v.k → v.k ≤ hi →
      logAt n u t = logAt n v t → u = v := by
  induction q generalizing lo hi with
  | zero =>
    refine ⟨.leaf, Nat.le_refl _, ?_⟩
    intro u v a c h1 h2 h3 h4 _
    simp only [Nat.pow_zero] at len
    have f : u.k = v.k := by omega
    cases u
    cases v
    simp_all
  | succ q ih =>
    rw [Nat.pow_succ] at len
    let mid := lo + 2^q
    by_cases small : hi ≤ mid
    · obtain ⟨t,d,f⟩ := ih lo hi hn small
      exact ⟨t,by omega,f⟩
    have hm : mid < n := by omega
    obtain ⟨l,dl,le⟩ := ih lo mid (by omega) (by unfold mid; omega)
    obtain ⟨r,dr,re⟩ := ih mid hi hn (by unfold mid at *; omega)
    let branch := fun i j => if b % 2 = mid % 2 then Tree.ask mid i j else Tree.ask mid j i
    -- For equal parity a cut after mid yields zero, so put the high cuts on the left.
    refine ⟨branch r l, ?_, ?_⟩
    · unfold branch
      split <;> simp only [height] <;> omega
    intro u v a c h1 h2 h3 h4 eq
    by_cases p : b % 2 = mid % 2
    · simp only [branch, p, ↓reduceIte, logAt, hm, true_and] at eq
      split at eq <;> split at eq
      · apply le u v a c h1 _ h3 _ (by omega) <;> unfold qty at * <;>
          (repeat' first | split at * ) <;> omega
      · omega
      · omega
      · apply re u v a c _ h2 _ h4 (by omega) <;> unfold qty at * <;>
          (repeat' first | split at * ) <;> omega
    · simp only [branch, p, ↓reduceIte, logAt, hm, true_and] at eq
      split at eq <;> split at eq
      · apply re u v a c _ h2 _ h4 (by omega) <;> unfold qty at * <;>
          (repeat' first | split at * ) <;> omega
      · omega
      · omega
      · apply le u v a c h1 _ h3 _ (by omega) <;> unfold qty at * <;>
          (repeat' first | split at * ) <;> omega

/-- The exact worst-case budget, for every odd size including a single stall. -/
theorem adaptive_iff (odd : n % 2 = 1) (q : Nat) :
    (∃ t, height t ≤ q ∧ Knows n (record n t)) ↔ 2*n ≤ 2^q := by
  constructor
  · rintro ⟨t,d,h⟩
    exact capacity odd t q d h
  · intro cost
    cases q with
    | zero => simp only [Nat.pow_zero] at cost; omega
    | succ q =>
      rw [Nat.pow_succ] at cost
      obtain ⟨l,dl,le⟩ := search n 0 q 0 n (by omega) (by omega)
      obtain ⟨r,dr,re⟩ := search n 1 q 0 n (by omega) (by omega)
      refine ⟨.ask 0 l r, ?_, ?_⟩
      · simp only [height]; omega
      intro u v hu hv eq
      have pos : 0 < n := by omega
      simp only [record, logAt, first hu, first hv, pos, true_and] at eq
      unfold Legal at hu hv
      apply congrArg repair
      split at eq <;> split at eq
      · exact re u v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · omega
      · omega
      · exact le u v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem six_for_seventeen :
    (∃ t, height t ≤ 6 ∧ Knows 17 (record 17 t)) ∧
    ¬(∃ t, height t ≤ 5 ∧ Knows 17 (record 17 t)) := by
  rw [adaptive_iff (n:=17) (by decide), adaptive_iff (n:=17) (by decide)]
  decide

end Bell
