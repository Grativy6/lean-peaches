import PrimeShells

/- Which readings suffice to keep working? A deterministic model only.
   A receipt may be refreshed after any prefix. No ambient clock is free. -/
namespace KeepGoing
open SixBeats PrimeRhythm PrimeShells

section Arbitrary
variable {X A R Y : Type} (step : X → A → X) (read : X → R)

/-- A common receipt and a common action suffice to fix the next receipt. -/
def Stable : Prop :=
  ∀ x y, read x = read y → ∀ a, read (step x a) = read (step y a)

def SameFuture (x y : X) : Prop :=
  ∀ actions : List A, read (actions.foldl step x) = read (actions.foldl step y)

theorem stable_iff :
    Stable step read ↔ ∀ x y, read x = read y → SameFuture step read x y := by
  constructor
  · intro h x y eq actions
    induction actions generalizing x y with
    | nil => exact eq
    | cons a rest ih => exact ih _ _ (h _ _ eq a)
  · intro h x y eq a
    exact h x y eq [a]

/-- The coarsest question-specific comparison is equality on every
future list of actions. The empty continuation checks the current answer. -/
theorem future_law (x y : X) :
    SameFuture step read x y ↔
    read x = read y ∧ ∀ a, SameFuture step read (step x a) (step y a) := by
  constructor
  · intro h
    exact ⟨h [],fun a t => h (a::t)⟩
  · rintro ⟨now, later⟩ (_|⟨a,t⟩)
    · exact now
    · exact later a t

theorem any_sufficient_record (observe : X → Y) (stable : Stable step read)
    (now : ∀ x y, read x = read y → observe x = observe y)
    {x y : X} (eq : read x = read y) : SameFuture step observe x y :=
  fun actions => now _ _ ((stable_iff step read).mp stable x y eq actions)

/-- At a true flag the worker restarts using only the current receipt.
A false flag leaves the entire working state in place. -/
def resume (restore : R → X) (x : X) : List (Bool × A) → X
  | [] => x
  | (flag,a) :: todo =>
    resume restore (step (if flag then restore (read x) else x) a) todo

/-- A reader that preserves today's answer is safe to use before any step
exactly when the receipt can advance on its own. -/
theorem safe_restart_iff (restore : R → X)
    (sound : ∀ x, read (restore (read x)) = read x) :
    (∀ x schedule, read (resume step read restore x schedule) =
      read ((schedule.map Prod.snd).foldl step x)) ↔ Stable step read := by
  constructor
  · intro h x y eq a
    have u := h x [(true,a)]
    have v := h y [(true,a)]
    simp [resume, eq] at u v
    exact u.symm.trans v
  · intro h x schedule
    induction schedule generalizing x with
    | nil => rfl
    | cons choice rest ih =>
      obtain ⟨flag,a⟩ := choice
      rw [resume,ih,List.map_cons,List.foldl_cons]
      apply (stable_iff step read).mp h
      apply h
      cases flag
      · rfl
      · exact sound x

end Arbitrary

/-- Counting the required labels with no math library dependency. -/
theorem labels {n m : Nat} (f : Fin n → Fin m)
    (inj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  have unique : ((List.finRange n).map f).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j a b lt
    rw [List.getElem_map,List.getElem_map]
    intro eq
    have z := congrArg Fin.val (inj _ _ eq)
    rw [List.getElem_finRange,List.getElem_finRange] at z
    change i=j at z
    omega
  have sub : (List.finRange n).map f ⊆ List.finRange m := fun _ _ => List.mem_finRange _
  simpa using unique.length_le_of_subset sub

/-- k binary choices, only one of which will be queried. "true" means
the newly named source was already on A's side and is now shared. -/
def Ready (k m : Nat) :=
  ∃ (save : Fin (2^k) → Fin m) (answer : Fin m → Fin k → Bool),
    ∀ x i, answer (save x) i = x.val.testBit i.val

theorem any_later_question (k m : Nat) : Ready k m ↔ 2^k ≤ m := by
  constructor
  · rintro ⟨save,answer,works⟩
    apply labels save
    intro x y eq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i < k
    · have a := works x ⟨i, small⟩
      have b := works y ⟨i, small⟩
      rw [eq] at a
      exact a.symm.trans b
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt h),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt h)]
  · intro h
    exact ⟨fun x => ⟨x.val,Nat.lt_of_lt_of_le x.isLt h⟩,fun y i => y.val.testBit i.val,
      fun _ _ => rfl⟩

theorem seventeen_questions (m : Nat) : Ready 17 m ↔ 131072 ≤ m :=
  any_later_question 17 m

/-- Exactly g positions in the indicated run remain before the next change.
f is read relative to its start. No restriction after the change. -/
def Flat (f : Nat → Nat) (g : Nat) : Prop :=
  (∀ i, i < g → f i = f 0) ∧ f g ≠ f 0

/-- For a fixed horizon, count the remaining unchanged steps up to a cap. -/
def tag (g h x : Nat) := min h (g-1-x)

def Through (f : Nat → Nat) (h x y : Nat) :=
  ∀ t, t ≤ h → f (x+t) = f (y+t)

theorem horizon_equiv {f : Nat → Nat} {g h x y : Nat} (flat : Flat f g)
    (a : x < g) (b : y < g) :
    Through f h x y ↔ tag g h x = tag g h y := by
  constructor
  · intro safe
    by_cases order : x < y
    · have delay : h < g-y := by
        by_cases l : g-y ≤ h
        · have z := safe _ l
          rw [Nat.add_sub_of_le (by omega), flat.1 (x+(g-y)) (by omega)] at z
          exact False.elim (flat.2 z.symm)
        · omega
      unfold tag
      omega
    · by_cases equal : x = y
      · rw [equal]
      have delay : h < g-x := by
        by_cases l : g-x ≤ h
        · have z := safe _ l
          rw [Nat.add_sub_of_le (by omega), flat.1 (y+(g-x)) (by omega)] at z
          exact False.elim (flat.2 z)
        · omega
      unfold tag
      omega
  · intro eq t ht
    by_cases same : x=y
    · rw [same]
    unfold tag at eq
    rw [flat.1 (x+t) (by omega), flat.1 (y+t) (by omega)]

/-- One handoff, then h steps of uninterrupted work. Equal saved labels
must agree throughout the requested horizon. The decoder knows the run. -/
def Forecast (f : Nat → Nat) (g h m : Nat) :=
  ∃ save : Fin g → Fin m, ∀ i j, save i = save j → Through f h i.val j.val

theorem single_handoff {f : Nat → Nat} {g : Nat} (flat : Flat f g) (h m : Nat) :
    Forecast f g h m ↔ min g (h+1) ≤ m := by
  constructor
  · rintro ⟨save,ok⟩
    let point (i : Fin (min g (h+1))) : Fin g := ⟨g-1-i.val,by omega⟩
    apply labels (fun i => save (point i))
    intro i j eq
    have t := (horizon_equiv flat (point i).isLt (point j).isLt).mp (ok _ _ eq)
    apply Fin.ext
    dsimp [point,tag] at t
    omega
  · intro le
    refine ⟨fun i => ⟨tag g h i.val, by unfold tag; omega⟩, ?_⟩
    intro i j eq
    apply (horizon_equiv flat i.isLt j.isLt).mpr
    exact congrArg Fin.val eq

/-- A deterministic worker receives one label per block. It announces
whether this is the exit block and computes the successor label. The first
block uses the same interface. No clock, history or special startup signal. -/
def Clock (n m : Nat) :=
  ∃ (state : Nat → Fin m) (tick : Fin m → Fin m) (exit : Fin m → Bool),
    (∀ i, i+1 < n → tick (state i) = state (i+1)) ∧
    (∀ i, i < n → exit (state i) = decide (i+1=n))

theorem clock_price (n m : Nat) (p : 0 < n) : Clock n m ↔ n ≤ m := by
  constructor
  · rintro ⟨state,tick,exit,step,correct⟩
    have diff {i j : Nat} (lt : i < j) (inRun : j < n) : state i ≠ state j := by
      intro eq
      have propagate (k : Nat) (hk : j+k < n) : state (i+k) = state (j+k) := by
        induction k with
        | zero => exact eq
        | succ k ih =>
          have a := congrArg tick (ih (by omega))
          rw [step _ (by omega), step _ (by omega)] at a
          exact a
      have h := congrArg exit (propagate (n-1-j) (by omega))
      rw [correct _ (by omega), correct _ (by omega), decide_eq_false (by omega),
          decide_eq_true (by omega)] at h
      contradiction
    apply labels (fun i : Fin n => state i.val)
    intro i j eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with l | l | l
    · exact False.elim (diff l j.isLt eq)
    · exact l
    · exact False.elim (diff l i.isLt eq.symm)
  · intro le
    let put (i : Nat) : Fin m := ⟨min i (n-1), by omega⟩
    refine ⟨put, fun a => put (a.val+1), fun a => decide (a.val+1=n), ?_, ?_⟩
    · intro i h
      change put ((put i).val+1) = put (i+1)
      have t : (put i).val = i := by dsimp [put]; omega
      rw [t]
    · intro i h
      have t : (put i).val = i := by dsimp [put]; omega
      simp only [t]

/-- Starting at a known mark, change g steps later, fixed batch length c.
Only the correct first exit BLOCK is required. -/
def blocks (g c : Nat) := (g-1)/c+1

theorem cadence (g c m : Nat) (pos : 0 < g) (rate : 0 < c) :
    Clock (blocks g c) m ↔ g ≤ m*c := by
  rw [clock_price (blocks g c) m (Nat.succ_pos _)]
  unfold blocks
  exact (Nat.succ_le_iff.trans (Nat.div_lt_iff_lt_mul rate)).trans (by omega)

/-- The actual shell beginning at 17. -/
def seen17 (i : Nat) := layer 2 (17+i)

theorem gap17 : Flat seen17 14 := by
  have rows : ∀ j : Fin 14, seen17 j.val = seen17 0 := by decide +kernel
  exact ⟨fun i h => rows ⟨i,h⟩, by decide⟩

theorem price17 (b : Nat) : Forecast seen17 14 1 (2^b) ↔ 2 ≤ 2^b :=
  single_handoff gap17 1 (2^b)

theorem fourteen (b : Nat) : Clock (blocks 14 1) (2^b) ↔ 14 ≤ 2^b := by
  simpa using cadence 14 1 (2^b) (by decide) (by decide)

theorem examples17 :
    Forecast seen17 14 1 2 ∧ ¬ Forecast seen17 14 1 1 ∧
    ¬ Clock (blocks 14 1) 8 ∧ Clock (blocks 14 1) 16 ∧
    ¬ Clock (blocks 14 6) 2 ∧ Clock (blocks 14 7) 2 ∧ Clock (blocks 14 14) 1 := by
  simp only [single_handoff gap17, cadence 14 1 _ (by decide) (by decide),
             cadence 14 6 _ (by decide) (by decide),cadence 14 7 _ (by decide) (by decide),
             cadence 14 14 _ (by decide) (by decide)]
  decide

def nextChange (x : Nat) := decide (layer 2 (x+1) ≠ layer 2 x)
def summary (x : Nat) := (layer 2 x, nextChange x)

theorem next_bit_fails :
    summary 17 = summary 29 ∧ summary 18 ≠ summary 30 ∧
    layer 2 18 = layer 2 30 := by decide +kernel

theorem not_stable : ¬ Stable (fun x (_ : Unit) => x+1) summary := by
  intro h
  exact next_bit_fails.2.1 (h 17 29 next_bit_fails.1 ())

/-- Arithmetic for an unbounded obstruction using the earlier trial-division prime test. -/
def product : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*product n

theorem product_pos (n : Nat) : 0 < product n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem product_contains {n d : Nat} (p : 0 < d) (le : d ≤ n) : d ∣ product n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [product]
    by_cases eq : d = n+1
    · rw [eq]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem prime_divisor (n : Nat) (a : 2 ≤ n) : ∃ p, prime p = true ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : prime n = true
    · exact ⟨n,b,Nat.dvd_refl _⟩
    have miss : ∃ d, 2 ≤ d ∧ d < n ∧ n%d = 0 := by
      apply Classical.byContradiction
      intro no
      apply b
      simp only [prime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
      refine ⟨a,?_⟩
      intro d lt
      by_cases k : d < 2
      · exact .inl k
      · exact .inr (fun h => no ⟨d,by omega,lt,h⟩)
    obtain ⟨d,pos,lt,z⟩ := miss
    obtain ⟨p,h,v⟩ := ih d lt pos
    exact ⟨p,h,Nat.dvd_trans v (Nat.dvd_of_mod_eq_zero z)⟩

theorem later_prime (x : Nat) : ∃ p, x < p ∧ prime p = true := by
  have a := product_pos x
  obtain ⟨p,on,dvd⟩ := prime_divisor (product x + 1) (by omega)
  have ge := (mod_three p on).1
  by_cases order : x < p
  · exact ⟨p,order,on⟩
  have f := product_contains (n:=x) (d:=p) (by omega) (by omega)
  have one := Nat.dvd_one.mp ((Nat.dvd_add_right f).mp dvd)
  omega

theorem count_large (b : Nat) : ∃ n, b ≤ count n := by
  induction b with
  | zero => exact ⟨0,by decide⟩
  | succ b ih =>
    obtain ⟨j,k⟩ := ih
    obtain ⟨p,l,on⟩ := later_prime j
    have := rises l (Nat.le_refl _) on
    exact ⟨p,by omega⟩

theorem layer_mono (d : Nat) {a b : Nat} (ab : a ≤ b) : layer d a ≤ layer d b := by
  induction d with
  | zero => exact ab
  | succ d ih => exact monotone ih

theorem layer_large (d b : Nat) : ∃ n, b ≤ layer d n := by
  induction d generalizing b with
  | zero => exact ⟨b,Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨m,hm⟩ := count_large b
    obtain ⟨n,hn⟩ := ih m
    exact ⟨n,Nat.le_trans hm (monotone hn)⟩

theorem first_difference {f : Nat → Nat} {n : Nat} (h : f n ≠ f 0) :
    ∃ g, 0 < g ∧ g ≤ n ∧ Flat f g := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ t, t < n ∧ f t ≠ f 0
    · obtain ⟨t,l,u⟩ := earlier
      obtain ⟨g,p,q,r⟩ := ih t l u
      exact ⟨g,p,by omega,r⟩
    · have pos : 0 < n := by
        by_cases e : n=0
        · subst n; contradiction
        · omega
      exact ⟨n,pos,Nat.le_refl _,fun t l => Classical.byContradiction
        (fun ne => earlier ⟨t,l,ne⟩),h⟩

theorem next_boundary (d s : Nat) : ∃ g, 0 < g ∧ Flat (fun t => layer d (s+t)) g := by
  obtain ⟨n,hn⟩ := layer_large d (layer d s+1)
  have big := layer_mono d (show n ≤ s+n by omega)
  have ne : layer d (s+n) ≠ layer d (s+0) := by rw [Nat.add_zero]; omega
  obtain ⟨g,p,_,f⟩ := first_difference (f:=fun i => layer d (s+i)) ne
  exact ⟨g,p,f⟩

theorem split_later (d : Nat) {x y : Nat} (lt : x < y) :
    ∃ k, layer d (x+k) ≠ layer d (y+k) := by
  obtain ⟨g,gpos,flat⟩ := next_boundary d x
  refine ⟨g-1, ?_⟩
  · have here := flat.1 (g-1) (by omega)
    have change := flat.2
    have a := layer_mono d (show x+0 ≤ x+g by omega)
    have b := layer_mono d (show x+g ≤ y+(g-1) by omega)
    dsimp only at here change
    omega

/-- Predicting every future exact count for a unit-step walk identifies
the entire starting integer, even if only the displayed counts matter. -/
theorem exact_position {R : Type} (d : Nat) (record : Nat → R)
    (safe : ∀ x y, record x = record y → ∀ t, layer d (x+t) = layer d (y+t))
    (x y : Nat) (e : record x = record y) : x = y := by
  rcases Nat.lt_trichotomy x y with l | l | l
  · obtain ⟨k,h⟩ := split_later d l
    exact False.elim (h (safe _ _ e k))
  · exact l
  · obtain ⟨k,h⟩ := split_later d l
    exact False.elim (h (safe _ _ e.symm k))

theorem product_gap (n i : Nat) (l : 2 ≤ i) (u : i ≤ n) : prime (product n+i) = false := by
  have dvd := product_contains (d:=i) (n:=n) (by omega) u
  have step := Nat.mod_eq_zero_of_dvd (Nat.dvd_add dvd (Nat.dvd_refl _))
  have pos := product_pos n
  cases h : prime (product n+i)
  · rfl
  · simp only [prime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
    have := h.2 i (by omega)
    omega

theorem constant_count (n t : Nat) (h : t+1 ≤ n) :
    count (product n+1+t) = count (product n+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, advance, ih (by omega)]
    have no : prime (product n+1+t+1) = false := by
      rw [show product n+1+t+1 = product n+(t+2) by omega]
      exact product_gap _ _ (by omega) (by omega)
    simp [no]

theorem anchor_below (d n : Nat) : anchor d n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [anchor]; split <;> omega

/-- Genuine shell starts can have arbitrarily long flat stretches at
every positive counting depth. The next change still exists. -/
theorem wide_gap (d limit : Nat) :
    ∃ s g, anchor (d+1) s = s ∧ limit < g ∧ Flat (fun t => layer (d+1) (s+t)) g := by
  let n := limit+2
  let u := product n + 1
  let s := anchor (d+1) u
  have lo : s ≤ u := anchor_below _ _
  have equal : layer (d+1) s = layer (d+1) u := same_reading _ _
  have flat_end : layer (d+1) (u+limit) = layer (d+1) u := by
    rw [layer,layer,← count_commutes,← count_commutes]
    exact congrArg (layer d) (constant_count n limit (by unfold n; omega))
  obtain ⟨g,_,gap⟩ := next_boundary (d+1) s
  refine ⟨s,g,anchor_twice _ _,?_,gap⟩
  by_cases tooSoon : g ≤ limit
  · have a := layer_mono (d+1) (show s ≤ s+g by omega)
    have b := layer_mono (d+1) (show s+g ≤ u+limit by omega)
    rw [flat_end, ← equal] at b
    have eq : layer (d+1) (s+g) = layer (d+1) s := Nat.le_antisymm b a
    exact False.elim (gap.2 eq)
  · omega

theorem no_fixed_clock (d c m : Nat) (p : 0 < c) :
    ∃ s g, anchor (d+1) s = s ∧ Flat (fun t => layer (d+1) (s+t)) g ∧
      ¬ Clock (blocks g c) m := by
  obtain ⟨s,g,h,b,f⟩ := wide_gap d (m*c)
  exact ⟨s,g,h,f,fun clock => (Nat.not_le_of_gt b) ((cadence g c m (by omega) p).mp clock)⟩

/-- With only m labels, a deterministic signal must fire within the first
m blocks if it ever fires. An extra externally visible clock changes the model. -/
theorem no_late_signal {m : Nat} (state : Nat → Fin m) (tick : Fin m → Fin m)
    (signal : Fin m → Bool) (step : ∀ i, tick (state i) = state (i+1))
    (quiet : ∀ i, i < m → signal (state i) = false) :
    ∀ i, signal (state i) = false := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases h : signal (state i)
    · rfl
    have clock : Clock (i+1) m := by
      refine ⟨state,tick,signal,fun j _ => step j,?_⟩
      intro j l
      by_cases eq : j=i
      · subst j; simp [h]
      · have := ih j (by omega)
        rw [this,decide_eq_false (by omega)]
    have bound := (clock_price (i+1) m (Nat.succ_pos _)).mp clock
    have q := quiet i (by omega)
    exact Bool.noConfusion (q.symm.trans h)

/-- Restoring at a non-hit within a flat run returns to its beginning. -/
theorem reset_in_gap {d s g : Nat} (fixed : anchor d s = s)
    (gap : Flat (fun t => layer d (s+t)) g) {k : Nat} (lt : k < g) :
    anchor d (s+k) = s := by
  induction k with
  | zero => exact fixed
  | succ k ih =>
    have eq : layer d (s+k+1) = layer d (s+k) := (gap.1 (k+1) lt).trans (gap.1 k (by omega)).symm
    have off : chord d (s+k+1) = false := by
      rw [← chord_tally d (s+k+1),tick,chord_tally] at eq
      cases p : chord d (s+k+1)
      · rfl
      · simp [p] at eq
    rw [← Nat.add_assoc,anchor,off]
    exact ih (by omega)

def segments (restore : Nat → Nat) (s : Nat) (parts : List Nat) :=
  parts.foldl (fun x k => restore (x+k)) s

theorem passive (s : Nat) (parts : List Nat) : segments id s parts = s+parts.sum := by
  induction parts generalizing s with
  | nil => rfl
  | cons k rest ih =>
    change segments id (s+k) rest = _
    rw [ih,List.sum_cons, Nat.add_assoc]

theorem stranded {d s g : Nat} (fixed : anchor d s = s)
    (gap : Flat (fun t => layer d (s+t)) g) (parts : List Nat)
    (often : ∀ k ∈ parts, k < g) : segments (anchor d) s parts = s := by
  induction parts with
  | nil => rfl
  | cons k rest ih =>
    change segments (anchor d) (anchor d (s+k)) rest = _
    rw [reset_in_gap fixed gap (often k (by simp))]
    exact ih (fun x hx => often x (List.mem_cons_of_mem _ hx))

theorem split_seven :
    segments (anchor 2) 17 [14] = 31 ∧
    segments (anchor 2) 17 [7,7] = 17 ∧
    segments id 17 [7,7] = 31 := by decide +kernel

/-- Exact restoration can be expressed as an anchor plus its missing offset. -/
theorem offset (d x : Nat) : anchor d x + (x - anchor d x) = x :=
  Nat.add_sub_of_le (anchor_below d x)

end KeepGoing

#print axioms KeepGoing.safe_restart_iff
#print axioms KeepGoing.any_later_question
#print axioms KeepGoing.single_handoff
#print axioms KeepGoing.clock_price
#print axioms KeepGoing.cadence
#print axioms KeepGoing.examples17
#print axioms KeepGoing.exact_position
#print axioms KeepGoing.no_fixed_clock
#print axioms KeepGoing.no_late_signal
#print axioms KeepGoing.stranded
#print axioms KeepGoing.split_seven
