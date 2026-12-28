import Std

/-!
# The open draw · When the selection rule matters
Christopher D. Pang with Hearthline

Names are stable. A vote cannot be forged under another person's name.
A public procedure permits a family of role assignments, one per possible
draw and possible allocation of faults. The actual assignment can be secret.
A chosen reliable person votes the common truth. A chosen unrestricted
person can answer arbitrarily or refuse. All outsiders must be blank.

t is the total allowance of missing reliable answers, including delays
and covers. Missing unrestricted votes can always be explained as refusals.
The officer sees the public votes under their names. Which blanks are
outsiders, late votes, covers, or refusals remains private.
-/

namespace OpenDraw

inductive Role where
  | reliable
  | free
  | out
  deriving DecidableEq, Repr

open Role

abbrev Plan (ι : Type) := ι → Role
abbrev Record (ι : Type) := ι → Option Bool
abbrev Family (ι : Type) := Plan ι → Prop
variable {ι : Type}

/-- A list of length at most t can cover the entire indicated set.
    Repetitions never help. This also works for an infinite pool of names. -/
def AtMost (t : Nat) (P : ι → Prop) : Prop :=
  ∃ xs : List ι, xs.length ≤ t ∧ ∀ i, P i → i ∈ xs

theorem shrink {t : Nat} {A B : ι → Prop} (h : AtMost t A)
    (sub : ∀ i, B i → A i) : AtMost t B := by
  obtain ⟨xs, cap, cover⟩ := h
  exact ⟨xs, cap, fun i hi => cover i (sub i hi)⟩

/-- A total absence allowance is equivalent to splitting those absences
    into a delay list and a cover list with separate limits. -/
theorem split_allowance (s m : Nat) (P : ι → Prop) :
    AtMost (s+m) P ↔ ∃ ds cs : List ι, ds.length ≤ s ∧ cs.length ≤ m ∧
      ∀ i, P i → i ∈ ds ∨ i ∈ cs := by
  constructor
  · rintro ⟨xs, cap, cover⟩
    refine ⟨xs.take s, xs.drop s, by simp; omega, by simp; omega, ?_⟩
    intro i hi
    rw [← List.mem_append, List.take_append_drop]
    exact cover i hi
  · rintro ⟨ds, cs, d, c, cover⟩
    exact ⟨ds ++ cs, by rw [List.length_append]; omega,
      fun i hi => List.mem_append.mpr (cover i hi)⟩

def Admits (p : Plan ι) (t : Nat) (b : Bool) (v : Record ι) : Prop :=
  (∀ i, p i = out → v i = none) ∧
  (∀ i, p i = reliable → v i = none ∨ v i = some b) ∧
  AtMost t (fun i => p i = reliable ∧ v i = none)

/-- In the opposite explanation q, a visible reliable answer from p
    could only be imitated under a name that q leaves unrestricted. -/
def CanHide (p q : Plan ι) (t : Nat) : Prop :=
  AtMost t (fun i => p i = reliable ∧ q i ≠ free)

theorem necessary {p q : Plan ι} {t : Nat} {b : Bool} {v : Record ι}
    (hp : Admits p t b v) (hq : Admits q t (!b) v) : CanHide p q t := by
  apply shrink hp.2.2
  rintro i ⟨hr, nf⟩
  refine ⟨hr, ?_⟩
  rcases hp.2.1 i hr with h | h
  · exact h
  cases e : q i with
  | out => exact hq.1 i e
  | free => exact (nf e).elim
  | reliable =>
    rcases hq.2.1 i e with r | r
    · exact r
    · cases b <;> simp_all

/-- Everyone who can be imitated speaks. All other names are silent. -/
def joint (p q : Plan ι) (i : ι) : Option Bool :=
  if p i = reliable ∧ q i = free then some true
  else if q i = reliable ∧ p i = free then some false
  else none

theorem joint_left (p q : Plan ι) (t : Nat) (h : CanHide p q t) :
    Admits p t true (joint p q) := by
  refine ⟨fun i hi => by simp [joint, hi], ?_, ?_⟩
  · intro i hi
    cases e : q i <;> simp [joint, hi, e]
  · apply shrink h
    rintro i ⟨r, e⟩
    exact ⟨r, fun f => by simp [joint, r, f] at e⟩

theorem joint_right (p q : Plan ι) (t : Nat) (h : CanHide q p t) :
    Admits q t false (joint p q) := by
  refine ⟨fun i hi => by simp [joint, hi], ?_, ?_⟩
  · intro i hi
    cases e : p i <;> simp [joint, hi, e]
  · apply shrink h
    rintro i ⟨r, e⟩
    exact ⟨r, fun f => by simp [joint, r, f] at e⟩

theorem pair_iff (p q : Plan ι) (t : Nat) :
    (∃ v, Admits p t true v ∧ Admits q t false v) ↔ CanHide p q t ∧ CanHide q p t := by
  constructor
  · rintro ⟨v, hp, hq⟩
    exact ⟨necessary hp hq, necessary hq hp⟩
  · rintro ⟨l, r⟩
    exact ⟨joint p q, joint_left p q t l, joint_right p q t r⟩

def Correct (allowed : Family ι) (t : Nat) (rule : Record ι → Bool) : Prop :=
  ∀ p, allowed p → ∀ b v, Admits p t b v → rule v = b

def Solvable (allowed : Family ι) (t : Nat) := ∃ f, Correct allowed t f

/-- Compare every pair of plans compatible with the public evidence.
    Include a plan paired with itself. This is an information criterion.
    The existence proof needs no enumeration of an arbitrary family. -/
theorem selection_iff (allowed : Family ι) (t : Nat) :
    Solvable allowed t ↔ ∀ p, allowed p → ∀ q, allowed q →
      ¬ (CanHide p q t ∧ CanHide q p t) := by
  classical
  constructor
  · rintro ⟨f, ok⟩ p hp q hq both
    obtain ⟨v, hy, hn⟩ := (pair_iff ..).mpr both
    exact Bool.noConfusion ((ok p hp true v hy).symm.trans (ok q hq false v hn))
  · intro disjoint
    refine ⟨fun v => decide (∃ p, allowed p ∧ Admits p t true v), ?_⟩
    intro q hq b v hv
    cases b with
    | true => exact decide_eq_true ⟨q, hq, hv⟩
    | false =>
      apply decide_eq_false
      rintro ⟨p, hp, hy⟩
      exact disjoint p hp q hq ((pair_iff ..).mp ⟨v, hy, hv⟩)

theorem public_evidence_helps {allowed narrowed : Family ι} {t : Nat}
    (sol : Solvable allowed t) (subset : ∀ p, narrowed p → allowed p) :
    Solvable narrowed t := by
  obtain ⟨f, ok⟩ := sol
  exact ⟨f, fun p h => ok p (subset p h)⟩

/-! ## A rotating council

Place N names, numbered from zero, on a circle. Draw a hidden start.
The first k names clockwise may act arbitrarily. The next t+1 are
reliable. All others are out. Allow t reliable answers to disappear.
This model places the fault risk in specific roles. A public order
without that constraint would not imply any such reliability.
-/

def dist (N i x : Nat) := if i ≤ x then x-i else N+x-i
def step (N i d : Nat) := if i+d < N then i+d else i+d-N

def wheel (N k t i : Nat) : Plan Nat := fun x =>
  if x < N then
    if dist N i x < k then free
    else if dist N i x ≤ k+t then reliable
    else out
  else out

def draws (N k t : Nat) : Family Nat :=
  fun p => ∃ i, i < N ∧ p = wheel N k t i

def followers (N k t i : Nat) : List Nat :=
  (List.range (t+1)).map fun a => step N i (k+a)

theorem free_iff (N k t i x : Nat) :
    wheel N k t i x = free ↔ x < N ∧ dist N i x < k := by
  unfold wheel
  grind

theorem reliable_iff (N k t i x : Nat) :
    wheel N k t i x = reliable ↔ x < N ∧ k ≤ dist N i x ∧ dist N i x ≤ k+t := by
  unfold wheel
  grind

theorem length_followers (N k t i : Nat) : (followers N k t i).length = t+1 := by
  simp [followers]

theorem step_position {N i d : Nat} (hi : i < N) (hd : d < N) :
    step N i d < N ∧ dist N i (step N i d) = d := by
  unfold dist step
  grind

theorem distinct_followers {N k t i : Nat} (room : k+t < N) (hi : i < N) :
    (followers N k t i).Nodup := by
  unfold followers List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro a b ha hb ne eq
  rw [List.mem_range] at ha hb
  have da := (step_position (d := k+a) hi (by omega)).2
  have db := (step_position (d := k+b) hi (by omega)).2
  rw [eq] at da
  omega

theorem follower_iff {N k t i : Nat} (room : k+t < N) (hi : i < N) (x : Nat) :
    x ∈ followers N k t i ↔ wheel N k t i x = reliable := by
  rw [followers, List.mem_map, reliable_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    have pos := step_position (d := k+a) hi (by omega)
    omega
  · rintro ⟨hx, lo, up⟩
    refine ⟨dist N i x - k, List.mem_range.mpr (by omega), ?_⟩
    unfold dist at *
    unfold step
    grind

/-- All t+1 reliable names can be accounted for in the opposite world
    exactly when at least one can be imitated by an unrestricted voter. -/
theorem wheel_hide_iff {N k t i : Nat} (room : k+t < N) (hi : i < N) (q : Plan Nat) :
    CanHide (wheel N k t i) q t ↔ ∃ x, wheel N k t i x = reliable ∧ q x = free := by
  constructor
  · rintro ⟨xs, cap, incl⟩
    apply Classical.byContradiction
    intro h
    have sub : followers N k t i ⊆ xs := by
      intro x hx
      have r := (follower_iff room hi x).mp hx
      exact incl x ⟨r, fun f => h ⟨x, r, f⟩⟩
    have bound := (distinct_followers room hi).length_le_of_subset sub
    rw [length_followers] at bound
    omega
  · rintro ⟨x, hx, qx⟩
    have mem := (follower_iff room hi x).mpr hx
    refine ⟨(followers N k t i).erase x, ?_, ?_⟩
    · rw [List.length_erase_of_mem mem, length_followers]
      omega
    · rintro a ⟨ha, na⟩
      have ne : a ≠ x := fun e => na (e.symm ▸ qx)
      exact (List.mem_erase_of_ne ne).mpr ((follower_iff room hi a).mpr ha)


/-- The next start falls inside the first arc, strictly after its start.
    If it falls among the first k names, the first reliable name is shared.
    Otherwise the next start itself is shared. -/
theorem hides_clockwise {N k t i j : Nat} (room : k+t < N) (hk : 0 < k)
    (hi : i < N) (hj : j < N) :
    CanHide (wheel N k t i) (wheel N k t j) t ↔
      0 < dist N i j ∧ dist N i j ≤ k+t := by
  rw [wheel_hide_iff room hi]
  constructor
  · rintro ⟨x, h, g⟩
    rw [reliable_iff] at h
    rw [free_iff] at g
    unfold dist at *
    grind
  · rintro ⟨lo, up⟩
    by_cases small : dist N i j < k
    · have pos := step_position (d := k) hi (by omega)
      refine ⟨step N i k, (reliable_iff ..).mpr (by omega), ?_⟩
      rw [free_iff]
      unfold dist at *
      grind
    · exact ⟨j, (reliable_iff ..).mpr (by omega),
        (free_iff ..).mpr ⟨hj, by simpa [dist] using hk⟩⟩

/-- Exact size of the public pool for this rotating procedure.
    r = k + t + 1 seats are actually selected. N ≥ 2r−1 is sharp. -/
theorem circle_iff (N k t : Nat) (room : k+t < N) (hk : 0 < k) :
    Solvable (draws N k t) t ↔ 2*(k+t) < N := by
  rw [selection_iff]
  constructor
  · intro ok
    have h := ok _ ⟨0, by omega, rfl⟩ _ ⟨k+t, room, rfl⟩
    rw [hides_clockwise room hk (by omega) room,
        hides_clockwise room hk room (by omega)] at h
    unfold dist at h
    grind
  · rintro gap p ⟨i, hi, rfl⟩ q ⟨j, hj, rfl⟩
    rw [hides_clockwise room hk hi hj, hides_clockwise room hk hj hi]
    unfold dist
    grind

theorem five_names_iff (N : Nat) (room : 3 ≤ N) :
    Solvable (draws N 1 1) 1 ↔ 5 ≤ N := by
  rw [circle_iff N 1 1 (by omega) (by decide)]
  omega

/-- No individual in the pool is permanently assigned a reliable role. -/
theorem anyone_can_lead {N k t : Nat} (hk : 0 < k) {x : Nat} (hx : x < N) :
    ∃ p, draws N k t p ∧ p x = free :=
  ⟨wheel N k t x, ⟨x, hx, rfl⟩, (free_iff ..).mpr ⟨hx, by simpa [dist] using hk⟩⟩

/-- Publishing the actual start separates even the short circles. -/
theorem start_revealed {N k t i : Nat} (room : k+t < N) (hk : 0 < k)
    (hi : i < N) : Solvable (fun p => p = wheel N k t i) t := by
  rw [selection_iff]
  rintro _ rfl _ rfl
  rw [hides_clockwise room hk hi hi]
  simp [dist]

/-! ## The silent fifth name

A votes no. C votes yes. Every other name is silent.
In the four-name pool both ABC and CDA fit. In the five-name pool
the opposite explanation loses its last seat to E.
-/

def opposite (x : Nat) : Option Bool :=
  if x = 0 then some false else if x = 2 then some true else none

theorem abc (N : Nat) (room : 3 ≤ N) : Admits (wheel N 1 1 0) 1 true opposite := by
  refine ⟨?_, ?_, [1], by decide, ?_⟩
  · intro i h
    unfold wheel dist at h
    unfold opposite
    grind
  · intro i h
    rw [reliable_iff] at h
    simp [dist] at h
    unfold opposite
    grind
  · rintro i ⟨hr, hv⟩
    rw [reliable_iff] at hr
    simp [dist] at hr
    unfold opposite at hv
    simp only [List.mem_singleton]
    grind

theorem cda : Admits (wheel 4 1 1 2) 1 false opposite := by
  refine ⟨?_, ?_, [3], by decide, ?_⟩
  · intro i h
    unfold wheel dist at h
    unfold opposite
    grind
  · intro i h
    rw [reliable_iff] at h
    unfold dist at h
    unfold opposite
    grind
  · rintro i ⟨hr, hv⟩
    rw [reliable_iff] at hr
    unfold dist at hr
    unfold opposite at hv
    simp only [List.mem_singleton]
    grind

theorem silent_fifth_name :
    (∃ p, draws 4 1 1 p ∧ Admits p 1 false opposite) ∧
    (∃ p, draws 4 1 1 p ∧ Admits p 1 true opposite) ∧
    (∃ p, draws 5 1 1 p ∧ Admits p 1 true opposite) ∧
    ¬ (∃ p, draws 5 1 1 p ∧ Admits p 1 false opposite) := by
  refine ⟨⟨_, ⟨2, by decide, rfl⟩, cda⟩, ⟨_, ⟨0, by decide, rfl⟩, abc 4 (by decide)⟩,
    ⟨_, ⟨0, by decide, rfl⟩, abc 5 (by decide)⟩, ?_⟩
  obtain ⟨f, ok⟩ := (five_names_iff 5 (by decide)).mpr (by decide)
  rintro ⟨p, hp, hb⟩
  have hy := ok _ ⟨0, by decide, rfl⟩ true opposite (abc 5 (by decide))
  exact Bool.noConfusion (hy.symm.trans (ok p hp false opposite hb))


/-! ## An executable public rule

Find a visible name that every speaker can reach by going clockwise
at most k+t steps. Neither the start nor the hidden votes are inputs.
-/

def endTest (N radius : Nat) (v : Record Nat) (x : Nat) : Bool :=
  (v x).isSome && (List.range N).all fun y =>
    (v y).isNone || decide (dist N y x ≤ radius)

def choose (N radius : Nat) (v : Record Nat) : Option Nat :=
  (List.range N).find? (endTest N radius v)

theorem end_test_iff (N radius : Nat) (v : Record Nat) (x : Nat) :
    endTest N radius v x = true ↔ v x ≠ none ∧
      ∀ y, y < N → v y ≠ none → dist N y x ≤ radius := by
  simp [endTest, List.all_eq_true, List.mem_range, Option.isSome_iff_ne_none]
  grind

theorem one_visible {N k t i : Nat} {b : Bool} {v : Record Nat}
    (room : k+t < N) (hi : i < N) (ok : Admits (wheel N k t i) t b v) :
    ∃ x, wheel N k t i x = reliable ∧ v x ≠ none := by
  apply Classical.byContradiction
  intro h
  obtain ⟨xs, cap, covers⟩ := ok.2.2
  have sub : followers N k t i ⊆ xs := by
    intro x hx
    have r := (follower_iff room hi x).mp hx
    exact covers x ⟨r, Classical.byContradiction (fun nh => h ⟨x, r, nh⟩)⟩
  have len := (distinct_followers room hi).length_le_of_subset sub
  rw [length_followers] at len
  omega

theorem in_arc {N k t i x : Nat} {b : Bool} {v : Record Nat}
    (ok : Admits (wheel N k t i) t b v) (says : v x ≠ none) :
    x < N ∧ dist N i x ≤ k+t := by
  have h : wheel N k t i x ≠ out := fun e => says (ok.1 x e)
  unfold wheel at h
  grind

theorem has_end {N k t i : Nat} {b : Bool} {v : Record Nat}
    (room : k+t < N) (hi : i < N) (ok : Admits (wheel N k t i) t b v) :
    ∃ x, x < N ∧ endTest N (k+t) v x = true := by
  let speakers := (List.range N).filter fun x => (v x).isSome
  let offsets := speakers.map (dist N i)
  have speaks (x : Nat) : x ∈ speakers ↔ x < N ∧ v x ≠ none := by
    simp [speakers, Option.isSome_iff_ne_none]
  obtain ⟨a, ra, va⟩ := one_visible room hi ok
  have a_in := (speaks a).mpr ⟨((reliable_iff ..).mp ra).1, va⟩
  cases em : offsets.max? with
  | none =>
    have impossible : dist N i a ∈ offsets := List.mem_map.mpr ⟨a, a_in, rfl⟩
    rw [List.max?_eq_none_iff.mp em] at impossible
    simp at impossible
  | some d =>
    obtain ⟨member, bound⟩ := List.max?_eq_some_iff.mp em
    obtain ⟨x, sx, ex⟩ := List.mem_map.mp member
    obtain ⟨hx, vx⟩ := (speaks x).mp sx
    refine ⟨x, hx, (end_test_iff ..).mpr ⟨vx, ?_⟩⟩
    intro y hy vy
    have ly := bound (dist N i y) (List.mem_map.mpr ⟨y, (speaks y).mpr ⟨hy, vy⟩, rfl⟩)
    have upper := (in_arc ok vx).2
    unfold dist at ex ly upper ⊢
    grind

theorem end_reliable {N k t i x : Nat} {b : Bool} {v : Record Nat}
    (wide : 2*(k+t) < N) (hi : i < N) (ok : Admits (wheel N k t i) t b v)
    (test : endTest N (k+t) v x = true) :
    wheel N k t i x = reliable ∧ v x = some b := by
  obtain ⟨vx, last⟩ := (end_test_iff ..).mp test
  obtain ⟨hx, upper⟩ := in_arc ok vx
  obtain ⟨y, ry, vy⟩ := one_visible (by omega) hi ok
  obtain ⟨hy, low, top⟩ := (reliable_iff ..).mp ry
  have close := last y hy vy
  have r : wheel N k t i x = reliable := by
    rw [reliable_iff]
    unfold dist at low top upper close ⊢
    grind
  exact ⟨r, (ok.2.1 x r).resolve_left vx⟩

/-- Stronger than deciding the truth. One public name is certified
    reliable in every permitted explanation of the observed record. -/
theorem choose_reliable {N k t : Nat} (wide : 2*(k+t) < N)
    (p : Plan Nat) (hp : draws N k t p) (b : Bool) (v : Record Nat)
    (ok : Admits p t b v) :
    ∃ x, choose N (k+t) v = some x ∧ p x = reliable ∧ v x = some b := by
  obtain ⟨i, hi, rfl⟩ := hp
  unfold choose
  cases e : (List.range N).find? (endTest N (k+t) v) with
  | none =>
    obtain ⟨x, hx, endx⟩ := has_end (by omega) hi ok
    exact (List.find?_eq_none.mp e x (List.mem_range.mpr hx) endx).elim
  | some x => exact ⟨x, rfl, end_reliable wide hi ok (List.find?_some e)⟩

def readCircle (N radius : Nat) (v : Record Nat) : Bool :=
  ((choose N radius v).bind v).getD false

theorem read_circle_iff (N k t : Nat) (room : k+t < N) (hk : 0 < k) :
    Correct (draws N k t) t (readCircle N (k+t)) ↔ 2*(k+t) < N := by
  refine ⟨fun h => (circle_iff N k t room hk).mp ⟨_, h⟩, ?_⟩
  intro gap p hp b v ok
  obtain ⟨x, e, _, ans⟩ := choose_reliable gap p hp b v ok
  simp [readCircle, e, ans]

#guard choose 5 2 opposite == some 2
#guard readCircle 5 2 opposite

end OpenDraw
