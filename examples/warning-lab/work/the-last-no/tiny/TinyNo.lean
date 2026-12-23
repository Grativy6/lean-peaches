import Std

/-!
# A Lot of Future on a Tiny No
Christopher D. Pang with Hearthline · Lean PEACHES

A model of three questions. Which readings are still possible? Which
distinctions are visible at a declared level of description? Which named
record may be admitted by a fixed verifier? The last question is separate
from how far an admitted observation can change the choice of a reply.

This is a model of a listener, with an explicit decision rule. No weights
of a deployed model are estimated. The formal results are local to this file.
-/

namespace TinyNo

namespace Evidence

variable {H Q : Type}

def Live (v : H → Prop) := ∃ h, v h

def After (v cut : H → Prop) (h : H) := v h ∧ ¬ cut h

def Visible (v : H → Prop) (view : H → Q) (q : Q) :=
  ∃ h, v h ∧ view h = q

def Lost (v cut : H → Prop) (view : H → Q) (q : Q) :=
  Visible v view q ∧ ¬ Visible (After v cut) view q

def Within (v small large : H → Prop) :=
  ∀ h, v h → small h → large h

def Class (view : H → Q) (q : Q) (h : H) := view h = q

/-- A distinction disappears exactly when the cut takes every live
    representative of it, and there was at least one to begin with. -/
theorem last_support (v cut : H → Prop) (view : H → Q) (q : Q) :
    Lost v cut view q ↔ Visible v view q ∧ Within v (Class view q) cut := by
  constructor
  · rintro ⟨old,gone⟩
    exact ⟨old, fun h hv eq => Classical.byContradiction fun no =>
      gone ⟨h,⟨hv,no⟩,eq⟩⟩
  · rintro ⟨old,all⟩
    refine ⟨old,?_⟩
    rintro ⟨h,⟨hv,no⟩,eq⟩
    exact no (all h hv eq)

/-- Precisely one pre-existing abstract possibility is lost when we
    remove its last representative. A duplicate makes the same edit silent. -/
theorem single_iff {v : H → Prop} {x : H} (hx : v x) (view : H → Q) :
    Lost v (fun h => h = x) view (view x) ↔
      ∀ h, v h → view h = view x → h = x := by
  rw [last_support]
  exact ⟨fun h => h.2, fun h => ⟨⟨x,hx,rfl⟩,h⟩⟩

/-- For a given abstract value that can be removed while leaving another,
    the smallest cut by inclusion is exactly its live class. -/
theorem smallest_for_value {v : H → Prop} {view : H → Q} {q : Q}
    (old : Visible v view q) (other : ∃ h, v h ∧ view h ≠ q) :
    Live (After v (Class view q)) ∧ Lost v (Class view q) view q ∧
    ∀ cut, Lost v cut view q → Within v (Class view q) cut := by
  exact ⟨other, (last_support _ _ _ _).mpr ⟨old,fun _ _ h => h⟩,
    fun _ loss => ((last_support _ _ _ _).mp loss).2⟩

/-- Keep at least one live reading and lose a previously possible value. -/
def Meaningful (v cut : H → Prop) (view : H → Q) :=
  Live (After v cut) ∧ ∃ q, Lost v cut view q

def Minimal (v cut : H → Prop) (view : H → Q) :=
  Meaningful v cut view ∧
  ∀ sub, Meaningful v sub view → Within v sub cut → Within v cut sub

/-- These are the only minimal cuts. No predetermined target is required.
    Compare actual exclusions only on the prior live set. -/
theorem minimal_iff (v cut : H → Prop) (view : H → Q) :
    Minimal v cut view ↔ Live (After v cut) ∧
      ∃ q, Visible v view q ∧ ∀ h, v h → (cut h ↔ view h = q) := by
  constructor
  · rintro ⟨⟨live,q,lost⟩,least⟩
    obtain ⟨old,inc⟩ := (last_support _ _ _ _).mp lost
    obtain ⟨a,ha,no⟩ := live
    have other : ∃ h, v h ∧ view h ≠ q := ⟨a,ha,fun e => no (inc a ha e)⟩
    have one := smallest_for_value old other
    have inv := least _ ⟨one.1,q,one.2.1⟩ inc
    exact ⟨⟨a,ha,no⟩,q,old,fun h hv => ⟨inv h hv,inc h hv⟩⟩
  · rintro ⟨live,q,old,eq⟩
    refine ⟨⟨live,q,(last_support _ _ _ _).mpr ⟨old,fun h hv => (eq h hv).mpr⟩⟩,?_⟩
    rintro sub ⟨_,p,lost⟩ inc
    obtain ⟨⟨a,ha,e⟩,all⟩ := (last_support _ _ _ _).mp lost
    have pe : p = q := e.symm.trans ((eq a ha).mp (inc a ha (all a ha e)))
    exact fun h hv hc => all h hv (((eq h hv).mp hc).trans pe.symm)

/-- Can the cut itself be represented using only the abstract record? -/
theorem factors_iff (v cut : H → Prop) (view : H → Q) :
    (∃ reject : Q → Prop, ∀ h, v h → (cut h ↔ reject (view h))) ↔
    ∀ h k, v h → v k → view h = view k → (cut h ↔ cut k) := by
  constructor
  · rintro ⟨reject,e⟩ h k hh hk eq
    rw [e h hh,e k hk,eq]
  · intro same
    refine ⟨fun q => ∃ a, v a ∧ view a = q ∧ cut a, ?_⟩
    intro h hh
    exact ⟨fun c => ⟨h,hh,rfl,c⟩,fun ⟨a,ha,e,c⟩ => (same a h ha hh e).mp c⟩

end Evidence

namespace Admission

inductive Verdict where
  | accept | reject | unresolved
  deriving DecidableEq

/-! A small instance of all-or-open admission for a fixed list of checks.
    Scope, evidence and any other required fields belong in the named record R.
    The caller supplies the applicable verifier. -/
variable {R D : Type}

inductive Result (R D : Type) where
  | admitted (record : R)
  | pending (record : R) (remaining : List D)

def residual (check : R → D → Verdict) (duties : List D) (r : R) : List D :=
  duties.filter (fun d => decide (check r d ≠ .accept))

def review (check : R → D → Verdict) (duties : List D) (r : R) : Result R D :=
  match residual check duties r with
  | [] => .admitted r
  | d :: ds => .pending r (d :: ds)

variable (check : R → D → Verdict) (duties : List D) (r : R)

theorem retained_iff (d : D) :
    d ∈ residual check duties r ↔ d ∈ duties ∧ check r d ≠ .accept := by
  simp [residual]

theorem admitted_iff :
    review check duties r = .admitted r ↔ ∀ d ∈ duties, check r d = .accept := by
  have nil : residual check duties r = [] ↔ ∀ d ∈ duties, check r d = .accept := by
    simp [residual,List.filter_eq_nil_iff]
  rw [← nil]
  unfold review
  cases residual check duties r <;> simp

theorem open_iff :
    review check duties r = .pending r (residual check duties r) ↔
      ∃ d ∈ duties, check r d ≠ .accept := by
  have h : residual check duties r ≠ [] ↔ ∃ d ∈ duties, check r d ≠ .accept := by
    simp [residual,List.filter_eq_nil_iff]
  rw [← h]
  unfold review
  cases residual check duties r <;> simp

/-- A no to the rejected interpretation does not by itself certify a remedy. -/
theorem remedy_iff {H : Type} (v cut remedy : H → Prop) (live : Evidence.Live (Evidence.After v cut)) :
    (∀ h, Evidence.After v cut h → remedy h) ↔
    Evidence.Live (Evidence.After v cut) ∧ Evidence.Within v (fun h => ¬ remedy h) cut := by
  constructor
  · exact fun yes => ⟨live, fun h hv no => Classical.byContradiction fun keep =>
      no (yes h ⟨hv,keep⟩)⟩
  · exact fun e h ha => Classical.byContradiction fun no => ha.2 (e.2 h ha.1 no)

end Admission
end TinyNo

namespace TinyNo

namespace Choice

/-!
Integer votes are an illustrative listener with fixed feasible options.
There is no assumption here that an AI literally uses these votes.
A has a votes, B has b votes, and the single update removes x and y.
-/

theorem strict_flip {a b x y : Nat} (ha : x ≤ a) (hb : y ≤ b) :
    (b < a ∧ a - x < b - y) ↔ (b < a ∧ a + y < b + x) := by omega

theorem tie_to_a {a b x y : Nat} (ha : x ≤ a) (hb : y ≤ b) :
    (b ≤ a ∧ a - x < b - y) ↔ (b ≤ a ∧ a + y < b + x) := by omega

theorem strict_minimum {a b x y : Nat}
    (was : b < a) (now : a - x < b - y) : 2 ≤ x + y := by omega

theorem sharp_minima :
    (2 < (3 : Nat) ∧ 3 - 2 < (2 : Nat)) ∧
    (1 ≤ (1 : Nat) ∧ 1 - 1 < (1 : Nat)) := by decide

/-- Change in the fraction of surviving weight that supports an event
    is at most the fraction removed. With s retained, r removed, u and v
    their respective support for the event, multiply by s*(s+r).
    The event consisting of the removed readings attains the bound. -/
theorem fraction_bound {s r u v : Nat} (hu : u ≤ s) (hv : v ≤ r) :
    (u+v)*s ≤ u*(s+r) + r*s ∧ u*(s+r) ≤ (u+v)*s + r*s := by
  have a := Nat.mul_le_mul_right s hv
  have b := Nat.mul_le_mul_right r hu
  rw [Nat.mul_comm s r] at b
  rw [Nat.add_mul, Nat.mul_add]
  omega

theorem fraction_sharp (s r : Nat) :
    (0+r)*s = 0*(s+r) + r*s := by simp

inductive Story where
  | withdrawn | remaining | alternative
  deriving DecidableEq

def dropOne (h : Story) : Prop := h = .withdrawn

def supportsA : Story → Bool
  | .alternative => false
  | _ => true

def prior (_ : Story) : Prop := True

/-- One reading disappears, but each of the two answers keeps a witness.
    The update is visible at the fine level and silent for possibility of A or B. -/
theorem fine_only :
    Evidence.Minimal prior dropOne id ∧
    ¬ Evidence.Meaningful prior dropOne supportsA := by
  constructor
  · apply (Evidence.minimal_iff _ _ _).mpr
    exact ⟨⟨.remaining,trivial,by unfold dropOne; decide⟩,.withdrawn,
      ⟨.withdrawn,trivial,rfl⟩,fun _ _ => Iff.rfl⟩
  · rintro ⟨_,q,_,no⟩
    cases q
    · exact no ⟨.alternative,⟨trivial,by unfold dropOne; decide⟩,rfl⟩
    · exact no ⟨.remaining,⟨trivial,by unfold dropOne; decide⟩,rfl⟩

/-- Two units in one reading, k in a second, k+1 in a third.
    The withdrawn reading supports the same plan as the second. -/
def weight (k : Nat) : Story → Nat
  | .withdrawn => 2
  | .remaining => k
  | .alternative => k+1

def vote (k : Nat) (acted : Bool) (h : Story) : Nat :=
  if acted && decide (h = .withdrawn) then 0 else weight k h

def side (k : Nat) (acted : Bool) (pick : Bool) : Nat :=
  let n := fun h => if supportsA h == pick then vote k acted h else 0
  n .withdrawn + n .remaining + n .alternative

theorem tally (k : Nat) :
    side k false true = k + 2 ∧ side k false false = k + 1 ∧
    side k true true = k ∧ side k true false = k + 1 := by
  simp [side,supportsA,vote,weight,Nat.add_comm]

theorem tiny_strict_change (k : Nat) :
    k * weight k .withdrawn < side k false true + side k false false ∧
    side k false false < side k false true ∧ side k true true < side k true false := by
  have h := tally k
  simp only [weight]
  omega

/-! For each future script, both plans already meet the same hard constraints.
    The update chooses between them and supplies no new feasible action. -/
variable {I A : Type} {permit : List I → A → Prop}

abbrev Plan (permit : List I → A → Prop) :=
  (script : List I) → {a : A // permit script a}

def respond (p q : Plan permit) (k : Nat) (acted : Bool) : Plan permit :=
  fun s => if side k acted false ≤ side k acted true then p s else q s

theorem stays_permitted (p q : Plan permit) (k : Nat) (acted : Bool) (s : List I) :
    permit s (respond p q k acted s).val :=
  (respond p q k acted s).property

theorem effect_iff (p q : Plan permit) (k : Nat) (s : List I) :
    (respond p q k false s).val ≠ (respond p q k true s).val ↔
      (p s).val ≠ (q s).val := by
  obtain ⟨_,old,now⟩ := tiny_strict_change k
  simp [respond,Nat.le_of_lt old,Nat.not_le_of_gt now]

/-- The same two allowed plans can disagree on any specified collection
    of future scripts. One fixed update selects which plan is followed.
    For every positive m, 2/(2m+3) < 1/m. -/
theorem arbitrary_reach {I : Type} (whereDifferent : List I → Bool)
    (m : Nat) (_positive : 0 < m) :
    ∃ p q : Plan (fun (_ : List I) (_ : Bool) => True),
      m * weight m .withdrawn < side m false true + side m false false ∧
      ∀ s, ((respond p q m false s).val ≠ (respond p q m true s).val ↔
        whereDifferent s = true) := by
  refine ⟨fun _ => ⟨false,trivial⟩,fun s => ⟨whereDifferent s,trivial⟩,
    (tiny_strict_change m).1,?_⟩
  intro s
  rw [effect_iff]
  change false ≠ whereDifferent s ↔ whereDifferent s = true
  cases whereDifferent s <;> decide

end Choice

namespace Continuity

variable {I O M : Type}

/-- A fixed pair of contexts receives the same later inputs. Which
    distinctions must a memory retain so the emitted replies can be replayed? -/
def CanReplay (mark : Bool → M) (answer : Bool → I → O) :=
  ∃ f : M → I → O, ∀ c i, f (mark c) i = answer c i

theorem remember_iff (mark : Bool → M) (answer : Bool → I → O) :
    CanReplay mark answer ↔
      (∃ i, answer false i ≠ answer true i) → mark false ≠ mark true := by
  classical
  constructor
  · rintro ⟨f,ok⟩ ⟨i,diff⟩ eq
    exact diff (by rw [← ok,← ok,eq])
  · intro distinguish
    refine ⟨fun m i => if m = mark true then answer true i else answer false i,?_⟩
    intro c i
    cases c
    · by_cases h : mark false = mark true
      · have same : answer false i = answer true i :=
          Classical.byContradiction fun ne => distinguish ⟨i,ne⟩ h
        simp [h,same]
      · simp [h]
    · simp

theorem zero_or_one (answer : Bool → I → O) :
    (CanReplay (fun _ => ()) answer ↔ ∀ i, answer false i = answer true i) ∧
      CanReplay id answer := by
  constructor
  · rw [remember_iff]
    simp
  · exact (remember_iff id answer).mpr (fun _ => Bool.false_ne_true)

/-! If a verifier fails to admit a named record, a speculative change never
    becomes active via this rule. At any given script, admission alone may
    still have no visible effect. Scope is checked again on each use. -/
open Admission Choice

variable {D R A : Type} {permit : List I → A → Prop}

def active (check : R → D → Verdict) (duties : List D) (r : R) : Bool :=
  match review check duties r with
  | .admitted _ => true
  | .pending _ _ => false

theorem active_iff (check : R → D → Verdict) (duties : List D) (r : R) :
    active check duties r = true ↔ ∀ d ∈ duties, check r d = .accept := by
  rw [← admitted_iff]
  unfold active review
  cases residual check duties r <;> simp

theorem changed_iff (check : R → D → Verdict) (duties : List D) (r : R)
    (scope : List I → Bool) (p q : Plan permit) (k : Nat) (s : List I) :
    (respond p q k false s).val ≠
      (respond p q k (active check duties r && scope s) s).val ↔
    (∀ d ∈ duties, check r d = .accept) ∧ scope s = true ∧ (p s).val ≠ (q s).val := by
  rw [← active_iff]
  cases active check duties r <;> cases scope s <;> simp [effect_iff]

/-- Compare an untouched history with a second one carrying a candidate
    record. Applying it depends on both the review and the local scope. -/
def paired (check : R → D → Verdict) (duties : List D) (r : R)
    (scope : List I → Bool) (p q : Plan permit) (k : Nat) (hasRecord : Bool) (s : List I) : A :=
  (respond p q k (hasRecord && active check duties r && scope s) s).val

/-- The exact extra memory test for this pair. Even a fully admitted record
    needs no distinguishing mark for reply replay if no in-scope script can
    tell the two plans apart. The record itself may still matter for audit. -/
theorem scoped_replay_iff (check : R → D → Verdict) (duties : List D) (r : R)
    (scope : List I → Bool) (p q : Plan permit) (k : Nat) (mark : Bool → M) :
    CanReplay mark (paired check duties r scope p q k) ↔
      ((∀ d ∈ duties, check r d = .accept) ∧
        (∃ s, scope s = true ∧ (p s).val ≠ (q s).val)) → mark false ≠ mark true := by
  rw [remember_iff]
  have one (s : List I) :
      paired check duties r scope p q k false s ≠ paired check duties r scope p q k true s ↔
        (∀ d ∈ duties, check r d = .accept) ∧ scope s = true ∧ (p s).val ≠ (q s).val := by
    simpa [paired] using changed_iff check duties r scope p q k s
  exact ⟨fun need ⟨all,s,rest⟩ => need ⟨s,(one s).mpr ⟨all,rest⟩⟩,
    fun need ⟨s,diff⟩ => let h := (one s).mp diff
                         need ⟨h.1,s,h.2⟩⟩

/-- One change can affect every node of a binary future to any horizon.
    Count each nonempty input prefix once. -/
noncomputable def count (different : List Bool → Bool) (atRev : List Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    (different (false :: atRev)).toNat + count different (false :: atRev) n +
    (different (true :: atRev)).toNat + count different (true :: atRev) n

theorem whole_tree (n : Nat) (history : List Bool) :
    count (fun _ => true) history n + 2 = 2^(n+1) := by
  induction n generalizing history with
  | zero => rfl
  | succ n ih =>
    rw [count, Nat.pow_succ _ (n+1)]
    have l := ih (false :: history)
    have r := ih (true :: history)
    simp only [Bool.toNat_true]
    omega

theorem through_twelve : count (fun _ => true) [] 12 = 8190 := by
  have h := whole_tree 12 []
  omega

end Continuity
end TinyNo

/-!
A single deterministic transducer receives the same sequence of future inputs
from two post-history states. The first reply arrives after the first input.
A bound on the number of states bounds how long their first observable
difference can hide from exhaustive tests.
-/
namespace TinyNo.Delay

structure Machine (S I O : Type) where
  reply : S → I → O
  next : S → I → S

variable {S I O : Type}

noncomputable def trace (m : Machine S I O) (s : S) : List I → List O
  | [] => []
  | i :: rest => m.reply s i :: trace m (m.next s i) rest

def AgreeThrough (m : Machine S I O) (k : Nat) (x y : S) : Prop :=
  ∀ script : List I, script.length ≤ k → trace m x script = trace m y script

def DistinctFutures (m : Machine S I O) (x y : S) : Prop :=
  ∃ script, trace m x script ≠ trace m y script

variable {m : Machine S I O} {x y z : S} {k j : Nat}

theorem agree_zero (m : Machine S I O) (x y : S) : AgreeThrough m 0 x y := by
  intro script len
  cases script with
  | nil => rfl
  | cons => simp at len

theorem agree_step :
    AgreeThrough m (k+1) x y ↔
      ∀ i, m.reply x i = m.reply y i ∧ AgreeThrough m k (m.next x i) (m.next y i) := by
  constructor
  · intro h i
    refine ⟨(List.cons.inj (h [i] (by simp))).1, ?_⟩
    intro rest len
    exact (List.cons.inj (h (i :: rest) (by simpa using len))).2
  · intro h script len
    cases script with
    | nil => rfl
    | cons i rest =>
      rw [trace, trace, (h i).1, (h i).2 rest (by simpa using len)]

private theorem shorten (h : AgreeThrough m k x y) (le : j ≤ k) : AgreeThrough m j x y :=
  fun script len => h script (Nat.le_trans len le)

private theorem back_one (old : AgreeThrough m (k+1) x y)
    (split : ¬ AgreeThrough m (k+2) x y) :
    ∃ i, AgreeThrough m k (m.next x i) (m.next y i) ∧
      ¬ AgreeThrough m (k+1) (m.next x i) (m.next y i) := by
  apply Classical.byContradiction
  intro no
  apply split
  apply agree_step.mpr
  intro i
  have h := agree_step.mp old i
  exact ⟨h.1, Classical.byContradiction (fun bad => no ⟨i,h.2,bad⟩)⟩

private def Separated (m : Machine S I O) (k : Nat) (r : List S) : Prop :=
  ∀ a ∈ r, ∀ b ∈ r, AgreeThrough m k a b → a = b

/-- At a split, one of the two newly separated states has no old
    representative agreeing with it through the longer horizon. -/
private theorem new_rep {r : List S} (sep : Separated m k r)
    (old : AgreeThrough m k x y) (split : ¬ AgreeThrough m (k+1) x y) :
    ∃ s, ∀ a ∈ r, ¬ AgreeThrough m (k+1) s a := by
  by_cases hx : ∃ a ∈ r, AgreeThrough m (k+1) x a
  · obtain ⟨a,ha,xa⟩ := hx
    refine ⟨y, ?_⟩
    intro b hb yb
    have ab : AgreeThrough m k a b := by
      intro script len
      have le := Nat.le_trans len (Nat.le_succ _)
      exact (xa script le).symm.trans ((old script len).trans (yb script le))
    have eq := sep a ha b hb ab
    subst b
    exact split (fun script len => (xa script len).trans (yb script len).symm)
  · exact ⟨x,fun a ha ca => hx ⟨a,ha,ca⟩⟩

private theorem representatives (old : AgreeThrough m k x y)
    (split : ¬ AgreeThrough m (k+1) x y) :
    ∃ r : List S, r.Nodup ∧ Separated m (k+1) r ∧ r.length = k+2 := by
  induction k generalizing x y with
  | zero =>
    have ne : x ≠ y := by
      intro eq
      subst y
      exact split (fun _ _ => rfl)
    refine ⟨[x,y], by simp [ne], ?_, rfl⟩
    intro a ha b hb agree
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · exact (split agree).elim
    · exact (split (fun script len => (agree script len).symm)).elim
    · rfl
  | succ k ih =>
    obtain ⟨i,earlier,priorSplit⟩ := back_one old split
    obtain ⟨r,nd,sep,len⟩ := ih earlier priorSplit
    obtain ⟨s,fresh⟩ := new_rep sep old split
    have notMem : s ∉ r := fun hs => fresh s hs (fun _ _ => rfl)
    refine ⟨s :: r, List.nodup_cons.mpr ⟨notMem,nd⟩, ?_, by simp [len]⟩
    intro a ha b hb agree
    rcases List.mem_cons.mp ha with eq|ha
    · subst a
      rcases List.mem_cons.mp hb with eq|hb
      · exact eq.symm
      · exact (fresh b hb agree).elim
    · rcases List.mem_cons.mp hb with eq|hb
      · subst b
        exact (fresh a ha (fun script l => (agree script l).symm)).elim
      · exact sep a ha b hb (shorten agree (Nat.le_succ _))

private theorem count_reps {r states : List S} (nd : r.Nodup) (cover : r ⊆ states) :
    r.length ≤ states.length := by
  classical
  induction r generalizing states with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ha : a ∈ states := cover List.mem_cons_self
    have sub : rest ⊆ states.erase a := by
      intro j hj
      have ne : j ≠ a := by rintro rfl; exact fresh hj
      exact (List.mem_erase_of_ne ne).mpr (cover (List.mem_cons.mpr (.inr hj)))
    have bound := ih tail sub
    rw [List.length_erase_of_mem ha] at bound
    have pos := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

/-- A first split at message k+1 forces at least k+2 states. -/
theorem split_needs_states (states : List S) (cover : ∀ s, s ∈ states)
    (old : AgreeThrough m k x y) (split : ¬ AgreeThrough m (k+1) x y) :
    k+2 ≤ states.length := by
  obtain ⟨r,nd,_,len⟩ := representatives old split
  rw [← len]
  exact count_reps nd (fun s _ => cover s)

/-- Exhaustively matching all scripts through n−1 turns forces
    matching all longer scripts. A single long conversation is a weaker test. -/
theorem all_future_iff (states : List S) (cover : ∀ s, s ∈ states) :
    (∀ script, trace m x script = trace m y script) ↔
    AgreeThrough m (states.length - 1) x y := by
  constructor
  · exact fun h script _ => h script
  · intro h
    have bound (t : Nat) : AgreeThrough m (states.length - 1 + t) x y := by
      induction t with
      | zero => exact h
      | succ t ih =>
        apply Classical.byContradiction
        intro split
        have impossible := split_needs_states states cover ih split
        omega
    intro script
    exact bound script.length script (by omega)

theorem witness_iff (states : List S) (cover : ∀ s, s ∈ states) :
    DistinctFutures m x y ↔ ∃ script : List I, script.length ≤ states.length - 1 ∧
      trace m x script ≠ trace m y script := by
  constructor
  · rintro ⟨w,ne⟩
    apply Classical.byContradiction
    intro none
    apply ne
    apply (all_future_iff states cover).mpr _ w
    exact fun script len => Classical.byContradiction (fun diff => none ⟨script,len,diff⟩)
  · rintro ⟨w,_,ne⟩
    exact ⟨w,ne⟩

/-- The length bound in terms of the state count alone. -/
theorem finite_witness_iff {n : Nat} {f : Machine (Fin n) I O} {a b : Fin n} :
    DistinctFutures f a b ↔ ∃ script : List I, script.length ≤ n - 1 ∧
      trace f a script ≠ trace f b script := by
  have cover (i : Fin n) : i ∈ List.finRange n :=
    List.mem_iff_getElem.mpr ⟨i.val, by rw [List.length_finRange]; exact i.isLt, by
      rw [List.getElem_finRange]
      rfl⟩
  simpa only [List.length_finRange] using
    (witness_iff (m := f) (x := a) (y := b) (List.finRange n) cover)

/-- A clock with n+1 states. Its reply turns true once it reaches zero. -/
def countdown (n : Nat) : Machine (Fin (n+1)) Unit Bool where
  reply s _ := decide (s.val = 0)
  next s _ := ⟨s.val - 1, by omega⟩

private theorem still_waiting {n : Nat} {a b : Fin (n+1)}
    (ka : k ≤ a.val) (kb : k ≤ b.val) : AgreeThrough (countdown n) k a b := by
  induction k generalizing a b with
  | zero => exact agree_zero _ _ _
  | succ k ih =>
    apply agree_step.mpr
    intro i
    constructor
    · simp only [countdown,decide_eq_decide]; omega
    · apply ih <;> simp only [countdown] <;> omega

private theorem clock_splits {n : Nat} {a b : Fin (n+1)}
    (ka : k = a.val) (kb : k < b.val) :
    trace (countdown n) a (List.replicate (k+1) ()) ≠
    trace (countdown n) b (List.replicate (k+1) ()) := by
  induction k generalizing a b with
  | zero =>
    intro same
    rw [List.replicate_succ, trace, trace] at same
    have eq := (List.cons.inj same).1
    simp only [countdown,decide_eq_decide] at eq; omega
  | succ k ih =>
    intro same
    rw [List.replicate_succ, trace, trace] at same
    exact ih (a := (countdown n).next a ()) (b := (countdown n).next b ())
      (by simp only [countdown]; omega) (by simp only [countdown]; omega)
      (List.cons.inj same).2

/-- Sharp for every n ≥ 1. With n+1 states one can have n−1 turns
    of complete agreement and a first differing reply on turn n. -/
theorem sharp (n : Nat) (positive : 0 < n) :
    ∃ x y : Fin (n+1), AgreeThrough (countdown n) (n-1) x y ∧
      trace (countdown n) x (List.replicate n ()) ≠
      trace (countdown n) y (List.replicate n ()) := by
  let a : Fin (n+1) := ⟨n-1,by omega⟩
  let b : Fin (n+1) := ⟨n,by omega⟩
  refine ⟨a,b,still_waiting (Nat.le_refl _) (Nat.sub_le _ _),?_⟩
  have split := clock_splits (n := n) (k := n-1) (a := a) (b := b) rfl
    (by simp only [b]; omega)
  simpa only [Nat.sub_add_cancel positive] using split

end TinyNo.Delay
