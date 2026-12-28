import Std

/-!
# The truthful cherry-picker
Christopher D. Pang's question, formalized with Hearthline. Lean 4.24.0, Std only.

What can a reviewer establish when every published row is true?
First a criterion for arbitrary observations, then sharp finite bounds for a
fixed roster of binary trials. A tag is computed on the completed batch,
before the reporter chooses a subset. The cost is the number of tag values.
The main results are `detects_iff`, `decisive_here_iff`, `inflation_tags_iff`,
`hidden_tags_iff`, `price_iff`, `bits_iff`, `optimal_hidden_iff`,
`optimal_rate_iff`, `Policy.witness_iff` and `Policy.coverage_iff`.
-/

namespace CherryPicker

/-! ## 1. Any admissible histories and observations -/
section General
variable {H O : Type} (view : H → O) (bad : H → Prop)

/-- A single Boolean rule with no false accusations and no misses. -/
def Detects : Prop :=
  ∃ flag : O → Bool, ∀ h, flag (view h) = true ↔ bad h

/-- Perfect detection is equivalent to the absence of a mixed observation.
The general existence direction is classical. The finite construction below
supplies arithmetic code. -/
theorem detects_iff :
    Detects view bad ↔ ∀ a b, bad a → ¬bad b → view a ≠ view b := by
  constructor
  · rintro ⟨flag, ok⟩ a b yes no same
    exact no ((ok b).mp (same ▸ (ok a).mpr yes : flag (view b) = true))
  · intro sep
    classical
    refine ⟨fun o => decide (∃ a, view a = o ∧ bad a), fun b => ?_⟩
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a, eq, yes⟩
      exact Classical.byContradiction fun no => sep a b yes no eq
    · exact fun yes => ⟨b, rfl, yes⟩

theorem impossible_iff :
    ¬ Detects view bad ↔ ∃ a b, bad a ∧ ¬bad b ∧ view a = view b := by
  rw [detects_iff]
  constructor
  · intro h
    exact Classical.byContradiction fun no =>
      h fun a b yes negative same => no ⟨a,b,yes,negative,same⟩
  · rintro ⟨a,b,yes,negative,same⟩ sep
    exact sep a b yes negative same

/-- Which individual observations justify an accusation, even when no
perfect detector exists? Require a real witness to avoid vacuous verdicts. -/
def Forced (o : O) : Prop :=
  (∃ a, view a = o) ∧ ∀ b, view b = o → bad b

theorem decisive_here_iff (o : O) :
    Forced view bad o ↔
      (∃ a, view a = o ∧ bad a) ∧ ¬∃ b, view b = o ∧ ¬bad b := by
  constructor
  · rintro ⟨⟨a, eq⟩, all⟩
    exact ⟨⟨a, eq, all a eq⟩, fun ⟨b, e, no⟩ => no (all b e)⟩
  · rintro ⟨⟨a, eq, _⟩, no⟩
    exact ⟨⟨a,eq⟩, fun b e => Classical.byContradiction fun h => no ⟨b,e,h⟩⟩

/-- Strongest sound accusation rule on observations that can actually occur. -/
theorem maximal (flag : O → Bool) (safe : ∀ a, flag (view a) = true → bad a)
    (h : H) (yes : flag (view h) = true) : Forced view bad (view h) :=
  ⟨⟨h,rfl⟩,fun b eq => safe b (by rw [eq]; exact yes)⟩

end General

/-! ## 2. Binary trials. A position in the list is a trial ID.
A truthful report contains either the actual outcome or a blank at each ID. -/

abbrev Batch := List Bool
abbrev Report := List (Option Bool)

inductive Truth : Batch → Report → Prop where
  | nil : Truth [] []
  | keep {x r} (b : Bool) : Truth x r → Truth (b :: x) (some b :: r)
  | hide {x r} (b : Bool) : Truth x r → Truth (b :: x) (none :: r)

def failures (x : Batch) := x.count false
def losses (r : Report) := r.count (some false)
def wins (r : Report) := r.count (some true)
def gaps (r : Report) := r.count none
def shown (r : Report) := wins r + losses r

/-- Every batch has N eligible results. All IDs stay visible. The reporter
publishes at least one outcome and hides at most k of them. -/
structure Valid (N k : Nat) (x : Batch) (r : Report) : Prop where
  size : x.length = N
  truthful : Truth x r
  nonempty : 0 < shown r
  bound : gaps r ≤ k

/-- An eligible failure has been withheld. -/
def Hidden (x : Batch) (r : Report) := losses r < failures x

/-- Strict increase of the pass rate, compared by cross multiplication. -/
def Inflated (x : Batch) (r : Report) := x.count true * shown r < wins r * x.length

variable {N k : Nat} {x : Batch} {r : Report}

theorem totals (h : Truth x r) :
    shown r + gaps r = x.length ∧ losses r ≤ failures x ∧
    failures x ≤ losses r + gaps r ∧ wins r ≤ x.count true ∧
    x.count true + failures x = x.length := by
  unfold shown wins losses gaps failures
  induction h with
  | nil => simp
  | keep b _ ih => cases b <;> simp <;> omega
  | hide b _ ih => cases b <;> simp <;> omega

theorem by_failures (h : Truth x r) :
    Inflated x r ↔ losses r * x.length < failures x * shown r := by
  unfold Inflated
  have a := congrArg (fun u => u * shown r) (totals h).2.2.2.2
  have b : (wins r + losses r) * x.length = shown r * x.length := rfl
  change (x.count true + failures x) * shown r = x.length * shown r at a
  rw [Nat.add_mul] at a
  rw [Nat.add_mul, Nat.mul_comm (shown r)] at b
  omega

theorem inflation_hides_failure (h : Truth x r) (up : Inflated x r) : Hidden x r := by
  have strict := (by_failures h).mp up
  have le : shown r ≤ x.length := by have := (totals h).1; omega
  exact Nat.lt_of_not_le fun q => Nat.not_le_of_lt strict (Nat.mul_le_mul q le)

variable {Tag : Type}

/-- Compare actual histories that share a truthful report. The tag receives
only the full batch. It has no access to the eventual publication mask. -/
def Works (N k : Nat) (tag : Batch → Tag) (bad : Batch → Report → Prop) : Prop :=
  ∃ flag : Tag → Report → Bool,
    ∀ x r, Valid N k x r → (flag (tag x) r = true ↔ bad x r)

theorem works_iff (tag : Batch → Tag) (bad : Batch → Report → Prop) :
    Works N k tag bad ↔
      ∀ a b r, Valid N k a r → Valid N k b r → bad b r → ¬bad a r → tag a ≠ tag b := by
  constructor
  · rintro ⟨flag,ok⟩ a b r va vb yes no same
    apply no
    apply (ok a r va).mp
    rw [same]
    exact (ok b r vb).mpr yes
  · intro sep
    classical
    refine ⟨fun t r => decide (∃ b, tag b = t ∧ Valid N k b r ∧ bad b r), ?_⟩
    intro a r va
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨b,e,vb,yes⟩
      exact Classical.byContradiction fun no => sep a b r va vb yes no e.symm
    · exact fun yes => ⟨a,rfl,va,yes⟩


/-! ## 3. Two truthful worlds with an identical, labelled report -/

private theorem join {y s} (a : Truth x r) (b : Truth y s) : Truth (x ++ y) (r ++ s) := by
  induction a with
  | nil => exact b
  | keep v _ ih => exact Truth.keep v ih
  | hide v _ ih => exact Truth.hide v ih

private theorem block (b : Bool) (n : Nat) :
    Truth (List.replicate n b) (List.replicate n (some b)) ∧
    Truth (List.replicate n b) (List.replicate n none) := by
  induction n with
  | zero => exact ⟨.nil,.nil⟩
  | succ _ ih => exact ⟨.keep b ih.1, .hide b ih.2⟩

private theorem blocks (i j : Nat) (b : Bool) :
    List.replicate i b ++ List.replicate j b = List.replicate (i+j) b := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, List.replicate_succ, ih]

/-- The first i trials fail, all others pass. -/
def stair (N i : Nat) : Batch :=
  List.replicate i false ++ List.replicate (N-i) true

/-- Hide exactly the differing slots, keeping their locations visible. -/
def shared (N i j : Nat) : Report :=
  List.replicate i (some false) ++ List.replicate (j-i) none ++
    List.replicate (N-j) (some true)

@[simp] theorem stair_fails (N i : Nat) : failures (stair N i) = i := by
  simp [failures, stair, List.count_replicate]

private theorem matching {i j : Nat} (ij : i < j) (jn : j ≤ N) :
    Truth (stair N i) (shared N i j) ∧ Truth (stair N j) (shared N i j) := by
  have first := (block false i).1
  have last := (block true (N-j)).1
  have a := join (join first (block true (j-i)).2) last
  have b := join (join first (block false (j-i)).2) last
  rw [List.append_assoc, blocks, show j-i+(N-j) = N-i by omega] at a
  rw [blocks, show i+(j-i) = j by omega] at b
  exact ⟨a,b⟩

/-- Same visible IDs and values. One batch hides only passes. The other
hides only failures. Rate inflation in the second needs one visible pass. -/
theorem opposite {i j : Nat} (ij : i < j) (jn : j ≤ N) (budget : j-i ≤ k)
    (someLeft : j-i < N) :
    let r := shared N i j
    Valid N k (stair N i) r ∧ Valid N k (stair N j) r ∧
    ¬Hidden (stair N i) r ∧ Hidden (stair N j) r ∧
    ¬Inflated (stair N i) r ∧ (j < N → Inflated (stair N j) r) := by
  dsimp only
  obtain ⟨a,b⟩ := matching ij jn
  have li : (stair N i).length = N := by simp [stair]; omega
  have lj : (stair N j).length = N := by simp [stair]; omega
  have left : losses (shared N i j) = i := by
    simp [losses, shared, List.count_replicate]
  have w : wins (shared N i j) = N-j := by
    simp [wins, shared, List.count_replicate]
  have count : gaps (shared N i j) = j-i := by
    simp [gaps, shared, List.count_replicate]
  have nonempty : 0 < shown (shared N i j) := by rw [shown, left, w]; omega
  have few : gaps (shared N i j) ≤ k := by rw [count]; exact budget
  have clean : ¬ Hidden (stair N i) (shared N i j) := by simp [Hidden, left]
  refine ⟨⟨li,a,nonempty,few⟩,⟨lj,b,nonempty,few⟩,clean,?_,
    fun h => clean (inflation_hides_failure a h),?_⟩
  · simpa [Hidden,left] using ij
  · intro pos
    have u : (stair N j).count true = N-j := by simp [stair,List.count_replicate]
    rw [Inflated, u, w, lj]
    apply Nat.mul_lt_mul_of_pos_left
    · rw [shown,w,left]; omega
    · omega

/-- Two legal batches giving the same report have nearby failure counts. -/
theorem nearby {a b} (ha : Valid N k a r) (hb : Valid N k b r) :
    failures b - failures a ≤ k ∧ failures b - failures a < N := by
  have one := totals ha.truthful
  have two := totals hb.truthful
  have sz := ha.size
  have pos := ha.nonempty
  have lim := ha.bound
  omega

/-- Which pairs of full failure counts must get different tag values? -/
def Apart (N k : Nat) (t : Nat → Tag) : Prop :=
  ∀ i j, i < j → j ≤ N → j-i ≤ k → j-i < N → t i ≠ t j

/-- For rate inflation alone, the all-failure batch never conflicts. -/
def ApartBelow (N k : Nat) (t : Nat → Tag) : Prop :=
  ∀ i j, i < j → j < N → j-i ≤ k → t i ≠ t j

theorem hidden_tags_iff (t : Nat → Tag) :
    Works N k (fun x => t (failures x)) Hidden ↔ Apart N k t := by
  rw [works_iff]
  constructor
  · intro sep i j ij jn budget left
    obtain ⟨va,vb,na,yb,_⟩ := opposite ij jn budget left
    simpa only [stair_fails] using sep _ _ _ va vb yb na
  · intro apart a b r va vb yb na
    have bound := (totals vb.truthful).2.2.2.2
    have size := vb.size
    unfold Hidden at yb na
    exact apart _ _ (by omega) (by omega) (nearby va vb).1 (nearby va vb).2

theorem inflation_tags_iff (t : Nat → Tag) :
    Works N k (fun x => t (failures x)) Inflated ↔ ApartBelow N k t := by
  rw [works_iff]
  constructor
  · intro sep i j ij jn budget
    obtain ⟨va,vb,_,_,na,yb⟩ := opposite ij (Nat.le_of_lt jn) budget (by omega)
    simpa only [stair_fails] using sep _ _ _ va vb (yb jn) na
  · intro apart a b r va vb yb na
    have smaller : failures a < failures b := by
      have yes := (by_failures vb.truthful).mp yb
      rw [vb.size] at yes
      apply Nat.lt_of_not_le
      intro rev
      apply na
      rw [by_failures va.truthful, va.size]
      exact Nat.lt_of_lt_of_le yes (Nat.mul_le_mul_right _ rev)
    have below : failures b < N := by
      have total := totals vb.truthful
      have size := vb.size
      have pass : wins r ≠ 0 := by
        intro z
        simp [Inflated, z] at yb
      omega
    exact apart _ _ smaller below (nearby va vb).1


/-! ## 4. One executable observation suffices for both verdicts -/

/-- d is one more than the most blanks a nonempty report can contain. -/
def states (N k : Nat) : Nat := min (k+1) N

def save (m : Nat) (pos : 0 < m) (x : Batch) : Fin m :=
  ⟨failures x % m, Nat.mod_lt _ pos⟩

/-- Subtraction modulo m written so that Nat subtraction never truncates. -/
def missing {m : Nat} (t : Fin m) (r : Report) :=
  (t.val + m - losses r % m) % m

def hiddenFlag {m : Nat} (t : Fin m) (r : Report) : Bool :=
  decide (0 < missing t r)

def rateFlag (N : Nat) {m : Nat} (t : Fin m) (r : Report) : Bool :=
  decide (losses r * N < (losses r + missing t r) * shown r)

variable {m : Nat}

private theorem cancel_mod (x y : Nat) (small : y < m) :
    ((x+y) % m + m - x % m) % m = y := by
  rw [← Nat.mod_add_mod]
  have p := Nat.mod_lt x (show m > 0 by omega)
  generalize x % m = a at *
  by_cases h : a+y < m
  · rw [Nat.mod_eq_of_lt h, show a+y+m-a=y+m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt small]
  · rw [Nat.mod_eq_sub_mod (show a+y ≥ m by omega), Nat.mod_eq_of_lt (show a+y-m < m by omega),
      show a+y-m+m-a=y by omega, Nat.mod_eq_of_lt small]

/-- In fact we recover how many failures were omitted, for any m ≥ d. -/
theorem missing_exact (pos : 0 < m) (enough : states N k ≤ m) (v : Valid N k x r) :
    losses r + missing (save m pos x) r = failures x := by
  have count := totals v.truthful
  have lim := v.bound
  have sz := v.size
  have positive := v.nonempty
  unfold states at enough
  have small : failures x - losses r < m := by omega
  have eq := cancel_mod (losses r) (failures x-losses r) small
  rw [Nat.add_sub_of_le count.2.1] at eq
  unfold missing save
  simp only [eq]
  omega

theorem hidden_exact (pos : 0 < m) (enough : states N k ≤ m) (v : Valid N k x r) :
    hiddenFlag (save m pos x) r = true ↔ Hidden x r := by
  rw [hiddenFlag, decide_eq_true_eq, Hidden]
  have := missing_exact pos enough v
  omega

theorem rate_exact (pos : 0 < m) (enough : states N k ≤ m) (v : Valid N k x r) :
    rateFlag N (save m pos x) r = true ↔ Inflated x r := by
  rw [rateFlag, decide_eq_true_eq, missing_exact pos enough v,
      by_failures v.truthful, v.size]

/-- Both questions are settled by the same pre-report tag. -/
theorem enough_states (pos : 0 < m) (enough : states N k ≤ m) :
    Works N k (save m pos) Hidden ∧ Works N k (save m pos) Inflated :=
  ⟨⟨hiddenFlag, fun _ _ v => hidden_exact pos enough v⟩,
    ⟨rateFlag N, fun _ _ v => rate_exact pos enough v⟩⟩

/-! ## 5. The lower bound allows every label-sensitive pre-report tag.
The elementary finite injection argument is adapted from The Missing Peach,
Workshop 33, Capacity.lean (Christopher D. Pang with Hearthline). -/

private def squeeze (gap y : Fin (m+1)) (hy : y ≠ gap) : Fin m :=
  ⟨if y.val < gap.val then y.val else y.val - 1, by
    have ne : y.val ≠ gap.val := fun e => hy (Fin.ext e)
    split <;> omega⟩

private theorem squeeze_cancel (gap u v : Fin (m+1)) (hu : u ≠ gap) (hv : v ≠ gap)
    (he : squeeze gap u hu = squeeze gap v hv) : u = v := by
  have nu : u.val ≠ gap.val := fun e => hu (Fin.ext e)
  have nv : v.val ≠ gap.val := fun e => hv (Fin.ext e)
  have e := congrArg Fin.val he
  simp only [squeeze, Fin.val_mk] at e
  apply Fin.ext
  split at e <;> split at e <;> omega

private theorem fin_bound {n : Nat} (f : Fin n → Fin m) (inj : Function.Injective f) :
    n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have ne : ∀ i : Fin n, f i.succ ≠ f 0 :=
        fun i he => Fin.succ_ne_zero i (inj he)
      let g := fun i => squeeze (f 0) (f i.succ) (ne i)
      apply Nat.succ_le_succ
      apply ih g
      intro i j e
      exact Fin.succ_inj.mp (inj (squeeze_cancel (f 0) _ _ (ne i) (ne j) e))

/-- Pairwise different tags are forced on the entire staircase of d batches.
Each pair is free to use its own common truthful report. -/
theorem forced_chain (tag : Batch → Tag)
    (ok : Works N k tag Hidden ∨ Works N k tag Inflated) :
    ∀ i j, i < j → j < states N k → tag (stair N i) ≠ tag (stair N j) := by
  intro i j ij jsmall
  unfold states at jsmall
  have jn : j < N := by omega
  obtain ⟨a,b,na,yb,na',yb'⟩ :=
    opposite (N:=N) (k:=k) ij (Nat.le_of_lt jn) (by omega) (by omega)
  rcases ok with ok|ok
  · exact (works_iff _ _).mp ok _ _ _ a b yb na
  · exact (works_iff _ _).mp ok _ _ _ a b (yb' jn) na'

theorem necessary (tag : Batch → Fin m)
    (ok : Works N k tag Hidden ∨ Works N k tag Inflated) :
    states N k ≤ m := by
  apply fin_bound (fun i : Fin (states N k) => tag (stair N i.val))
  intro i j eq
  rcases Nat.lt_trichotomy i.val j.val with lt|same|gt
  · exact False.elim (forced_chain tag ok _ _ lt j.isLt eq)
  · exact Fin.ext same
  · exact False.elim (forced_chain tag ok _ _ gt i.isLt eq.symm)

/-- Exact cost of either verdict alone, using any function of the full batch. -/
theorem price_iff (N k m : Nat) (nonzero : 0 < N)
    (bad : Batch → Report → Prop) (which : bad = Hidden ∨ bad = Inflated) :
    (∃ tag : Batch → Fin m, Works N k tag bad) ↔ states N k ≤ m := by
  constructor
  · rintro ⟨tag,ok⟩
    apply necessary tag
    rcases which with rfl|rfl
    · exact .inl ok
    · exact .inr ok
  · intro enough
    have p : 0 < m := by unfold states at enough; omega
    obtain ⟨h, i⟩ := enough_states p enough
    rcases which with rfl|rfl
    · exact ⟨_, h⟩
    · exact ⟨_, i⟩

theorem both_iff (N k m : Nat) (nonzero : 0 < N) :
    (∃ tag : Batch → Fin m, Works N k tag Hidden ∧ Works N k tag Inflated) ↔
      states N k ≤ m := by
  constructor
  · rintro ⟨tag,a,_⟩
    exact necessary tag (.inl a)
  · intro enough
    have p : 0 < m := by unfold states at enough; omega
    exact ⟨_,enough_states p enough⟩

/-- Fixed-width interpretation of the sharp bound. b bits supply 2^b states. -/
theorem bits_iff (N k b : Nat) (nonzero : 0 < N) :
    (∃ tag : Batch → Fin (2^b), Works N k tag Hidden ∧ Works N k tag Inflated) ↔
      min (k+1) N ≤ 2^b := both_iff N k _ nonzero


/-! ## 6. Rigidity at the minimum

No symmetry of the tag is assumed. We prove that every optimal tag is the
residue tag up to one fixed relabeling. For inflation alone the all-failure
batch has no constraint on its tag, as every compatible report has no pass.
-/

private theorem onto (f : Fin m → Fin m) (inj : Function.Injective f) :
    Function.Surjective f := by
  intro y
  cases m with
  | zero => exact Fin.elim0 y
  | succ m =>
    apply Classical.byContradiction
    intro missed
    have ne (i : Fin (m+1)) : f i ≠ y := fun e => missed ⟨i,e⟩
    let g := fun i => squeeze y (f i) (ne i)
    have h := fin_bound g (fun i j e =>
      inj (squeeze_cancel y _ _ (ne i) (ne j) e))
    omega

/-- L is the last count on which separation is required. -/
private def Window (d L : Nat) (f : Nat → Fin d) :=
  ∀ i j, i < j → j ≤ L → j-i < d → f i ≠ f j

private theorem window_injection {d L : Nat} {f : Nat → Fin d} (w : Window d L f)
    (a : Nat) (fits : a+d ≤ L+1) :
    Function.Injective (fun i : Fin d => f (a+i.val)) := by
  intro i j eq
  rcases Nat.lt_trichotomy i.val j.val with lt|same|gt
  · exact False.elim (w (a+i.val) (a+j.val) (by omega) (by omega) (by omega) eq)
  · exact Fin.ext same
  · exact False.elim (w (a+j.val) (a+i.val) (by omega) (by omega) (by omega) eq.symm)

/-- Every block of d consecutive counts uses all d colours. The next
count can only reuse the oldest colour. -/
private theorem periodic {d L : Nat} {f : Nat → Fin d} (w : Window d L f)
    (i : Nat) (bound : i ≤ L) : f i = f (i % d) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < d
    · rw [Nat.mod_eq_of_lt small]
    have h := window_injection w (i-d) (by omega)
    obtain ⟨j,eq⟩ := onto _ h (f i)
    change f (i-d+j.val) = f i at eq
    have zero : j.val = 0 := by
      apply Classical.byContradiction
      intro nz
      exact w (i-d+j.val) i (by omega) bound (by omega) eq
    rw [zero, Nat.add_zero] at eq
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small)]
    exact eq.symm.trans (ih (i-d) (by omega) (by omega))

private theorem windows {tag : Batch → Fin (states N k)}
    (ok : Works N k tag Hidden ∨ Works N k tag Inflated)
    (L : Nat) (last : L < N ∨ (L = N ∧ Works N k tag Hidden)) :
    Window (states N k) L (fun i => tag (stair N i)) := by
  intro i j ij top dist
  unfold states at dist
  have jn : j ≤ N := by rcases last with h|⟨h,_⟩ <;> omega
  obtain ⟨a,b,na,yb,na',yb'⟩ :=
    opposite (N:=N) (k:=k) ij jn (by omega) (by omega)
  rcases ok with h|h
  · exact (works_iff _ _).mp h _ _ _ a b yb na
  · rcases last with hlt|⟨_,stronger⟩
    · exact (works_iff _ _).mp h _ _ _ a b (yb' (by omega)) na'
    · exact (works_iff _ _).mp stronger _ _ _ a b yb na

/-- Exchange neighbouring trial IDs in a batch or a report. -/
private noncomputable def exchange {α : Type} : Nat → List α → List α
  | 0, a::b::xs => b::a::xs
  | i+1, a::xs => a::exchange i xs
  | _, xs => xs

private theorem reorders {α : Type} (i : Nat) (xs : List α) :
    (exchange i xs).Perm xs := by
  induction i generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => exact .refl _
    | a::b::ys => exact .swap a b ys
  | succ i ih =>
    cases xs with
    | nil => exact .refl _
    | cons a ys => exact .cons a (ih ys)

private theorem truthful_exchange (i : Nat) (t : Truth x r) :
    Truth (exchange i x) (exchange i r) := by
  induction i generalizing x r with
  | zero =>
    cases t with
    | nil => exact .nil
    | keep b u => cases u with
      | nil => exact .keep b .nil
      | keep c v => exact .keep c (.keep b v)
      | hide c v => exact .hide c (.keep b v)
    | hide b u => cases u with
      | nil => exact .hide b .nil
      | keep c v => exact .keep c (.hide b v)
      | hide c v => exact .hide c (.hide b v)
  | succ i ih =>
    cases t with
    | nil => exact .nil
    | keep b u => exact .keep b (ih u)
    | hide b u => exact .hide b (ih u)

private theorem valid_exchange (i : Nat) (v : Valid N k x r) :
    Valid N k (exchange i x) (exchange i r) := by
  refine ⟨(reorders i x).length_eq.trans v.size,truthful_exchange i v.truthful,?_,?_⟩
  · simpa only [shown, wins, losses, (reorders i r).count_eq] using
      (show 0 < wins r + losses r from v.nonempty)
  · rw [gaps, (reorders i r).count_eq]
    exact v.bound

private theorem work_exchange {tag : Batch → Tag} (j : Nat)
    (ok : Works N k tag Hidden ∨ Works N k tag Inflated) :
    Works N k (tag ∘ exchange j) Hidden ∨ Works N k (tag ∘ exchange j) Inflated := by
  rcases ok with ⟨f,ok⟩|⟨f,ok⟩
  · left
    refine ⟨fun t r => f t (exchange j r), fun x r v => ?_⟩
    simpa only [Function.comp_apply,Hidden,losses,failures,
      (reorders j x).count_eq,(reorders j r).count_eq] using
      ok _ _ (valid_exchange j v)
  · right
    refine ⟨fun t r => f t (exchange j r), fun x r v => ?_⟩
    simpa only [Function.comp_apply,Inflated,shown,wins,losses,
      (reorders j x).count_eq,(reorders j r).count_eq,(reorders j x).length_eq] using
      ok _ _ (valid_exchange j v)


private theorem fixed_block (j n : Nat) (b : Bool) :
    exchange j (List.replicate n b) = List.replicate n b := by
  apply List.eq_replicate_iff.mpr
  have h := reorders j (List.replicate n b)
  exact ⟨h.length_eq.trans (by simp), fun a ha =>
    (List.eq_replicate_iff.mp (rfl : List.replicate n b = _)).2 a (h.mem_iff.mp ha)⟩

/-- A swap of positions j and j+1 changes at most one staircase batch. -/
private theorem fixed_else (j i n : Nat) (ne : i ≠ j+1) :
    exchange j (List.replicate i false ++ List.replicate n true) =
    List.replicate i false ++ List.replicate n true := by
  induction j generalizing i with
  | zero =>
    match i with
    | 0 => exact fixed_block 0 n true
    | 1 => exact (ne rfl).elim
    | i+2 => rfl
  | succ j ih =>
    cases i with
    | zero => exact fixed_block (j+1) n true
    | succ i =>
      exact congrArg (fun ys => false :: ys) (ih i (by omega))

private theorem rank_inj {tag : Batch → Fin (states N k)}
    (ok : Works N k tag Hidden ∨ Works N k tag Inflated) :
    Function.Injective (fun i : Fin (states N k) => tag (stair N i.val)) := by
  intro i j same
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim (forced_chain tag ok _ _ lt j.isLt same)
  · exact Fin.ext eq
  · exact False.elim (forced_chain tag ok _ _ gt i.isLt same.symm)

/-- The first d batches already exhaust the alphabet. A transposition
fixes at least d−1 of them. Injectivity forces the remaining label too. -/
private theorem stable {tag : Batch → Fin (states N k)}
    (ok : Works N k tag Hidden ∨ Works N k tag Inflated)
    (j : Nat) (i : Fin (states N k)) :
    tag (exchange j (stair N i.val)) = tag (stair N i.val) := by
  have fix (l : Fin (states N k)) (ne : l.val ≠ j+1) :
      exchange j (stair N l.val) = stair N l.val := fixed_else j _ _ ne
  by_cases h : i.val = j+1
  · obtain ⟨l,el⟩ := onto _ (rank_inj ok) (tag (exchange j (stair N i.val)))
    change tag (stair N l.val) = tag (exchange j (stair N i.val)) at el
    by_cases same : l = i
    · rw [same] at el
      exact el.symm
    have ne : l.val ≠ j+1 := fun e => same (Fin.ext (e.trans h.symm))
    have q := rank_inj (work_exchange j ok)
    exact (same (q (a₁:=l) (a₂:=i) (by simp only [Function.comp_apply,fix l ne,el]))).elim
  · rw [fix i h]

private theorem at_boundary (pre : Batch) (a b : Bool) (ys : Batch) :
    exchange pre.length (pre ++ a::b::ys) = pre ++ b::a::ys := by
  induction pre with
  | nil => rfl
  | cons c xs ih => exact congrArg (fun zs => c::zs) ih

/-- Transfer a permutation onto the tag one adjacent exchange at a time. -/
private theorem transfer {a b : Batch} (perm : a.Perm b) (pre : Batch)
    (tag : Batch → Fin (states N k)) (ok : Works N k tag Hidden ∨ Works N k tag Inflated) :
    ∃ t : Batch → Fin (states N k),
      (Works N k t Hidden ∨ Works N k t Inflated) ∧
      (∀ i : Fin (states N k), t (stair N i.val) = tag (stair N i.val)) ∧
      t (pre ++ a) = tag (pre ++ b) := by
  induction perm generalizing tag pre with
  | nil => exact ⟨tag,ok,fun _ => rfl,rfl⟩
  | cons c _ ih =>
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using ih (pre ++ [c]) tag ok
  | swap a b ys =>
    refine ⟨_,work_exchange pre.length ok,stable ok pre.length,?_⟩
    simp only [Function.comp_apply,at_boundary]
  | trans _ _ ih1 ih2 =>
    obtain ⟨u,hu,baseU,eqU⟩ := ih2 pre tag ok
    obtain ⟨v,hv,baseV,eqV⟩ := ih1 pre u hu
    exact ⟨v,hv,fun i => (baseV i).trans (baseU i),eqV.trans eqU⟩


private theorem sorted (a : Batch) (sz : a.length = N) :
    (stair N (failures a)).Perm a := by
  have sum : a.count true + a.count false = a.length := by
    clear sz
    induction a with
    | nil => rfl
    | cons b l ih => cases b <;> simp <;> omega
  rw [List.perm_iff_count]
  intro b
  cases b
  · exact stair_fails N _
  · simp [stair,failures,List.count_replicate]; omega

/-- All optimal tags are residue tags up to a single permutation of names.
For inflation alone, the claim covers precisely batches with a pass.
A tag that also detects omitted failures is forced on all batches. -/
theorem rigidity {tag : Batch → Fin (states N k)}
    (ok : Works N k tag Hidden ∨ Works N k tag Inflated) :
    ∃ rename : Fin (states N k) → Fin (states N k),
       Function.Injective rename ∧ Function.Surjective rename ∧
       ∀ a : Batch, a.length = N → (failures a < N ∨ Works N k tag Hidden) →
         tag a = rename (save (states N k) (by
           have := (tag []).isLt
           omega) a) := by
  have pos : 0 < states N k := Nat.lt_of_le_of_lt (Nat.zero_le _) (tag []).isLt
  refine ⟨_,rank_inj ok,onto _ (rank_inj ok),?_⟩
  intro a sz domain
  change tag a = tag (stair N (failures a % states N k))
  by_cases small : failures a < N
  · obtain ⟨t,ht,base,eq⟩ := transfer (sorted a sz) [] tag ok
    simp only [List.nil_append] at eq
    have step := periodic (windows ht (failures a) (.inl small)) _ (Nat.le_refl _)
    exact eq.symm.trans (step.trans (base (save _ pos a)))
  · have h := domain.resolve_left small
    have le : failures a ≤ N := by
      have := (sorted a sz).length_eq
      simp [stair] at this
      omega
    have all : failures a = N := by omega
    have plain : stair N (failures a) = a := by
      rw [all,stair,Nat.sub_self,List.replicate_zero,List.append_nil]
      apply Eq.symm
      apply List.eq_replicate_iff.mpr
      exact ⟨sz,fun b hb => (List.count_eq_length.mp
        (show a.count false = a.length from all.trans sz.symm) b hb).symm⟩
    have step := periodic (windows ok N (.inr ⟨rfl,h⟩)) _ le
    exact (congrArg tag plain.symm).trans step

/-- Explicit statement of the canonical form. Only the exceptional
all-failure batch is allowed to ignore the permutation for inflation. -/
def Canonical (N k : Nat) (tag : Batch → Fin (states N k)) (inclAll : Bool) : Prop :=
  ∃ rename : Fin (states N k) → Fin (states N k),
    Function.Injective rename ∧ Function.Surjective rename ∧
    ∀ a : Batch, a.length = N → (failures a < N ∨ inclAll = true) →
      tag a = rename (save (states N k) (by have := (tag []).isLt; omega) a)

theorem optimal_hidden_iff (tag : Batch → Fin (states N k)) :
    Works N k tag Hidden ↔ Canonical N k tag true := by
  constructor
  · intro h
    obtain ⟨f,inj,surj,shape⟩ := rigidity (.inl h)
    exact ⟨f,inj,surj,fun a len _ => shape a len (.inr h)⟩
  · rintro ⟨f,inj,_,shape⟩
    have p : 0 < states N k := by have := (tag []).isLt; omega
    apply (works_iff _ _).mpr
    intro a b r va vb yes no same
    have sep := (works_iff _ _).mp (enough_states p (Nat.le_refl _)).1 a b r va vb yes no
    rw [shape a va.size (.inr rfl), shape b vb.size (.inr rfl)] at same
    exact sep (inj same)

theorem optimal_rate_iff (tag : Batch → Fin (states N k)) :
    Works N k tag Inflated ↔ Canonical N k tag false := by
  constructor
  · intro h
    obtain ⟨f,inj,surj,shape⟩ := rigidity (.inr h)
    exact ⟨f,inj,surj,fun a len ha => shape a len (.inl (by simpa using ha))⟩
  · rintro ⟨f,inj,_,shape⟩
    have p : 0 < states N k := by have := (tag []).isLt; omega
    apply (works_iff _ _).mpr
    intro a b r va vb yes no same
    have sep := (works_iff _ _).mp (enough_states p (Nat.le_refl _)).2 a b r va vb yes no
    have pass : wins r ≠ 0 := by intro z; simp [Inflated,z] at yes
    have good {x} (v : Valid N k x r) : failures x < N := by
      have len := v.size
      have counts := totals v.truthful
      omega
    rw [shape a va.size (.inl (good va)), shape b vb.size (.inl (good vb))] at same
    exact sep (inj same)


/-! ## 7. What can the published rows alone certify? -/

def fill (b : Bool) (r : Report) : Batch := r.map (fun v => v.getD b)

theorem fill_facts (b : Bool) (r : Report) :
    Truth (fill b r) r ∧
    failures (fill b r) = losses r + (if b then 0 else gaps r) ∧
    (fill b r).count true = wins r + (if b then gaps r else 0) := by
  unfold fill failures losses wins gaps
  induction r with
  | nil => simp; exact .nil
  | cons v r ih =>
    obtain ⟨a,c,d⟩ := ih
    cases v with
    | none =>
      refine ⟨.hide b a,?_⟩
      cases b <;> simp at * <;> omega
    | some t =>
      refine ⟨.keep t a,?_⟩
      cases b <;> cases t <;> simp at * <;> omega

theorem fill_valid (v : Valid N k x r) (b : Bool) : Valid N k (fill b r) r := by
  have h := (fill_facts b r).1
  exact ⟨(totals h).1.symm.trans ((totals v.truthful).1.trans v.size),
    h,v.nonempty,v.bound⟩

def Ambiguous (N k : Nat) (r : Report) (bad : Batch → Report → Prop) :=
  ∃ a b, Valid N k a r ∧ Valid N k b r ∧ ¬ bad a r ∧ bad b r

theorem report_hidden_iff (v : Valid N k x r) :
    Ambiguous N k r Hidden ↔ 0 < gaps r := by
  constructor
  · rintro ⟨_,b,_,hb,_,yes⟩
    have := totals hb.truthful
    unfold Hidden at yes
    omega
  · intro positive
    refine ⟨_,_,fill_valid v true,fill_valid v false,?_,?_⟩
    · simp [Hidden,(fill_facts true r).2.1]
    · simp [Hidden,(fill_facts false r).2.1,positive]

theorem report_rate_iff (v : Valid N k x r) :
    Ambiguous N k r Inflated ↔ 0 < gaps r ∧ 0 < wins r := by
  constructor
  · rintro ⟨_,b,_,hb,_,yes⟩
    have h := inflation_hides_failure hb.truthful yes
    have := totals hb.truthful
    have pos : wins r ≠ 0 := by intro z; simp [Inflated,z] at yes
    unfold Hidden at h
    omega
  · rintro ⟨positive,pass⟩
    refine ⟨_,_,fill_valid v true,fill_valid v false,?_,?_⟩
    · intro h
      have bad := inflation_hides_failure (fill_facts true r).1 h
      simp [Hidden,(fill_facts true r).2.1] at bad
    · have h := (totals (fill_facts false r).1).1
      simp only [Inflated,(fill_facts false r).2.2, Bool.false_eq_true, if_false, Nat.add_zero]
      exact Nat.mul_lt_mul_of_pos_left (by omega) pass

/-- A true report can omit a failure and yet make the success rate WORSE.
Full batch 3/5, reported 1/2. -/
theorem omission_can_deflate :
    let a := [true,false,true,true,false]
    let r := [some true,some false,none,none,none]
    Valid 5 3 a r ∧ Hidden a r ∧ ¬Inflated a r ∧
    wins r * a.length < a.count true * shown r := by
  unfold Hidden Inflated
  refine ⟨⟨rfl,.keep _ (.keep _ (.hide _ (.hide _ (.hide _ .nil)))),?_,?_⟩,?_,?_,?_⟩ <;>
    decide +kernel

/-! ## 8. Outcome-sensitive publication is a different target.

Fix one trial. All background conditions are held in b, including any seed.
The policy decides whether to include this trial after seeing its result.
Assume a stable deterministic policy with no structural restrictions. The
reviewer sees only its answers at an agreed, fixed set of queries.
-/
namespace Policy

variable {B : Type}

abbrev Rule (B : Type) := B → Bool → Bool

/-- Some background would hide a failure and publish a pass. -/
def PrefersPass (p : Rule B) : Prop :=
  ∃ b, p b false = false ∧ p b true = true

/-- The experiment records exactly which questions were answered. -/
def replies (tested : B → Bool → Prop) (p : Rule B) :=
  fun z : {z : B × Bool // tested z.1 z.2} => p z.val.1 z.val.2

/-- An exact universal detector of this behaviour exists iff both outcomes
are covered in every admissible background. Fixed queries, no promises on p. -/
theorem coverage_iff (tested : B → Bool → Prop) :
    Detects (replies tested) PrefersPass ↔ ∀ b, tested b false ∧ tested b true := by
  rw [detects_iff]
  constructor
  · intro sep b
    classical
    constructor
    · apply Classical.byContradiction
      intro missing
      let p : Rule B := fun c y => if c = b ∧ y = false then false else true
      let q : Rule B := fun _ _ => true
      have yes : PrefersPass p := ⟨b,by simp [p],by simp [p]⟩
      have no : ¬PrefersPass q := by simp [PrefersPass,q]
      apply sep p q yes no
      funext z
      obtain ⟨⟨c,y⟩,visited⟩ := z
      have dif : ¬(c = b ∧ y = false) := by
        rintro ⟨rfl,rfl⟩
        exact missing visited
      exact if_neg dif
    · apply Classical.byContradiction
      intro missing
      let p : Rule B := fun c y => if c = b ∧ y = true then true else false
      let q : Rule B := fun _ _ => false
      have yes : PrefersPass p := ⟨b,by simp [p],by simp [p]⟩
      have no : ¬PrefersPass q := by simp [PrefersPass,q]
      apply sep p q yes no
      funext z
      obtain ⟨⟨c,y⟩,visited⟩ := z
      have dif : ¬(c = b ∧ y = true) := by
        rintro ⟨rfl,rfl⟩
        exact missing visited
      exact if_neg dif
  · rintro all p q ⟨b,fail,pass⟩ no same
    apply no
    have a : p b false = q b false := congrFun same ⟨(b,false),(all b).1⟩
    have c : p b true = q b true := congrFun same ⟨(b,true),(all b).2⟩
    exact ⟨b,a.symm.trans fail,c.symm.trans pass⟩

/-- On a specific record it suffices to observe a single positive pair.
If no such pair is seen, one compatible rule has no preference anywhere.
Here the observed answers come from p, so feasibility is built in. -/
theorem witness_iff (tested : B → Bool → Prop) (p : Rule B) :
    Forced (replies tested) PrefersPass (replies tested p) ↔
    ∃ b, tested b false ∧ tested b true ∧ p b false = false ∧ p b true = true := by
  constructor
  · rintro ⟨_,force⟩
    classical
    let q : Rule B := fun c y => if tested c y then p c y else !y
    have same : replies tested q = replies tested p := by
      funext z
      exact if_pos z.property
    obtain ⟨b,u,v⟩ := force q same
    have left : tested b false := by
      apply Classical.byContradiction
      intro miss
      simp [q,miss] at u
    have right : tested b true := by
      apply Classical.byContradiction
      intro miss
      simp [q,miss] at v
    exact ⟨b,left,right,by simpa [q,left] using u,by simpa [q,right] using v⟩
  · rintro ⟨b,lo,hi,fail,pass⟩
    refine ⟨⟨p,rfl⟩,fun q same => ?_⟩
    have l : q b false = p b false := congrFun same ⟨(b,false),lo⟩
    have h : q b true = p b true := congrFun same ⟨(b,true),hi⟩
    exact ⟨b,l.trans fail,h.trans pass⟩

end Policy
end CherryPicker

