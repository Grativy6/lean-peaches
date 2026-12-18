import Handoff

/- Aggregate decisions for a single scope and base revision. Every participating
seat supplies its own authenticated choice. The host is responsible for a
complete envelope with at most one command per seat. A missing vote is never
interpreted as a Yes. -/
namespace Chorus
open Chair

variable {n : Nat}

abbrev Batch (n : Nat) := Fin n → Option (Event n)

/-- A slot is either deliberately unchanged or contains its own fresh event. -/
def GoodAt (g : Gate n) (i : Fin n) : Option (Event n) → Prop
  | none => True
  | some e => e.target = i ∧ Admitted g e

instance (g : Gate n) (i : Fin n) (a : Option (Event n)) : Decidable (GoodAt g i a) := by
  cases a <;> simp only [GoodAt] <;> infer_instance

def Good (g : Gate n) (b : Batch n) := ∀ i, GoodAt g i (b i)

instance (g : Gate n) (b : Batch n) : Decidable (Good g b) := by
  unfold Good
  infer_instance

def value (g : Gate n) (b : Batch n) (i : Fin n) : Bool :=
  match b i with
  | none => g.choices i
  | some e => e.choice

def applyBatch (g : Gate n) (b : Batch n) : Option (Gate n) :=
  if Good g b then some {g with choices := value g b, rev := g.rev+1} else none

theorem reject (g : Gate n) (b : Batch n) (bad : ¬Good g b) :
    applyBatch g b = none := by simp [applyBatch,bad]

theorem accepted {g h : Gate n} {b : Batch n} (ok : applyBatch g b = some h) :
    Good g b ∧ h.scope = g.scope ∧ h.rev = g.rev+1 ∧ h.choices = value g b := by
  unfold applyBatch at ok
  split at ok
  next valid =>
    cases ok
    exact ⟨valid,rfl,rfl,rfl⟩
  next => contradiction

theorem only_self {g h : Gate n} {b : Batch n} (ok : applyBatch g b = some h)
    (i : Fin n) (delta : h.choices i ≠ g.choices i) :
    ∃ e, b i = some e ∧ e.principal = some i ∧ e.target = i ∧
         e.scope = g.scope ∧ e.base = g.rev ∧ h.choices i = e.choice := by
  obtain ⟨good,_,_,eq⟩ := accepted ok
  have localOK := good i
  cases x : b i with
  | none =>
    exact False.elim (delta (by simp [eq,value,x]))
  | some e =>
    simp only [x, GoodAt] at localOK
    obtain ⟨target,who,scope,version⟩ := localOK
    exact ⟨e,rfl,who.trans (congrArg some target),target,scope,version,by simp [eq,value,x]⟩

/-- The private effect of an already validated array of optional decisions. -/
def revise (v : Votes n) (b : Fin n → Option Bool) : Votes n :=
  fun i => (b i).getD (v i)

def ownBatch (g : Gate n) (b : Fin n → Option Bool) : Batch n :=
  fun i => (b i).map (self g i)

theorem real_batch (g : Gate n) (b : Fin n → Option Bool) :
    applyBatch g (ownBatch g b) =
      some {g with choices := revise g.choices b, rev := g.rev+1} := by
  have ok : Good g (ownBatch g b) := by
    intro i
    unfold ownBatch
    cases e : b i with
    | none => exact True.intro
    | some a => exact ⟨rfl,self_allowed g i a⟩
  have eq : value g (ownBatch g b) = revise g.choices b := by
    funext i
    simp only [value,ownBatch,revise]
    cases b i <;> rfl
  rw [applyBatch,ite_eq_left ok,eq]

theorem entire_gate (v : Votes n) (b : Fin n → Option Bool) :
    unanimous (revise v b) = true ↔
      (∀ i, v i = false → b i = some true) ∧ (∀ i, b i ≠ some false) := by
  rw [unanimous,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro i no
      have r := h i
      unfold revise at r
      cases e : b i with
      | none => simp [e,no] at r
      | some a => cases a <;> simp_all [Option.getD]
    · intro i no
      have r := h i
      simp [revise,no] at r
  · rintro ⟨old,fresh⟩ i
    have f := fresh i
    have h := old i
    unfold revise
    cases e : b i with
    | none =>
      cases p : v i
      · exact False.elim (by have z := h p; simp [e] at z)
      · rfl
    | some a => cases a <;> first | rfl | contradiction

/-- Every Yes in the queried group comes from that seat's owner.
Someone already in agreement is free to reaffirm. -/
def approvals (y : Votes n) : Fin n → Option Bool :=
  fun i => if y i then some true else none

def release (v y : Votes n) := unanimous (revise v (approvals y))
def refusals (v : Votes n) : Votes n := fun i => !(v i)

theorem clears (v y : Votes n) :
    release v y = true ↔ ∀ i, v i = false → y i = true := by
  unfold release
  rw [entire_gate]
  simp [approvals]

theorem own_group (v : Votes n) : release v (refusals v) = true := by
  rw [clears]
  intro i h
  simp [refusals,h]

/-- If all possible groups give the same aggregate answer, every private
choice agrees. The test only needs the two original refusal groups. -/
theorem distinguish {v u : Votes n}
    (left : release v (refusals u) = true)
    (right : release u (refusals v) = true) : v = u := by
  funext i
  have a := (clears _ _).mp left i
  have b := (clears _ _).mp right i
  cases hv : v i <;> cases hu : u i <;> simp_all [refusals]

def rest (v : Votes (n+1)) : Votes n := fun i => v i.succ

def join (h : Bool) (v : Votes n) : Votes (n+1) := Fin.cases h v

theorem join_parts (v : Votes (n+1)) : join (v 0) (rest v) = v := by
  funext i
  cases i using Fin.cases <;> simp [join,rest]

def nays : {n : Nat} → Votes n → Nat
  | 0, _ => 0
  | _+1, v => nays (rest v) + if v 0 then 0 else 1

theorem joined (a : Bool) (v : Votes n) :
    nays (join a v) = nays v + if a then 0 else 1 := by
  have t : rest (join a v) = v := by funext i; simp [rest,join]
  rw [nays,t]
  cases a <;> simp [join]

theorem nays_le (v : Votes n) : nays v ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := ih (rest v)
    rw [nays]
    split <;> omega

theorem ready_zero (v : Votes n) : unanimous v = true ↔ nays v = 0 := by
  simp only [unanimous,decide_eq_true_eq]
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    rw [nays]
    constructor
    · intro h
      have z := (ih (rest v)).mp (fun i => h i.succ)
      rw [z,h 0]; rfl
    · intro h i
      have first : v 0 = true := by split at h <;> first | assumption | omega
      rw [first] at h
      cases i using Fin.cases
      · exact first
      · exact (ih _).mpr h _

/-- Containment of the No sets, with the equality case. -/
theorem dominates (u v : Votes n) (sub : ∀ i, u i = false → v i = false) :
    nays u ≤ nays v ∧ (nays u = nays v → u = v) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,fun _ => funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨le,eq⟩ := ih (rest u) (rest v) (fun i => sub i.succ)
    have zero := sub 0
    rw [nays,nays]
    have heads : (if u 0 then 0 else 1) ≤ (if v 0 then 0 else 1) := by
      cases a : u 0 <;> cases b : v 0 <;> simp_all
    refine ⟨by omega,?_⟩
    intro size
    have sides := eq (by omega)
    have same : u 0 = v 0 := by
      cases a : u 0 <;> cases b : v 0 <;> first | rfl | simp_all
    calc
      u = join (u 0) (rest u) := (join_parts u).symm
      _ = join (v 0) (rest v) := by rw [same,sides]
      _ = v := join_parts v

def size (y : Votes n) := nays (refusals y)

theorem group_bound (v y : Votes n) (yes : release v y = true) :
    nays v ≤ size y ∧ (nays v = size y → v = refusals y) := by
  exact dominates v (refusals y) fun i h => by simp [refusals,(clears v y).mp yes i h]

theorem too_few (v y : Votes n) (small : size y < nays v) : release v y = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.not_lt_of_ge (group_bound v y h).1 small

theorem double_flip (v : Votes n) : refusals (refusals v) = v := by
  funext i; simp [refusals]

/-- Among the groups of exactly k, the unique Yes profile names the
initial No set, even though every smaller group got the same Hold. -/
theorem equal_size (v u : Votes n) (eq : nays v = nays u) :
    release v (refusals u) = true ↔ v = u := by
  constructor
  · intro h
    have t := group_bound v (refusals u) h
    rw [size,double_flip] at t
    exact t.2 eq
  · rintro rfl; exact own_group _

/- An executable enumerative code. The predicate says which counts are
possible given information already available to the private receiver. -/
abbrev Policy := Nat → Bool
def shift (ok : Policy) : Policy := fun k => ok (k+1)
def count : Nat → Policy → Nat
  | 0, ok => if ok 0 then 1 else 0
  | n+1, ok => count n ok + count n (shift ok)

def exactCount (k : Nat) : Policy := fun j => decide (j=k)
def held : Policy := fun j => decide (0 < j)
def anyCount : Policy := fun _ => true

/-- Pascal's recurrence, including the empty and impossible layers. -/
def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

theorem empty_count (n : Nat) : count n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,show shift (fun _ => false) = (fun _ => false) from rfl,ih]

theorem pascal (n k : Nat) : count n (exactCount k) = choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero =>
      have none : shift (exactCount 0) = fun _ => false := by
        funext j; simp [shift,exactCount]
      rw [count,none,empty_count,ih]
      cases n <;> rfl
    | succ k =>
      have eq : shift (exactCount (k+1)) = exactCount k := by
        funext j; simp [shift,exactCount]
      rw [count,eq,ih,ih,choose,Nat.add_comm]

theorem full_count (n : Nat) : count n anyCount = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : shift anyCount = anyCount := rfl
    rw [count,eq,ih,Nat.pow_succ]; omega

theorem hold_count (n : Nat) : count n held + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : shift held = anyCount := by funext i; simp [shift,held,anyCount]
    rw [count,eq,full_count,Nat.pow_succ]; omega

def pack : {n : Nat} → Policy → Votes n → Nat
  | 0, _, _ => 0
  | n+1, ok, v => if v 0 then pack ok (rest v)
    else count n ok + pack (shift ok) (rest v)

def unpack : (n : Nat) → Policy → Nat → Votes n
  | 0, _, _ => allYes _
  | n+1, ok, j => if j < count n ok then join true (unpack n ok j)
    else join false (unpack n (shift ok) (j-count n ok))

theorem encode (v : Votes n) (ok : Policy) (h : ok (nays v) = true) :
    pack ok v < count n ok ∧ unpack n ok (pack ok v) = v := by
  induction n generalizing ok with
  | zero =>
    change ok 0 = true at h
    exact ⟨by simp [count,h,pack], funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    have split := join_parts v
    rw [nays] at h
    rw [pack,count]
    cases b : v 0 with
    | true =>
      simp only [b, ↓reduceIte, Nat.add_zero] at h split
      obtain ⟨le,eq⟩ := ih (rest v) ok h
      simp only [↓reduceIte]
      refine ⟨by omega,?_⟩
      rw [unpack,ite_eq_left le,eq,split]
    | false =>
      simp only [b,Bool.false_eq_true,↓reduceIte] at h split
      obtain ⟨le,eq⟩ := ih (rest v) (shift ok) h
      simp only [Bool.false_eq_true,↓reduceIte]
      refine ⟨by omega,?_⟩
      rw [unpack,ite_eq_right (by omega),Nat.add_sub_cancel_left,eq,split]

theorem decode (n : Nat) (ok : Policy) (j : Nat) (h : j < count n ok) :
    ok (nays (unpack n ok j)) = true ∧ pack ok (unpack n ok j) = j := by
  induction n generalizing ok j with
  | zero =>
    rw [count] at h
    split at h
    next h0 => exact ⟨h0,show 0 = j by omega⟩
    next => omega
  | succ n ih =>
    have tail (a : Bool) (v : Votes n) : rest (join a v) = v := by
      funext i; simp [rest,join]
    rw [count] at h
    rw [unpack]
    split
    next le =>
      obtain ⟨valid,back⟩ := ih ok j le
      rw [joined,pack,tail]
      simp [join,back,valid]
    next gt =>
      obtain ⟨valid,back⟩ := ih (shift ok) (j-count n ok) (by omega)
      rw [joined,pack,tail]
      simp only [join,Fin.cases_zero,Bool.false_eq_true,↓reduceIte,back]
      exact ⟨valid, by omega⟩

abbrev History (n : Nat) (ok : Policy) := {v : Votes n // ok (nays v) = true}

def atLabel (n : Nat) (ok : Policy) (j : Fin (count n ok)) : History n ok :=
  ⟨unpack n ok j.val,(decode n ok j.val j.isLt).1⟩

theorem label_inj (n : Nat) (ok : Policy) {i j : Fin (count n ok)}
    (h : atLabel n ok i = atLabel n ok j) : i = j := by
  have a := congrArg (fun v : History n ok => pack ok v.val) h
  change pack ok (unpack n ok i.val) = pack ok (unpack n ok j.val) at a
  rw [(decode _ _ _ i.isLt).2,(decode _ _ _ j.isLt).2] at a
  exact Fin.ext a

/-- Exact fixed-length storage for a private receiver that must answer
all possible simultaneous Yes requests. There is no side table. -/
def Fits (n : Nat) (ok : Policy) (m : Nat) : Prop :=
  ∃ (write : History n ok → Fin m) (ask : Fin m → Votes n → Bool),
    ∀ s y, ask (write s) y = release s.val y

theorem exact_price (n : Nat) (ok : Policy) (m : Nat) :
    Fits n ok m ↔ count n ok ≤ m := by
  constructor
  · rintro ⟨write,ask,correct⟩
    have unique (u v : History n ok) (e : write u = write v) : u = v := by
      apply Subtype.ext
      apply distinguish
      · rw [← correct u,e,correct,own_group]
      · rw [← correct v,← e,correct,own_group]
    apply labels (fun i : Fin (count n ok) => write (atLabel n ok i))
    intro i j eq
    exact label_inj _ _ (unique _ _ eq)
  · intro le
    refine ⟨fun u => ⟨pack ok u.val,Nat.lt_of_lt_of_le (encode _ _ u.property).1 le⟩,
      fun j y => release (unpack n ok j.val) y,?_⟩
    intro s y
    exact congrArg (fun v => release v y) (encode _ _ s.property).2

/-- A stronger reader that performs every mixed update, retaining all votes. -/
def Restores (n : Nat) (ok : Policy) (m : Nat) : Prop :=
  ∃ (write : History n ok → Fin m) (read : Fin m → Votes n),
    ∀ s b, revise (read (write s)) b = revise s.val b

theorem mixed_price (n : Nat) (ok : Policy) (m : Nat) :
    Restores n ok m ↔ count n ok ≤ m := by
  constructor
  · rintro ⟨write,read,correct⟩
    apply (exact_price _ _ _).mp
    exact ⟨write,fun j y => release (read j) y,fun s y =>
      congrArg unanimous (correct s (approvals y))⟩
  · intro le
    refine ⟨fun u => ⟨pack ok u.val,Nat.lt_of_lt_of_le (encode _ _ u.property).1 le⟩,
      fun j => unpack n ok j.val,?_⟩
    intro s b
    exact congrArg (fun v => revise v b) (encode _ _ s.property).2

theorem known_price (n k b : Nat) :
    Restores n (exactCount k) (2^b) ↔ choose n k ≤ 2^b := by
  rw [mixed_price,pascal]

theorem hold_price (n b : Nat) :
    Restores n held (2^b) ↔ 2^n ≤ 2^b + 1 := by
  rw [mixed_price,← hold_count n]; omega

theorem held_bits {n : Nat} (many : 2 ≤ n) (b : Nat) :
    Restores n held (2^b) ↔ n ≤ b := by
  rw [hold_price]
  constructor
  · intro le
    apply Nat.le_of_not_gt
    intro h
    have z : 2 ≤ 2^(n-1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ n-1 by omega)
    have lo := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ n-1 by omega)
    have eq : 2^n = 2^(n-1)*2 := by rw [← Nat.pow_succ, show (n-1).succ = n by omega]
    omega
  · intro h
    exact Nat.le_succ_of_le (Nat.pow_le_pow_right (by decide) h)

theorem common_view (g : Gate n) (h : 0 < nays g.choices) :
    publishView g = ⟨g.scope,g.rev,.hold,false⟩ := by
  have f : unanimous g.choices ≠ true := fun yes =>
    Nat.ne_of_gt h ((ready_zero g.choices).mp yes)
  simp [publishView,f]

theorem complete_ballot (v u : Votes n) :
    revise v (fun i => some (u i)) = u := rfl

/-- Count information can be retained without fixing a single count. -/
def through (k : Nat) : Policy := fun j => decide (j ≤ k)
def pending (k : Nat) : Policy := fun j => decide (0 < j ∧ j ≤ k)

theorem add_counts (n : Nat) (x y z : Policy)
    (parts : ∀ j, j ≤ n → (if x j then 1 else 0) + (if y j then 1 else 0) =
      (if z j then 1 else 0)) : count n x + count n y = count n z := by
  induction n generalizing x y z with
  | zero => exact parts 0 (by decide)
  | succ n ih =>
    have l := ih x y z (fun i h => parts i (by omega))
    have r := ih (shift x) (shift y) (shift z) (fun i h => parts (i+1) (by omega))
    rw [count,count,count]
    omega

theorem cumulative (n k : Nat) : count n (pending (k+1)) =
    count n (pending k) + choose n (k+1) := by
  rw [← pascal]
  symm
  apply add_counts
  intro j _
  simp only [pending,exactCount,decide_eq_true_eq]
  repeat' split
  all_goals omega

theorem mirror (n : Nat) (a b : Policy)
    (symm : ∀ j, j ≤ n → a j = b (n-j)) : count n a = count n b := by
  induction n generalizing a b with
  | zero => simp only [count,symm 0 (Nat.le_refl 0)]
  | succ n ih =>
    have l := ih a (shift b) (fun j h => by
      rw [symm j (by omega),shift,show n+1-j = n-j+1 by omega])
    have r := ih (shift a) b (fun j h => by
      rw [shift,symm (j+1) (by omega),show n+1-(j+1) = n-j by omega])
    rw [count,count,l,r,Nat.add_comm]

/-- In an odd-sized room, complementing every bit pairs the lower and
upper halves. Remove Ready and one label remains spare. -/
theorem minority (r : Nat) : count (2*r+1) (pending r) + 1 = 2^(2*r) := by
  let high : Policy := fun j => decide (r < j)
  have halves := mirror (2*r+1) (through r) high (by
    intro j _
    simp [through,high]
    omega)
  have whole := add_counts (2*r+1) (through r) high anyCount (by
    intro j _
    simp only [through,high,anyCount,decide_eq_true_eq,↓reduceIte]
    repeat' split
    all_goals omega)
  have low := add_counts (2*r+1) (pending r) (exactCount 0) (through r) (by
    intro j _
    simp only [pending,through,exactCount,decide_eq_true_eq]
    repeat' split
    all_goals omega)
  have one : count (2*r+1) (exactCount 0) = 1 := by rw [pascal,choose]
  rw [full_count,Nat.pow_succ] at whole
  omega

theorem yes_only (v y : Votes n) :
    nays (revise v (approvals y)) ≤ nays v := by
  apply (dominates _ _ ?_).1
  intro i h
  cases b : y i <;> simp [revise,approvals,b] at h
  exact h

theorem pending_zero (n : Nat) : count n (pending 0) = 0 := by
  have none : pending 0 = fun _ => false := by
    funext j
    simp [pending]
    omega
  rw [none,empty_count]

theorem minority_price (r b : Nat) :
    Restores (2*r+1) (pending r) (2^b) ↔ 2^(2*r) ≤ 2^b + 1 := by
  rw [mixed_price,← minority r]; omega

/-- Once the private state is present, successful simultaneous approvals
can be processed in pieces, provided each piece is properly reauthorized.
This statement concerns the resulting votes, not revision counters. -/
theorem combine (v y z : Votes n) :
    revise (revise v (approvals y)) (approvals z) =
      revise v (approvals (fun i => y i || z i)) := by
  funext i
  cases a : y i <;> cases b : z i <;> simp [revise,approvals,a,b]

/-- At a handoff there is no need to know the identity of a previous No
in order to account for its effect. Replacing every seat *except one*
by authenticated Yes decisions reads exactly that one surviving bit. -/
theorem all_except (v : Votes n) (i : Fin n) :
    release v (onlyNo i) = v i := by
  cases h : v i with
  | true =>
    apply (clears _ _).mpr
    intro j hj
    exact decide_eq_true (show j ≠ i from fun e => by subst j; simp [h] at hj)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro e
    have bad := (clears _ _).mp e i h
    simp [onlyNo] at bad

theorem seventeen_pairs :
    Restores 17 (exactCount 2) (2^8) ∧ ¬ Fits 17 (exactCount 2) (2^7) := by
  rw [known_price,exact_price,pascal]
  decide +kernel

theorem seventeen_eight :
    Restores 17 (exactCount 8) (2^15) ∧ ¬ Fits 17 (exactCount 8) (2^14) := by
  rw [known_price,exact_price,pascal]
  decide +kernel

theorem seventeen_hidden :
    Restores 17 (pending 8) (2^16) ∧ ¬ Restores 17 (pending 8) (2^15) ∧
    Restores 17 held (2^17) ∧ ¬ Restores 17 held (2^16) := by
  rw [minority_price 8,minority_price 8,hold_price,hold_price]
  decide +kernel


/-- The receiver knows only that at least two seats said No. -/
def multiple : Policy := fun j => decide (2 ≤ j)

theorem multiple_count (n : Nat) : count n multiple + n + 1 = 2^n := by
  have one (j : Nat) : choose j 1 = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [choose,ih]
      have z : choose j 0 = 1 := by cases j <;> rfl
      rw [z,Nat.add_comm]
  have part := add_counts n multiple (exactCount 1) held (by
    intro j _
    simp only [multiple,exactCount,held,decide_eq_true_eq]
    repeat' split
    all_goals omega)
  rw [pascal,one] at part
  rw [part,hold_count]

theorem multiple_price (n b : Nat) :
    Restores n multiple (2^b) ↔ 2^n ≤ 2^b + n + 1 := by
  rw [mixed_price,← multiple_count n]; omega

theorem multiple_bits {n : Nat} (enough : 4 ≤ n) (b : Nat) :
    Restores n multiple (2^b) ↔ n ≤ b := by
  have gap (j : Nat) (hj : 3 ≤ j) : j+2 < 2^j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j = 2
      · subst j; decide
      · have last := ih (by omega)
        rw [Nat.pow_succ]
        omega
  rw [multiple_price]
  constructor
  · intro le
    apply Nat.le_of_not_gt
    intro h
    have g := gap (n-1) (by omega)
    have lo := Nat.pow_le_pow_right (show 0 < 2 by decide) (show b ≤ n-1 by omega)
    have eq : 2^n = 2^(n-1)*2 := by rw [← Nat.pow_succ,show (n-1).succ = n by omega]
    omega
  · intro h
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    omega

theorem small_multiple :
    Restores 2 multiple (2^0) ∧ Restores 3 multiple (2^2) ∧ ¬ Fits 3 multiple (2^1) := by
  rw [multiple_price,multiple_price,exact_price]
  decide +kernel

end Chorus
