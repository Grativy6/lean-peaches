import Std

/-!
# The Moving Shadow

One whole-meter ruler, N marks and known uniform motion of 1/N meter per tick.
The physics enters only through this discrete observation law.
The fixed, phase-unknown and adaptive experiments have different sampling rules.
-/

/-!
# How a moving mark identifies itself

At tick zero mark i lies i/N metres from the ruler origin. Each tick advances
it by 1/N of a metre. For N = 16, marks 0 through 15 all read zero at first.
-/

namespace TraceSum

variable {N i t : Nat}

/-- The ruler reports the whole number of metres at tick t. -/
def reading (N i t : Nat) : Nat := (i + t) / N

/-- Record one complete sweep, from tick 0 through tick N − 1. -/
def sweep (N i : Nat) : List Nat := (List.range N).map (reading N i)

/-- Compare two windows of length N by including both endpoints. -/
private theorem slide (f : Nat → Nat) (N : Nat) :
    f 0 + ((List.range N).map (fun t => f t.succ)).sum =
      ((List.range N).map f).sum + f N := by
  calc
    _ = ((List.range (N + 1)).map f).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      rfl
    _ = _ := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]

/-- The entering reading exceeds the outgoing one by exactly one metre. -/
theorem sum_sweep (hN : 0 < N) (i : Nat) : (sweep N i).sum = i := by
  induction i with
  | zero =>
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    simpa only [reading, Nat.zero_add] using Nat.div_eq_of_lt (List.mem_range.mp ht)
  | succ i ih =>
    have step := slide (reading N i) N
    unfold sweep at ih ⊢
    rw [ih] at step
    unfold reading at step ⊢
    rw [Nat.add_div_right _ hN, Nat.add_left_comm i (i / N)] at step
    simpa only [Nat.succ_add, Nat.add_succ] using Nat.add_left_cancel step

/-- Skip tick zero. Take the N − 1 readings at ticks 1 through N − 1. -/
def later (N i : Nat) : List Nat :=
  (List.range (N - 1)).map (fun t => reading N i t.succ)

theorem sum_later (hi : i < N) : (later N i).sum = i := by
  cases N with
  | zero => omega
  | succ n =>
    have full := sum_sweep (Nat.succ_pos n) i
    unfold sweep at full
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map] at full
    have first : reading (n + 1) i 0 = 0 := Nat.div_eq_of_lt hi
    rw [first, Nat.zero_add] at full
    exact full

theorem fifteen_readings (i : Fin 16) :
    (later 16 i.val).length = 15 ∧ (later 16 i.val).sum = i.val :=
  ⟨by simp [later], sum_later i.isLt⟩

/-- Adding the readings recovers the original four-bit word exactly. -/
theorem four_bits (x : BitVec 4) :
    BitVec.ofNat 4 (later 16 x.toNat).sum = x := by
  rw [sum_later (show x.toNat < 16 from x.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- During the sweep, the reading switches from zero to one at tick N − i. -/
theorem threshold (hi : i < N) (ht : t < N) :
    reading N i t = if t < N - i then 0 else 1 := by
  unfold reading
  split
  · exact Nat.div_eq_of_lt (by omega)
  · apply Nat.div_eq_of_lt_le
    · simpa only [Nat.one_mul] using (show N ≤ i + t by omega)
    · rw [Nat.succ_mul, Nat.one_mul]
      omega

/-- The list starts at tick one. If it has no ones, use the next tick. -/
def crossing (xs : List Nat) : Nat := xs.findIdx (· == 1) + 1

theorem crossing_later (hi : i < N) : crossing (later N i) = N - i := by
  unfold crossing later
  rw [List.findIdx_map]
  by_cases h : i = 0
  · have last : ((List.range (N - 1)).findIdx
        ((· == 1) ∘ fun t => reading N i t.succ)) = (List.range (N - 1)).length := by
      apply List.findIdx_eq_length.mpr
      intro t ht
      have hlt := List.mem_range.mp ht
      simp [threshold hi (show t.succ < N by omega), show t.succ < N - i by omega]
    rw [last, List.length_range]
    omega
  · rw [show N - i = (N - i - 1) + 1 by omega]
    apply congrArg Nat.succ
    apply (List.findIdx_eq (by rw [List.length_range]; omega)).mpr
    constructor
    · rw [List.getElem_range]
      simp [threshold hi (show (N - i - 1).succ < N by omega),
        show ¬ (N - i - 1).succ < N - i by omega]
    · intro j hj
      rw [List.getElem_range]
      simp [threshold hi (show j.succ < N by omega), show j.succ < N - i by omega]

theorem decode_crossing (hi : i < N) : N - crossing (later N i) = i := by
  rw [crossing_later hi]
  omega

/-- With an unknown starting offset, marks zero and one can agree forever. -/
theorem unknown_offset (hN : 1 < N) :
    ¬ ∃ decode : (Nat → Nat) → Nat, ∀ i offset : Fin N,
      decode (reading N (i.val + offset.val)) = i.val := by
  rintro ⟨decode, recover⟩
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, hN⟩
  have ha : decode (reading N 1) = 0 := recover a b
  have hb : decode (reading N 1) = 1 := recover b a
  omega

end TraceSum

/-!
# Which fixed schedules recover every mark?

A gap is named by its right endpoint. To tell marks k − 1 and k apart,
some observation must cut gap k. A single threshold can cut only one gap.
-/

namespace TraceLower

variable {N : Nat} {Time Value : Type}

/-- The same list of observation times is used for every mark. -/
def record (read : Time → Fin N → Value) (times : List Time) (i : Fin N) : List Value :=
  times.map fun t => read t i

/-- Time can be continuous. The only hypothesis is that any change between
adjacent marks occurs at the indicated gap. Constant readings are allowed. -/
def OneCut (read : Time → Fin N → Value) (cut : Time → Nat) : Prop :=
  ∀ t (i j : Fin N), i.val + 1 = j.val → cut t ≠ j.val → read t i = read t j

theorem every_gap {read : Time → Fin N → Value} {cut : Time → Nat} {times : List Time}
    (one : OneCut read cut) (inj : Function.Injective (record read times))
    (k : Nat) (hk : 0 < k) (hN : k < N) : k ∈ times.map cut := by
  by_cases hit : k ∈ times.map cut
  · exact hit
  · have same : record read times ⟨k - 1, by omega⟩ = record read times ⟨k, hN⟩ := by
      apply List.map_inj_left.mpr
      intro t ht
      exact one t _ _ (by simp; omega) (fun e => hit (List.mem_map.mpr ⟨t, ht, e⟩))
    have impossible : k - 1 = k := congrArg Fin.val (inj same)
    omega

/-- A fixed list of arbitrary one-cut observations needs at least N − 1 entries. -/
theorem threshold_lower_bound {read : Time → Fin N → Value} {cut : Time → Nat}
    {times : List Time} (one : OneCut read cut)
    (inj : Function.Injective (record read times)) : N - 1 ≤ times.length := by
  have sub : List.range' 1 (N - 1) ⊆ times.map cut := by
    intro k hk
    obtain ⟨lo, hi⟩ := List.mem_range'_1.mp hk
    exact every_gap one inj k lo (by omega)
  simpa using (List.nodup_range' 1).length_le_of_subset sub

/-- The meter reports the whole part of the position (i + t) / N. -/
def meter (t : Nat) (i : Fin N) : Nat := (i.val + t) / N

theorem meter_value (t : Nat) (i : Fin N) :
    meter t i = t / N + if N - t % N ≤ i.val then 1 else 0 := by
  simp only [meter, Nat.add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt,
    Nat.zero_add, Nat.mod_eq_of_lt i.isLt, Nat.sub_le_iff_le_add]

theorem meter_one_cut : OneCut (meter (N := N)) (fun t => N - t % N) := by
  intro t i j adjacent miss
  change N - t % N ≠ j.val at miss
  rw [meter_value, meter_value]
  split <;> split <;> omega

/-- Whole turns add a common baseline. The useful phases are precisely 1 through N − 1. -/
theorem schedule_iff (times : List Nat) :
    Function.Injective (record (meter (N := N)) times) ↔
      ∀ r, 0 < r → r < N → ∃ t ∈ times, t % N = r := by
  constructor
  · intro inj r pos lt
    have hit := every_gap meter_one_cut inj (N - r) (by omega) (by omega)
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hit
    exact ⟨t, ht, by omega⟩
  · intro phases i j eq
    have le (a b : Fin N) (same : record meter times a = record meter times b) :
        a.val ≤ b.val := by
      apply Nat.le_of_not_gt
      intro gt
      obtain ⟨t, ht, phase⟩ := phases (N - a.val) (by omega) (by omega)
      have h : meter t a = meter t b := List.map_inj_left.mp same t ht
      rw [meter_value, meter_value, phase] at h
      split at h <;> split at h <;> omega
    exact Fin.ext (Nat.le_antisymm (le i j eq) (le j i eq.symm))

theorem meter_lower_bound {times : List Nat}
    (inj : Function.Injective (record (meter (N := N)) times)) : N - 1 ≤ times.length :=
  threshold_lower_bound meter_one_cut inj

/-- Sampling once at each nonzero residue attains the bound, including N = 1. -/
theorem sharp (N : Nat) :
    ∃ times : List Nat, times.length = N - 1 ∧
      Function.Injective (record (meter (N := N)) times) := by
  refine ⟨List.range' 1 (N - 1), List.length_range', (schedule_iff _).mpr ?_⟩
  intro r pos lt
  exact ⟨r, List.mem_range'_1.mpr ⟨pos, by omega⟩, Nat.mod_eq_of_lt lt⟩

end TraceLower

/-!
The reference trace removes the unknown starting position. N is the number
of marks per meter and t counts ticks. Each tick moves the elevator by 1/N m.
The starting position is p ticks above zero. Any further common fraction of
one tick leaves the two whole-meter readings unchanged at every integer tick.
-/
namespace TracePhase

def readAt (N p i t : Nat) : Nat := (p + i + t) / N

def viewAt (N p i t : Nat) : Nat × Nat :=
  (readAt N p 0 t, readAt N p i t)

/-- Without a base reference, shifting the start can mimic a different marker.
    The two entire trajectories agree on the tracked marker for every tick. -/
theorem unreferenced (N : Nat) :
    readAt N 1 0 = readAt N 0 1 := by
  rfl

/-- A schedule identifies i even if two competing runs have different starts. -/
def Separates (N : Nat) (times : List Nat) : Prop :=
  ∀ p q i j : Nat, i < N → j < N →
    times.map (viewAt N p i) = times.map (viewAt N q j) → i = j

/-- If t misses phase k, placing the base at N−1−k hides the first gap. -/
theorem missed {N k t : Nat} (hk : k < N) (hN : 1 < N) (ht : t % N ≠ k) :
    viewAt N (N-1-k) 0 t = viewAt N (N-1-k) 1 t := by
  let p := N - 1 - k
  have hp : p < N := by unfold p; omega
  have hp1 : p + 1 ≤ N := by omega
  have rem : t % N < N := Nat.mod_lt _ (by omega)
  suffices h : (p + t) / N = (p + t + 1) / N by
    unfold viewAt readAt
    change (_, (p + 0 + t) / N) = (_, (p + 1 + t) / N)
    rw [Nat.add_zero p, Nat.add_right_comm p 1 t, h]
  have notTop : (p + t) % N ≠ N - 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp]
    by_cases h : p + t % N < N
    · rw [Nat.mod_eq_of_lt h]
      unfold p at *
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      unfold p at *
      omega
  have bound := Nat.mod_lt (p+t) (show 0 < N by omega)
  rw [Nat.add_div (b := 1) (by omega), Nat.div_eq_of_lt hN, Nat.mod_eq_of_lt hN, ite_eq_right (by omega)]
  simp

/-- With unknown phase, a fixed schedule must sample every residue, even zero. -/
theorem every_phase {N : Nat} {times : List Nat} (hN : 1 < N) (h : Separates N times) :
    List.range N ⊆ times.map (· % N) := by
  intro k hk
  have klt := List.mem_range.mp hk
  apply Classical.byContradiction
  intro miss
  have same : times.map (viewAt N (N-1-k) 0) = times.map (viewAt N (N-1-k) 1) := by
    apply List.map_congr_left
    intro t ht
    exact missed klt hN (fun e => miss (List.mem_map.mpr ⟨t, ht, e⟩))
  have bad := h _ _ 0 1 (by omega) hN same
  omega

theorem necessary {N : Nat} {times : List Nat} (hN : 1 < N) (h : Separates N times) :
    N ≤ times.length := by
  simpa using List.nodup_range.length_le_of_subset (every_phase hN h)

end TracePhase

namespace TracePhase

variable {N : Nat}

/-- Even a scrambled sweep retains its sum. -/
theorem scrambled_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y xs => simp only [List.sum_cons]; omega
  | trans _ _ ab bc => exact ab.trans bc

theorem scrambled_recovery (hN : 0 < N) (i : Nat) (ys : List Nat)
    (h : ys.Perm (TraceSum.sweep N i)) : ys.sum = i :=
  (scrambled_sum h).trans (TraceSum.sum_sweep hN i)

/-- Subtract the sum for the base from the sum for the mark. -/
def decode (pairs : List (Nat × Nat)) : Nat :=
  (pairs.map Prod.snd).sum - (pairs.map Prod.fst).sum

theorem paired_recovery (hN : 0 < N) (p i : Nat) :
    decode ((List.range N).map (viewAt N p i)) = i := by
  unfold decode
  rw [List.map_map, List.map_map]
  change (TraceSum.sweep N (p+i)).sum - (TraceSum.sweep N (p+0)).sum = i
  rw [TraceSum.sum_sweep hN, TraceSum.sum_sweep hN]
  omega

theorem sufficient (hN : 0 < N) : Separates N (List.range N) := by
  intro p q i j _ _ same
  rw [← paired_recovery hN p i, ← paired_recovery hN q j, same]

/-- All N phases suffice. Extra readings and whole-meter offsets may be ignored. -/
theorem schedule_iff {times : List Nat} (hN : 1 < N) :
    Separates N times ↔ List.range N ⊆ times.map (· % N) := by
  refine ⟨every_phase hN, ?_⟩
  intro all p q i j hi hj same
  apply sufficient (show 0 < N by omega) p q i j hi hj
  apply List.map_congr_left
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (all ht)
  have split (a k : Nat) :
      readAt N a k s = readAt N a k (s % N) + s / N := by
    unfold readAt
    conv => lhs; rw [← Nat.mod_add_div s N, ← Nat.add_assoc]
    rw [Nat.add_mul_div_left _ _ (by omega)]
  have at_s := List.map_inj_left.mp same s hs
  simp only [viewAt, Prod.mk.injEq, split, Nat.add_right_cancel_iff] at at_s
  exact Prod.ext at_s.1 at_s.2

theorem sharp (hN : 1 < N) :
    Separates N (List.range N) ∧ ∀ times, Separates N times → N ≤ times.length :=
  ⟨sufficient (by omega), fun _ => necessary hN⟩

end TracePhase

/-!
Four adaptive readings identify a fixed mark on a moving grid.
A tick measures an offset of one sixteenth of a lab metre.
-/

namespace TraceAdaptive

def reading (t : Nat) (i : Fin 16) : Nat := (t + i.val) / 16

/-- Even at a very late tick, the whole bin count has only two possibilities. -/
theorem binary (t : Nat) (i : Fin 16) :
    reading t i = t / 16 ∨ reading t i = t / 16 + 1 := by
  unfold reading
  omega

/-- At the tick for a cut, a high reading means the mark is at or above it. -/
theorem threshold (r c : Nat) (hr : 0 < r) (hc : c ≤ 16) (i : Fin 16) :
    r ≤ reading (16 * r - c) i ↔ c ≤ i.val := by
  unfold reading
  omega

/-- Even an arbitrary encoding into three bits must have a collision. -/
theorem three_bits (f : Fin 16 → Fin 8) : ¬ Function.Injective f := by
  intro inj
  have distinct : ((List.finRange 16).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 16).imp inj.ne)
  have sub : (List.finRange 16).map f ⊆ List.finRange 8 :=
    fun a _ => List.mem_finRange a
  have bound : 16 ≤ 8 := by simpa using distinct.length_le_of_subset sub
  exact (by decide : ¬ 16 ≤ 8) bound

/-- The state can include all past readings. A protocol chooses its own next tick
and updates its state using only the previous state and the observed bin. -/
structure Protocol (S : Type) where
  initial : S
  tick : S → Nat
  update : S → Nat → S

namespace Protocol

variable {S : Type} (p : Protocol S)

def run (i : Fin 16) : Nat → S
  | 0 => p.initial
  | n + 1 =>
    let s := run i n
    p.update s (reading (p.tick s) i)

/-- Store just the high or low answer to each query. -/
def code (i : Fin 16) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let t := p.tick (p.run i n)
    2 * code i n + (reading t i - t / 16)

theorem code_lt (i : Fin 16) (n : Nat) : p.code i n < 2 ^ n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have := binary (p.tick (p.run i n)) i
    rw [code, Nat.pow_succ]
    dsimp only
    omega

/-- Equal answer strings force identical states, including all chosen ticks
if the observer saves them. -/
theorem same_state (i j : Fin 16) (n : Nat) :
    p.code i n = p.code j n → p.run i n = p.run j n := by
  induction n with
  | zero =>
    intro _
    rfl
  | succ n ih =>
    intro h
    rw [code, code] at h
    dsimp only at h
    have hi := binary (p.tick (p.run i n)) i
    have hj := binary (p.tick (p.run j n)) j
    have prev : p.code i n = p.code j n := by omega
    have same := ih prev
    rw [same] at h hi
    have eq : reading (p.tick (p.run j n)) i = reading (p.tick (p.run j n)) j := by
      omega
    rw [run, run]
    dsimp only
    rw [same, eq]

/-- At the first differing answer, the larger mark takes the high branch. -/
theorem code_mono (i j : Fin 16) (h : i.val ≤ j.val) (n : Nat) :
    p.code i n ≤ p.code j n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [code, code]
    dsimp only
    by_cases same : p.code i n = p.code j n
    · rw [same, p.same_state i j n same]
      unfold reading
      omega
    · have hi := binary (p.tick (p.run i n)) i
      have hj := binary (p.tick (p.run j n)) j
      omega

variable {n : Nat} (decode : S → Nat) (correct : ∀ i, decode (p.run i n) = i.val)

include correct in
/-- Exact recovery forces distinct increasing codes, one per mark. -/
private theorem gap (a d : Nat) (h : a + d < 16) :
    p.code ⟨a, by omega⟩ n + d ≤ p.code ⟨a+d, h⟩ n := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    let i : Fin 16 := ⟨a+d, by omega⟩
    let j : Fin 16 := ⟨a+d+1, h⟩
    have lt : i.val < j.val := Nat.lt_succ_self _
    have neq : p.code i n ≠ p.code j n := by
      intro eq
      exact Nat.ne_of_lt lt (by rw [← correct i, ← correct j, p.same_state i j n eq])
    have strict := Nat.lt_of_le_of_ne (p.code_mono i j (Nat.le_of_lt lt) n) neq
    exact Nat.lt_of_le_of_lt (ih (by omega)) strict

include correct in
/-- A bound for every deterministic adaptive protocol, even with unrestricted
tick order and arbitrarily much memory. A stopped protocol can keep its state. -/
theorem at_least_four : 4 ≤ n := by
  have span := p.gap decode correct 0 15 (by decide)
  have top := p.code_lt 15 n
  change p.code 0 n + 15 ≤ p.code 15 n at span
  have bound : 2 ^ 4 ≤ 2 ^ n := by omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

variable (exact4 : ∀ i, decode (p.run i 4) = i.val)

include exact4 in
/-- Sixteen distinct four-bit answer strings in increasing order leave no gaps. -/
theorem code_eq (i : Fin 16) : p.code i 4 = i.val := by
  have lo := p.gap decode exact4 0 i.val (by omega)
  have hi := p.gap decode exact4 i.val (15 - i.val) (by omega)
  simp only [Nat.zero_add] at lo
  have end_eq : i.val + (15 - i.val) = 15 := by omega
  simp only [end_eq] at hi
  have top := p.code_lt 15 4
  change p.code 0 4 + i.val ≤ p.code i 4 at lo
  change p.code i 4 + (15 - i.val) ≤ p.code 15 4 at hi
  omega

private theorem drop_bit (i : Fin 16) (k : Nat) :
    p.code i k = p.code i (k+1) / 2 := by
  have := binary (p.tick (p.run i k)) i
  rw [code]
  dsimp only
  omega

include exact4 in
theorem prefix_eq (i : Fin 16) (k : Nat) (hk : k ≤ 4) :
    p.code i k = i.val / 2 ^ (4 - k) := by
  have a := p.drop_bit i 0
  have b := p.drop_bit i 1
  have c := p.drop_bit i 2
  have d := p.drop_bit i 3
  have e := p.code_eq decode exact4 i
  simp only [Nat.reduceAdd] at a b c d
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceSub, Nat.reducePow, Nat.div_one] <;> omega

/-- Adjacent candidates can separate only at the bin boundary between them. -/
private theorem forced_tick (i j : Fin 16) (k : Nat)
    (adj : i.val + 1 = j.val) (left : p.code i k = p.code 15 k)
    (right : p.code j k = p.code 15 k)
    (split : p.code i (k+1) ≠ p.code j (k+1)) :
    p.tick (p.run 15 k) % 16 = 15 - i.val := by
  have diff : reading (p.tick (p.run 15 k)) i ≠ reading (p.tick (p.run 15 k)) j := by
    intro h
    apply split
    rw [code, code]
    dsimp only
    rw [left, right, p.same_state i 15 k left, p.same_state j 15 k right, h]
  unfold reading at diff
  omega

include exact4 in
/-- With four readings, the path of mark 15 must test cuts 8, 12, 14 and 15.
The earliest possible ticks on that path are 8, 20, 34 and 49. -/
theorem time_lower_bound
    (ordered : ∀ k, k < 3 → p.tick (p.run 15 k) ≤ p.tick (p.run 15 (k+1))) :
    49 ≤ p.tick (p.run 15 3) := by
  have splits (i j : Fin 16) (k : Nat)
      (h : k < 4 ∧ i.val + 1 = j.val ∧
        i.val / 2 ^ (4 - k) = 15 / 2 ^ (4 - k) ∧
        j.val / 2 ^ (4 - k) = 15 / 2 ^ (4 - k) ∧
        i.val / 2 ^ (4 - (k + 1)) ≠ j.val / 2 ^ (4 - (k + 1))) :
      p.tick (p.run 15 k) % 16 = 15 - i.val := by
    obtain ⟨hk, adj, left, right, split⟩ := h
    apply p.forced_tick i j k adj
    · rw [p.prefix_eq decode exact4 i k (by omega), p.prefix_eq decode exact4 15 k (by omega)]
      exact left
    · rw [p.prefix_eq decode exact4 j k (by omega), p.prefix_eq decode exact4 15 k (by omega)]
      exact right
    · rw [p.prefix_eq decode exact4 i _ hk, p.prefix_eq decode exact4 j _ hk]
      exact split
  have a : p.tick (p.run 15 0) % 16 = 8 := splits 7 8 0 (by decide)
  have b : p.tick (p.run 15 1) % 16 = 4 := splits 11 12 1 (by decide)
  have c : p.tick (p.run 15 2) % 16 = 2 := splits 13 14 2 (by decide)
  have d : p.tick (p.run 15 3) % 16 = 1 := splits 14 15 3 (by decide)
  have ab := ordered 0 (by decide)
  have bc := ordered 1 (by decide)
  have cd := ordered 2 (by decide)
  simp only [Nat.reduceAdd] at ab bc cd
  omega

end Protocol

/-- The next cut is the midpoint of the remaining interval. -/
structure Search where
  round : Nat
  lastCut : Nat
  lo : Nat
  half : Nat

def Search.cut (s : Search) : Nat := s.lo + s.half

inductive Schedule where
  | onePerRound
  | earliest

/-- The earliest schedule stays in the current round if the next cut is smaller. -/
def nextRound (mode : Schedule) (s : Search) : Nat :=
  match mode with
  | .onePerRound => s.round + 1
  | .earliest => if s.cut < s.lastCut then s.round else s.round + 1

def search (mode : Schedule) : Protocol Search where
  initial := ⟨0, 0, 0, 8⟩
  tick s := 16 * nextRound mode s - s.cut
  update s bin :=
    let r := nextRound mode s
    ⟨r, s.cut, if r ≤ bin then s.cut else s.lo, s.half / 2⟩

/-- The first tick is positive and the fourth tick is at most the stated limit. -/
def ordered (mode : Schedule) (i : Fin 16) (limit : Nat) : Prop :=
  let p := search mode
  let t := fun n => p.tick (p.run i n)
  0 < t 0 ∧ t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3 ∧ t 3 ≤ limit

instance (mode : Schedule) (i : Fin 16) (limit : Nat) : Decidable (ordered mode i limit) := by
  unfold ordered
  infer_instance

theorem simple_correct : ∀ i : Fin 16,
    ((search .onePerRound).run i 4).lo = i.val ∧ ordered .onePerRound i 63 := by
  decide

theorem earliest_correct : ∀ i : Fin 16,
    ((search .earliest).run i 4).lo = i.val ∧ ordered .earliest i 49 := by
  decide

theorem worst_case :
    (search .earliest).tick ((search .earliest).run 15 3) = 49 := by decide

end TraceAdaptive
