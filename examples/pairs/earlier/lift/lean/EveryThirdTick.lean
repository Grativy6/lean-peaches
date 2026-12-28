import Std

/-!
# Every third tick
A whole-meter ruler, N equally spaced markers and a clock. Marker i begins
at i/N meters. Each tick adds 1/N meter. At k = 0, 1, ... we sample at s*k.
For the main result start at EveryThirdTick.StrideStory.full_iff.
EveryThirdTick.StrideStory.forever_iff covers noncoprime strides. The last section
allows several observers starting on different ticks.
All observation laws below are discrete and exact.
-/

-- The outer namespace keeps the reused sweep lemmas independent when all
-- three standalone studies are imported together.
namespace EveryThirdTick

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

end TraceSum

/-!
Sampling at times 0, s, 2s, ... on a dial of N ticks visits exactly the
multiples of d = gcd(s, N). Each occurs once in the first m = N / d samples.
This includes a stationary dial (s = 0), for which m = 1.
-/
namespace StrideOrbit

variable {N s : Nat}

theorem gcd_pos (hN : 0 < N) : 0 < Nat.gcd s N :=
  Nat.gcd_pos_of_pos_right s hN

theorem period_pos (hN : 0 < N) : 0 < N / Nat.gcd s N :=
  Nat.div_gcd_pos_of_pos_right s hN

theorem gcd_mul_period (N s : Nat) : Nat.gcd s N * (N / Nat.gcd s N) = N :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right s N)

/-- A return to phase zero occurs exactly at multiples of the period. -/
theorem period_dvd_iff (hN : 0 < N) (k : Nat) :
    N / Nat.gcd s N ∣ k ↔ N ∣ s * k := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right s N) (gcd_pos hN),
    Nat.gcd_comm s N, Nat.dvd_gcd_mul_iff_dvd_mul]

theorem periodic (hN : 0 < N) (k : Nat) :
    (s * (k + N / Nat.gcd s N)) % N = (s * k) % N := by
  obtain ⟨q, hq⟩ := (period_dvd_iff (s := s) hN _).mp (Nat.dvd_refl _)
  rw [Nat.mul_add, hq, Nat.add_mul_mod_self_left]

/-- Equal phases force the gap between the sample indices to be a whole
    number of periods. Truncated subtraction also covers i < j. -/
theorem period_dvd_sub (hN : 0 < N) {i j : Nat}
    (h : (s * i) % N = (s * j) % N) : N / Nat.gcd s N ∣ i - j := by
  rw [period_dvd_iff hN, Nat.mul_sub]
  have hd := Nat.dvd_sub (Nat.dvd_sub_mod (n := N) (s * i)) (Nat.dvd_sub_mod (s * j))
  rw [h, Nat.sub_sub_sub_cancel_right (Nat.mod_le _ _)] at hd
  exact hd

theorem orbit_injective (hN : 0 < N) {i j : Nat}
    (hi : i < N / Nat.gcd s N) (hj : j < N / Nat.gcd s N)
    (h : (s * i) % N = (s * j) % N) : i = j := by
  apply Nat.le_antisymm
  · exact Nat.sub_eq_zero_iff_le.mp
      (Nat.eq_zero_of_dvd_of_lt (period_dvd_sub hN h) (Nat.sub_lt_of_lt hi))
  · exact Nat.sub_eq_zero_iff_le.mp
      (Nat.eq_zero_of_dvd_of_lt (period_dvd_sub hN h.symm) (Nat.sub_lt_of_lt hj))

theorem orbit_nodup (hN : 0 < N) :
    ((List.range (N / Nat.gcd s N)).map (fun k => (s * k) % N)).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj h
  simp only [List.getElem_map, List.getElem_range] at h
  simp only [List.length_map, List.length_range] at hi hj
  exact orbit_injective hN hi hj h

/-- An injective list that fits inside another list of the same length
    already exhausts it. -/
private theorem perm_of_subset {xs ys : List Nat} (hx : xs.Nodup)
    (sub : xs ⊆ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => exact List.nil_perm.mpr (List.eq_nil_of_length_eq_zero len.symm)
  | cons x xs ih =>
    have ⟨hy, hsub⟩ := List.cons_subset.mp sub
    have ⟨hn, hxs⟩ := List.nodup_cons.mp hx
    refine List.cons_perm_iff_perm_erase.mpr ⟨hy, ih hxs ?_ ?_⟩
    · intro a ha
      exact (List.mem_erase_of_ne (show a ≠ x from fun he => hn (he ▸ ha))).mpr (hsub ha)
    · rw [List.length_erase_of_mem hy, ← len, List.length_cons, Nat.add_sub_cancel]

/-- One complete period in time order is a permutation of the evenly
    spaced phases in increasing order. -/
theorem orbit_perm (hN : 0 < N) :
    ((List.range (N / Nat.gcd s N)).map (fun k => (s * k) % N)).Perm
      ((List.range (N / Nat.gcd s N)).map (fun j => Nat.gcd s N * j)) := by
  refine perm_of_subset (orbit_nodup hN) ?_ (by simp)
  intro r hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  have hd : Nat.gcd s N ∣ (s * k) % N :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_right s N)).mpr
      (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left s N) k)
  refine List.mem_map.mpr ⟨(s * k) % N / Nat.gcd s N, List.mem_range.mpr ?_,
    Nat.mul_div_cancel' hd⟩
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.gcd s N)
  rw [Nat.mul_div_cancel' hd, gcd_mul_period]
  exact Nat.mod_lt _ hN

end StrideOrbit

namespace StrideDecoder

variable {N s i j : Nat}

/-- Whole metres reported after k strides of s grid units. -/
def reading (N s i k : Nat) : Nat := (i + s * k) / N

/-- Subtract the known whole metres travelled at each tick of one orbit. -/
def decode (N s i : Nat) : Nat :=
  ((List.range (N / Nat.gcd s N)).map (fun k => reading N s i k - s * k / N)).sum

/-- Only the fractional part of the motion contributes to the corrected reading. -/
private theorem corrected (hN : 0 < N) (i t : Nat) :
    (i + t) / N - t / N = (i + t % N) / N := by
  have h : (i + t) / N = (i + t % N) / N + t / N := by
    rw [← Nat.add_mul_div_left _ _ hN, Nat.add_assoc, Nat.mod_add_div]
  rw [h, Nat.add_sub_cancel]

/-- Measure in blocks of gcd(s,N) grid units. -/
private theorem by_block (hN : 0 < N) (s i t : Nat) :
    (i + Nat.gcd s N * t) / N = (i / Nat.gcd s N + t) / (N / Nat.gcd s N) := by
  rw [← Nat.add_mul_div_left i t (Nat.gcd_pos_of_pos_right s hN),
      Nat.div_div_eq_div_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right s N)]

/-- One orbit, sorted by phase, is an ordinary sweep on the coarser grid. -/
theorem decode_eq (hN : 0 < N) (s i : Nat) : decode N s i = i / Nat.gcd s N := by
  have hp := ((StrideOrbit.orbit_perm (s := s) hN).map (fun r => (i + r) / N)).sum_nat
  simp only [List.map_map, Function.comp_def, by_block hN] at hp
  have hlen := Nat.div_pos (Nat.gcd_le_right s hN) (Nat.gcd_pos_of_pos_right s hN)
  unfold decode reading
  simp only [corrected hN]
  exact hp.trans (TraceSum.sum_sweep hlen (i / Nat.gcd s N))

/-- No future tick can distinguish two marks in the same block. -/
theorem reading_eq_of_div_eq (hN : 0 < N) (h : i / Nat.gcd s N = j / Nat.gcd s N)
    (k : Nat) : reading N s i k = reading N s j k := by
  obtain ⟨t, ht⟩ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left s N) k
  unfold reading
  rw [ht, by_block hN, by_block hN, h]

end StrideDecoder

namespace StrideStory

open StrideDecoder
variable {N s i j : Nat}

/-- One observation at each reachable phase, including time zero. -/
def tape (N s i : Nat) : List Nat :=
  (List.range (N / Nat.gcd s N)).map (reading N s i)

/-- A deliberately simple decoder. Discard the sampling order, then subtract
    the sum predicted for the base from the sum observed for the marker. -/
def unpack (N s : Nat) (xs : List Nat) := xs.sum - (tape N s 0).sum

private theorem separate (N : Nat) (samples : List Nat) (s i : Nat) :
    (samples.map (reading N s i)).sum =
      (samples.map (reading N s 0)).sum +
      (samples.map (fun k => reading N s i k - s*k/N)).sum := by
  induction samples with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have bound : s*k/N ≤ reading N s i k :=
      Nat.div_le_div_right (Nat.le_add_left _ _)
    have hbase : reading N s 0 k = s*k/N := by simp [reading]
    omega

theorem raw_sum (hN : 0 < N) (s i : Nat) :
    (tape N s i).sum = (tape N s 0).sum + i / Nat.gcd s N := by
  rw [← decode_eq hN s i]
  exact separate N _ s i

theorem scrambled (hN : 0 < N) (s i : Nat) {xs : List Nat}
    (perm : xs.Perm (tape N s i)) : unpack N s xs = i / Nat.gcd s N := by
  unfold unpack
  rw [perm.sum_nat, raw_sum hN s i, Nat.add_sub_cancel_left]

/-- This exactly classifies the traces, including every future observation. -/
theorem forever_iff (hN : 0 < N) (s i j : Nat) :
    reading N s i = reading N s j ↔ i / Nat.gcd s N = j / Nat.gcd s N := by
  constructor
  · intro e
    rw [← decode_eq hN s i, ← decode_eq hN s j]
    unfold decode
    rw [e]
  · intro e
    exact funext (reading_eq_of_div_eq hN e)

theorem one_orbit_iff (hN : 0 < N) (s i j : Nat) :
    tape N s i = tape N s j ↔ i / Nat.gcd s N = j / Nat.gcd s N := by
  constructor
  · intro eq
    have h := congrArg List.sum eq
    rw [raw_sum hN s i, raw_sum hN s j] at h
    exact Nat.add_left_cancel h
  · intro eq
    unfold tape
    rw [(forever_iff hN s i j).mpr eq]

/-- On the physical set of N markers, a single aligned stride recovers
    every identity exactly when the stride and number of phases are coprime. -/
theorem full_iff (hN : 0 < N) (s : Nat) :
    Function.Injective (fun i : Fin N => tape N s i.val) ↔ Nat.gcd s N = 1 := by
  constructor
  · intro inj
    have pos := Nat.gcd_pos_of_pos_right s hN
    have bound := Nat.gcd_le_right s hN
    by_cases large : 1 < Nat.gcd s N
    · have hn : 1 < N := by omega
      let a : Fin N := ⟨0,hN⟩
      let b : Fin N := ⟨1,hn⟩
      have h : a = b := inj ((one_orbit_iff hN s 0 1).mpr
        ((Nat.div_eq_of_lt pos).trans (Nat.div_eq_of_lt large).symm))
      have e : (0 : Nat) = 1 := congrArg Fin.val h
      omega
    · omega
  · intro coprime a b obs
    have eq := (one_orbit_iff hN s a.val b.val).mp obs
    exact Fin.ext (by simpa [coprime] using eq)

/-- Each block loses exactly the position inside that block.
    Retain that digit and the decoder recovers any natural input. -/
theorem repair (hN : 0 < N) (s i : Nat) :
    Nat.gcd s N * unpack N s (tape N s i) + i % Nat.gcd s N = i := by
  rw [scrambled hN s i (List.Perm.refl _), Nat.div_add_mod]

theorem every_third_tick (i : Nat) : (tape 16 3 i).sum = 15 + i := by
  have base : (tape 16 3 0).sum = 15 := by decide
  rw [raw_sum (by decide), base, show Nat.gcd 3 16 = 1 by decide, Nat.div_one]

example : (tape 16 3 11).sum = 26 := by decide
example : reading 16 4 8 = reading 16 4 11 :=
  (forever_iff (by decide) 4 8 11).mpr (by decide)

end StrideStory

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

end TraceLower

namespace StrideRescue

variable {N s : Nat}

/-- Take one complete period from each starting time. -/
def times (N s : Nat) (starts : List Nat) : List Nat :=
  starts.flatMap fun a => (List.range (N / Nat.gcd s N)).map fun k => a + s * k

/-- A run from a visits precisely the phases congruent to a modulo gcd(s,N). -/
theorem hits_iff (starts : List Nat) {r : Nat} (hr : r < N) :
    (∃ t ∈ times N s starts, t % N = r) ↔
      ∃ a ∈ starts, a % Nat.gcd s N = r % Nat.gcd s N := by
  let d := Nat.gcd s N
  have hd : d ∣ N := Nat.gcd_dvd_right s N
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨a, ha, hk⟩ := List.mem_flatMap.mp ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hk
    refine ⟨a, ha, ?_⟩
    rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left s N) k),
      Nat.add_zero, Nat.mod_mod]
  · rintro ⟨a, ha, he⟩
    change a % d = r % d at he
    have hN := Nat.zero_lt_of_lt hr
    -- Move forward by the difference of the two phases, allowing one wrap.
    let b := r + N - a % N
    have shift : a % N + b = r + N :=
      Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt a hN)) (Nat.le_add_left N r))
    have hb : d ∣ b := by
      have eq : (r + N) % d = a % N % d := by
        rw [Nat.mod_mod_of_dvd _ hd, he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd,
          Nat.add_zero, Nat.mod_mod]
      have diff := Nat.dvd_sub (Nat.dvd_sub_mod (n := d) (r + N)) (Nat.dvd_sub_mod (a % N))
      rw [eq, Nat.sub_sub_sub_cancel_right (Nat.mod_le _ _)] at diff
      exact diff
    have hit := (StrideOrbit.orbit_perm (s := s) hN).mem_iff.mpr
      (List.mem_map.mpr ⟨b % N / d,
        List.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hd (Nat.mod_lt b hN)),
        Nat.mul_div_cancel' ((Nat.dvd_mod_iff hd).mpr hb)⟩)
    obtain ⟨k, hk, hkr⟩ := List.mem_map.mp hit
    refine ⟨a + s * k, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨k, hk, rfl⟩⟩, ?_⟩
    rw [← Nat.add_mod_mod, hkr, Nat.add_mod_mod, ← Nat.mod_add_mod, shift,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Exactly the starting classes containing a nonzero phase are required. -/
theorem schedule_iff (N s : Nat) (starts : List Nat) :
    Function.Injective (TraceLower.record (TraceLower.meter (N := N)) (times N s starts)) ↔
      ∀ r, 0 < r → r < N → ∃ a ∈ starts, a % Nat.gcd s N = r % Nat.gcd s N := by
  rw [TraceLower.schedule_iff]
  exact ⟨fun h r pos lt => (hits_iff starts lt).mp (h r pos lt),
         fun h r pos lt => (hits_iff starts lt).mpr (h r pos lt)⟩

/-- For a proper divisor d, even class zero is needed since it contains phase d. -/
theorem all_classes_iff (starts : List Nat) (hd : Nat.gcd s N < N) :
    Function.Injective (TraceLower.record (TraceLower.meter (N := N)) (times N s starts)) ↔
      List.range (Nat.gcd s N) ⊆ starts.map (· % Nat.gcd s N) := by
  have pos := Nat.gcd_pos_of_pos_right s (Nat.zero_lt_of_lt hd)
  rw [schedule_iff]
  constructor
  · intro h r hr
    have lt := List.mem_range.mp hr
    apply List.mem_map.mpr
    by_cases zero : r = 0
    · simpa [zero] using h _ pos hd
    · simpa [Nat.mod_eq_of_lt lt] using h r (by omega) (Nat.lt_trans lt hd)
  · intro h r _ _
    exact List.mem_map.mp (h (List.mem_range.mpr (Nat.mod_lt r pos)))

example : Function.Injective (TraceLower.record (TraceLower.meter (N := 16))
    (times 16 4 [0, 1, 2, 3])) := by
  apply (all_classes_iff _ (by decide)).mpr
  decide

end StrideRescue

end EveryThirdTick
