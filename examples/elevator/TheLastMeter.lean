import Std

/-!
The decoder sees the output of a known map and one extra label.
Labels may be reused across outputs. Recovery must be exact for every input.
-/

namespace MapLabels

universe u v w

variable {X : Type u} {Y : Type v}

abbrev Fiber (f : X → Y) (y : Y) := {x : X // f x = y}

def FitsIn (A : Type u) (B : Type v) : Prop :=
  ∃ e : A → B, Function.Injective e

/-- Unused pairs can decode to none, even when X is empty. -/
def Recoverable (f : X → Y) (Label : Type w) : Prop :=
  ∃ encode : X → Label, ∃ decode : Y → Label → Option X,
    ∀ x, decode (f x) (encode x) = some x

/-- Only inputs with the same output need distinct labels. -/
theorem recoverable_iff (f : X → Y) (Label : Type w) :
    Recoverable f Label ↔ ∀ y, FitsIn (Fiber f y) Label := by
  constructor
  · rintro ⟨encode, decode, recover⟩ y
    refine ⟨fun a => encode a.val, ?_⟩
    intro a b h
    change encode a.val = encode b.val at h
    apply Subtype.ext
    apply Option.some.inj
    rw [← recover a.val, ← recover b.val, a.property, b.property, h]
  · classical
    intro fits
    unfold FitsIn at fits
    obtain ⟨code, injective⟩ := Classical.axiomOfChoice fits
    let decode (y : Y) (l : Label) : Option X :=
      if h : ∃ a : Fiber f y, code y a = l then some (Classical.choose h).val
      else none
    refine ⟨fun x => code (f x) ⟨x, rfl⟩, decode, ?_⟩
    intro x
    have hit : ∃ a : Fiber f (f x), code (f x) a = code (f x) ⟨x, rfl⟩ :=
      ⟨⟨x, rfl⟩, rfl⟩
    unfold decode
    rw [dite_eq_left hit, injective (f x) (Classical.choose_spec hit)]

/-- An injective map requires zero extra bits, even on an infinite domain. -/
theorem zero_bits_iff (f : X → Y) :
    Recoverable f (BitVec 0) ↔ Function.Injective f := by
  constructor
  · rintro ⟨encode, decode, recover⟩ a b h
    have same : encode a = encode b := BitVec.eq_of_zero_length rfl
    apply Option.some.inj
    rw [← recover a, ← recover b, h, same]
  · intro inj
    apply (recoverable_iff f _).mpr
    intro y
    exact ⟨fun _ => 0, fun a b _ => Subtype.ext (inj (a.property.trans b.property.symm))⟩

/-- A constant output leaves the entire input to be recorded. -/
theorem constant_iff (X : Type u) (y : Y) (Label : Type w) :
    Recoverable (fun _ : X => y) Label ↔ FitsIn X Label := by
  rw [recoverable_iff]
  constructor
  · intro fits
    obtain ⟨code, inj⟩ := fits y
    exact ⟨fun x => code ⟨x, rfl⟩, fun _ _ h => Subtype.mk.inj (inj h)⟩
  · rintro ⟨code, inj⟩ _
    exact ⟨fun a => code a.val, fun _ _ h => Subtype.ext (inj h)⟩

/-- A numbering and its inverse witness the exact size, including zero. -/
def HasSize (A : Type u) (n : Nat) : Prop :=
  ∃ rank : A → Fin n, ∃ unrank : Fin n → A,
    Function.LeftInverse unrank rank ∧ Function.LeftInverse rank unrank

private theorem fin_bound {m n : Nat} {e : Fin m → Fin n}
    (inj : Function.Injective e) : m ≤ n := by
  have distinct : ((List.finRange m).map e).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange m).imp inj.ne)
  have sub : (List.finRange m).map e ⊆ List.finRange n :=
    fun a _ => List.mem_finRange a
  simpa using distinct.length_le_of_subset sub

theorem fitsIn_iff_le {A : Type u} {B : Type v} {m n : Nat}
    (ha : HasSize A m) (hb : HasSize B n) : FitsIn A B ↔ m ≤ n := by
  obtain ⟨rankA, unrankA, leftA, rightA⟩ := ha
  obtain ⟨rankB, unrankB, leftB, rightB⟩ := hb
  constructor
  · rintro ⟨_, inj⟩
    exact fin_bound (leftB.injective.comp (inj.comp rightA.injective))
  · intro h
    have castInj : Function.Injective (Fin.castLE h) :=
      fun _ _ eq => Fin.ext (congrArg (fun i : Fin n => i.val) eq)
    exact ⟨_, rightB.injective.comp (castInj.comp leftA.injective)⟩

/-- Fixed width, worst case. The output type need not be finite. -/
theorem fixed_bits_iff (f : X → Y) (size : Y → Nat)
    (count : ∀ y, HasSize (Fiber f y) (size y)) (b : Nat) :
    Recoverable f (BitVec b) ↔ ∀ y, size y ≤ 2 ^ b := by
  have bits : HasSize (BitVec b) (2 ^ b) :=
    ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
  rw [recoverable_iff]
  exact forall_congr' fun y => fitsIn_iff_le (count y) bits

/-- Multiplying by zero requires an extra channel that carries the full integer. -/
theorem multiply_zero_iff (Label : Type w) :
    Recoverable (fun i : Int => i * 0) Label ↔ FitsIn Int Label := by
  simpa only [Int.mul_zero] using constant_iff Int (0 : Int) Label

/-- Every fixed number of bits fails for the unbounded integer domain. -/
theorem multiply_zero_no_fixed_bits (b : Nat) :
    ¬ Recoverable (fun i : Int => i * 0) (BitVec b) := by
  intro h
  obtain ⟨e, inj⟩ := (multiply_zero_iff _).mp h
  let enc : Fin (2 ^ b + 1) → Fin (2 ^ b) := fun i => (e (Int.ofNat i.val)).toFin
  have unique : Function.Injective enc := by
    intro i j eq
    have same : e (Int.ofNat i.val) = e (Int.ofNat j.val) := by
      simpa [enc] using congrArg BitVec.ofFin eq
    apply Fin.ext
    exact Int.ofNat.inj (inj same)
  exact Nat.not_succ_le_self _ (fin_bound unique)

end MapLabels


/-!
# Extra labels for the aligned elevator grid

There are N floor marks numbered from 0 to N − 1, one metre apart at rest.
For a positive integer Lorentz factor g, take their simultaneous lab positions
to be i / g metres. The lab reports the index of a half-open one-metre bin,
with its origin at mark 0. This file proves the coding result for that model.
-/

namespace ElevatorBits

variable {N g K b : Nat}

/-- Natural division implements the lab's bin reading. -/
def reading (g : Nat) (i : Fin N) : Nat := i.val / g

/-- A single decoder recovers every mark from its reading and one of K labels. -/
def CanDecode (N g K : Nat) : Prop :=
  ∃ (label : Fin N → Fin K) (decode : Nat → Fin K → Nat),
    ∀ i, decode (reading g i) (label i) = i.val

private theorem count_labels {m : Nat} (f : Fin m → Fin K) (hf : Function.Injective f) :
    m ≤ K := by
  have unique : (List.ofFn f).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj e
    rw [List.getElem_ofFn, List.getElem_ofFn] at e
    exact congrArg Fin.val (hf e)
  have subset : List.ofFn f ⊆ List.finRange K := fun x _ => List.mem_finRange x
  simpa using unique.length_le_of_subset subset

/-- The first min N g marks all read zero, so their labels must be distinct. -/
theorem necessary (h : CanDecode N g K) : min N g ≤ K := by
  obtain ⟨label, decode, recover⟩ := h
  let mark : Fin (min N g) → Fin N := Fin.castLE (Nat.min_le_left N g)
  have zero (i : Fin (min N g)) : reading g (mark i) = 0 :=
    Nat.div_eq_of_lt (Nat.lt_min.mp i.isLt).2
  apply count_labels (fun i => label (mark i))
  intro i j e
  apply Fin.ext
  change (mark i).val = (mark j).val
  rw [← recover, ← recover, zero, zero]
  exact congrArg (decode 0) e

/-- The remainder fits in K labels even when the whole elevator fits in one bin. -/
def remainderLabel (hg : 0 < g) (hK : min N g ≤ K) (i : Fin N) : Fin K :=
  ⟨i.val % g, Nat.lt_of_lt_of_le (Nat.lt_min.mpr
    ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.isLt, Nat.mod_lt _ hg⟩) hK⟩

def reconstruct (g q : Nat) (r : Fin K) : Nat := g * q + r.val

theorem round_trip (hg : 0 < g) (hK : min N g ≤ K) (i : Fin N) :
    reconstruct g (reading g i) (remainderLabel hg hK i) = i.val :=
  Nat.div_add_mod i.val g

/-- The minimum alphabet size is exactly min N g. -/
theorem labels_iff (hg : 0 < g) : CanDecode N g K ↔ min N g ≤ K :=
  ⟨necessary, fun hK => ⟨remainderLabel hg hK, reconstruct g, round_trip hg hK⟩⟩

/-- A fixed-width b-bit field has 2^b possible values. -/
theorem bits_iff (hg : 0 < g) : CanDecode N g (2 ^ b) ↔ min N g ≤ 2 ^ b :=
  labels_iff hg

/-- Ceiling of log base two, extended to give zero bits for an empty elevator. -/
def minBits (N g : Nat) : Nat :=
  if min N g ≤ 1 then 0 else (min N g - 1).log2 + 1

theorem minBits_iff (hg : 0 < g) : CanDecode N g (2 ^ b) ↔ minBits N g ≤ b := by
  rw [bits_iff hg]
  unfold minBits
  split
  · have : 0 < 2 ^ b := Nat.pow_pos (by decide)
    omega
  · rw [Nat.succ_le_iff, Nat.log2_lt (by omega)]
    omega

/-- A power-of-two factor costs exactly its exponent in bits, up to saturation. -/
theorem powers_of_two (n k : Nat) : minBits (2 ^ n) (2 ^ k) = min n k := by
  have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have le_iff (b : Nat) : minBits (2 ^ n) (2 ^ k) ≤ b ↔ min n k ≤ b := by
    rw [← minBits_iff pos, bits_iff pos]
    have split_min (i j l : Nat) : min i j ≤ l ↔ i ≤ l ∨ j ≤ l := by omega
    simp only [split_min, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  exact Nat.le_antisymm ((le_iff _).mpr (Nat.le_refl _)) ((le_iff _).mp (Nat.le_refl _))

example : CanDecode 16 8 (2 ^ 3) := (bits_iff (by decide)).mpr (by decide)
example : ¬ CanDecode 16 8 (2 ^ 2) := by
  rw [bits_iff (by decide)]
  decide
example : minBits 16 16 = 4 := by decide
example : minBits 16 32 = 4 := by decide
example : minBits 16 1 = 0 := by decide

end ElevatorBits
