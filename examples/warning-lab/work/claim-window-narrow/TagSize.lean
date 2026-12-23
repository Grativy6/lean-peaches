import PriceTag
import DoubleLog

namespace Window.Narrow
open Window.K Window.Warning

-- Rows queried beyond the reporting interval still have short addresses.
def addressBits (k d : ℕ) := d+k
def lastZero (k d : ℕ) := addressBits k d * k
def tagBits (k d : ℕ) := Window.K.width (lastZero k d+1)+1

theorem address {k : ℕ} (hk : 0<k) (d n : ℕ) (mem : n∈ledger k d) :
    n<2^addressBits k d := by
  rw [addressBits,pow_add]
  exact (limited hk d n mem).trans_le
    (Nat.mul_le_mul_left _ (show k+1≤2^k from Nat.lt_two_pow_self))

theorem count_size {k : ℕ} (hk : 0<k) (d n : ℕ) (mem : n∈ledger k d) :
    ways n k ≤ 2^lastZero k d := by
  rw [lastZero,pow_mul]
  exact (Window.Difference.cost_upper n k).trans
    (Nat.pow_le_pow_left (address hk d n mem) _)

theorem zero_size {k : ℕ} (hk : 0<k) (d n : ℕ) (mem : n∈ledger k d) :
    zeros k n ≤ lastZero k d :=
  (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_of_dvd (positive _ _) (depth k n).1).trans (count_size hk d n mem))

def pack (t : Tag) : ℕ := 2*t.1 + t.2.toNat
def unpack (x : ℕ) : Tag := (x/2, x%2==1)

theorem decode (t : Tag) : unpack (pack t)=t := by
  rcases t with ⟨n,_|_⟩ <;> simp [unpack,pack]
  omega

theorem tag_size {k : ℕ} (hk : 0<k) (d n : ℕ) (mem : n∈ledger k d) :
    pack (sample k n) < 2^tagBits k d := by
  have l := zero_size hk d n mem
  have p := (Window.K.width_iff (lastZero k d+1) _).mp (le_refl _)
  rw [pack,sample_low,tagBits,pow_succ]
  cases (sample k n).2 <;> simp [Bool.toNat] <;> omega

-- A fixed-width channel for replies. Read the encoded number modulo
-- its capacity. No truncation takes place at any requested row.
def channel (k d n : ℕ) : Fin (2^tagBits k d) :=
  ⟨pack (sample k n) % 2^tagBits k d, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def remote (k d n : ℕ) : Tag := unpack (channel k d n).val

theorem received {k : ℕ} (hk : 0<k) (d n : ℕ) (mem : n∈ledger k d) :
    sample k n = remote k d n := by
  simp only [remote,channel,Nat.mod_eq_of_lt (tag_size hk d n mem),decode]

theorem fixed_width {k : ℕ} (hk : 0<k) (d : ℕ) :
    request k (remote k d) d = ledger k d ∧ read k (remote k d) d=solve k d :=
  ⟨(replay (d:=d) (f:=sample k) (received hk d)).2,
    read_same (d:=d) (f:=sample k) (received hk d)⟩

theorem all_small {k : ℕ} (lo : 3≤k) (odd : Odd k) :
    addressBits k (finalDepth k)=3*k-2 ∧
    (request k (remote k (finalDepth k)) (finalDepth k)).length ≤ 2*k^3-k+1 ∧
    ∀ n, n∈read k (remote k (finalDepth k)) (finalDepth k) ↔ Extra n k := by
  rw [(fixed_width (by omega : 0<k) _).1,(fixed_width (by omega : 0<k) _).2]
  exact ⟨by unfold addressBits finalDepth;omega,cubic lo,all_odd lo odd⟩

end Window.Narrow
