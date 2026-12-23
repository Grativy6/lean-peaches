import Scan
import Tighter

namespace Window.Samples
open Window.K Window.Warning

def low (k : ℕ) := 2*k+2

def between (k first upper : ℕ) : List ℕ :=
  (List.range (2^k.log2)).flatMap fun i =>
    scan k k.log2 upper (upper.log2+1) (first+i) 0

theorem between_iff (k first upper n : ℕ) (lo : k<first) :
    n ∈ between k first upper ↔ first ≤ n ∧ n < upper ∧ Extra n k := by
  have hi : k < 2*2^k.log2 := by
    have h := Nat.lt_log2_self (n:=k)
    rwa [Nat.pow_succ'] at h
  have each (i : ℕ) : n ∈ scan k k.log2 upper (upper.log2+1) (first+i) 0 ↔
      (∃ t, n=first+i+2^k.log2*t) ∧ n < upper ∧ Extra n k := by
    have bound : upper < stride k.log2 (0+(upper.log2+1)) :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    exact scan_iff _ _ _ _ _ _ _ hi (by omega) (by omega)
  simp only [between,List.mem_flatMap,List.mem_range,each]
  constructor
  · rintro ⟨i,_,⟨t,e⟩,lt,h⟩
    exact ⟨by omega,lt,h⟩
  · rintro ⟨gt,lt,h⟩
    let x := n-first
    refine ⟨x%2^k.log2,Nat.mod_lt _ (Nat.two_pow_pos _),⟨x/2^k.log2,?_⟩,lt,h⟩
    rw [Nat.add_assoc,Nat.mod_add_div]
    unfold x
    omega

def above (k upper : ℕ) := between k (low k) upper

theorem above_iff (k upper n : ℕ) :
    n ∈ above k upper ↔ 2*k+1 < n ∧ n < upper ∧ Extra n k :=
  between_iff _ _ _ _ (by unfold low;omega)

theorem from_half (n k upper : ℕ) (cap : n < upper) :
    Extra n k ↔ n=2*k+1 ∨ n ∈ above k upper := by
  rw [above_iff k upper n]
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le (lower_half _ _ h) with e|lt
    · exact Or.inl e.symm
    · exact Or.inr ⟨lt,cap,h⟩
  · rintro (rfl|h)
    · exact halfway k
    · exact h.2.2

def later (m : ℕ) := above (2*m+1) (Block.stop m)

theorem later_iff (m n : ℕ) (pos : 0<m) :
    n ∈ later m ↔ 2*(2*m+1)+1 < n ∧ Extra n (2*m+1) := by
  rw [later,above_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,
    Nat.le_of_dvd (Block.stop_pos _) (Block.tighter_divisor _ _ pos h.2),h.2⟩⟩

theorem odd_iff (m n : ℕ) (pos : 0<m) :
    Extra n (2*m+1) ↔ n=2*(2*m+1)+1 ∨ n ∈ later m := by
  rw [later_iff _ _ pos]
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le (lower_half _ _ h) with e|lt
    · exact Or.inl e.symm
    · exact Or.inr ⟨lt,h⟩
  · rintro (rfl|h)
    · exact halfway _
    · exact h.2

theorem all_odd_iff :
    (∀ m ≥ 2, ∀ n, Extra n (2*m+1) ↔ n=2*(2*m+1)+1) ↔
    (∀ m ≥ 2, later m = []) := by
  constructor
  · intro h m hm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro n hn
    have e := (later_iff _ _ (by omega)).mp hn
    exact (Nat.ne_of_lt e.1) ((h m hm n).mp e.2).symm
  · intro h m hm n
    rw [odd_iff _ _ (by omega),h m hm]
    simp

end Window.Samples
