import DecodeRow
import Certified

namespace Window.Address
open Window.K Window.Warning Window.Warning.Lift

-- Scan one complete period of the count to c bits.
-- Store only a proposed branch beside a short public word.
def slots (m q c : ℕ) :=
  (List.range (2^(q+c))).filter fun r => decide (2^c ∣ (along r (2*m)).2)

def table (m a t q c L : ℕ) := (slots m q c).map (fun r => (seen m t L r, r%2^a))

def consult (tab : List (ℕ × ℕ)) (w : ℕ) := tab.lookup w
def consistent (tab : List (ℕ × ℕ)) :=
  tab.all fun p => decide (consult tab p.1=some p.2)

theorem fixed_count {k q c n r : ℕ} (hi : k<2*2^q) (same : n%2^(q+c)=r%2^(q+c)) :
    2^c ∣ ways n k ↔ 2^c ∣ ways r k := by
  have clean (x : ℕ) : ways (x%2^(q+c)) k%2^c=ways x k%2^c := by
    have b (i w : ℕ) : ways (i+2^(q+c)*w) k%2^c=ways i k%2^c := by
      induction w with
      | zero => simp
      | succ w ih =>
        rw [Nat.mul_succ,←Nat.add_assoc,period_upper q _ _ hi _ (Nat.zero_le _),ih]
    have e := b (x%2^(q+c)) (x/2^(q+c))
    rw [Nat.mod_add_div] at e
    exact e.symm
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,←clean n,same,clean r]

theorem in_table {m a t q c L : ℕ} (law : Resolves m a t)
    (high : 2*m < 2*2^q) (width : a+L≤q+c)
    {n : ℕ} (p : 2^c ∣ ways n (2*m)) :
    (seen m t L n,n%2^a) ∈ table m a t q c L := by
  let r := n%2^(q+c)
  have sr := (together law L r n).mp (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ width))
  apply List.mem_map.mpr
  refine ⟨r,?_,Prod.ext sr.2 sr.1⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
  rw [along_exact,decide_eq_true_eq]
  exact (fixed_count (c:=c) high (Nat.mod_mod _ _)).mpr p

theorem branch_read {m a t q c L : ℕ} (law : Resolves m a t)
    (high : 2*m < 2*2^q) (width : a+L≤q+c)
    (ok : consistent (table m a t q c L)=true)
    {n : ℕ} (p : 2^c ∣ ways n (2*m)) :
    consult (table m a t q c L) (seen m t L n)=some (n%2^a) :=
  of_decide_eq_true (List.all_eq_true.mp ok _ (in_table law high width p))

def Reads (m a t c L : ℕ) (read : ℕ → Option ℕ) :=
  ∀ n, 2^c ∣ ways n (2*m) → read (seen m t L n)=some (n%2^a)

def read16 := consult (table 8 3 30 4 7 8)
def read20 := consult (table 10 1 27 4 6 7)

end Window.Address
