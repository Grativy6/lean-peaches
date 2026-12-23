import Frontier
namespace Window.Narrow
open Window.K Window.Warning

-- Only a valuation and a power flag travel to the consumer. No raw
-- counts or oracle of future rows are needed for local decisions.
abbrev Tag := ℕ × Bool
def tag (value : ℕ) : Tag :=
  (value.trailingZeros, value == 2^value.log2)
def sample (k n : ℕ) : Tag := tag (along n k).2

theorem sample_low (k n : ℕ) : (sample k n).1 = zeros k n := rfl

theorem sample_exact (k n : ℕ) :
    (sample k n).2 = true ↔ ∃ b : ℕ, ways n k=2^b := by
  simp only [sample,tag,along_exact,beq_iff_eq]
  exact ⟨fun e => ⟨_,e⟩,fun ⟨b,e⟩ => by rw [e,Nat.log2_two_pow]⟩

structure Cache where
  base : ℕ
  vals : List Tag
deriving Repr, DecidableEq

def lookup (xs : List Tag) (j : ℕ) : Tag := xs[j]?.getD (0,false)

def strip (k d r : ℕ) (f : ℕ → Tag) : Cache :=
  ⟨r, (List.range (k+1)).map fun i => f (r+2^d*i)⟩

def added (k d r : ℕ) :=
  (List.range (k+1)).map fun i => r+2^d*((k+1)+i)

def cut (k b : ℕ) (xs : List Tag) :=
  (List.range (k+1)).map fun i => lookup xs (b+2*i)

-- Run the k+1 new queries once per parent. Reuse the whole parent
-- strip, then send even and odd positions to the corresponding children.
def expand (k d : ℕ) (f : ℕ → Tag) (old : Cache) : Cache × Cache :=
  let both := old.vals ++ (added k d old.base).map f
  (⟨old.base,cut k 0 both⟩,⟨old.base+2^d,cut k 1 both⟩)

def keep (k : ℕ) (x : Cache) : Bool :=
  let z := (lookup x.vals 0).1
  (List.range k).any fun i => (lookup x.vals (i+1)).1 != z

def ringAt (k d : ℕ) (x : Cache) : Bool :=
  decide (k<x.base+2^d) && (lookup x.vals 1).2

theorem get_start (k d r : ℕ) (f : ℕ → Tag) {i : ℕ} (hi : i≤k) :
    lookup (strip k d r f).vals i=f (r+2^d*i) := by
  simp only [strip,lookup,List.getElem?_map,List.getElem?_range (by omega : i<k+1)]
  rfl

theorem get_both (k d r : ℕ) (f : ℕ → Tag) {i : ℕ} (hi : i≤2*k+1) :
    lookup ((strip k d r f).vals ++ (added k d r).map f) i=f (r+2^d*i) := by
  have len : (strip k d r f).vals.length=k+1 := by simp [strip]
  by_cases small : i≤k
  · unfold lookup
    rw [List.getElem?_append_left (by omega)]
    exact get_start _ _ _ _ small
  · rw [lookup,List.getElem?_append_right (by omega),len,added,
      List.getElem?_map,List.getElem?_map,List.getElem?_range (by omega : i-(k+1)<k+1)]
    change f (r+2^d*((k+1)+(i-(k+1))))=_
    rw [Nat.add_sub_of_le (by omega)]

theorem child (k d r : ℕ) (f : ℕ → Tag) {b : ℕ} (small : b≤1) :
    cut k b ((strip k d r f).vals ++ (added k d r).map f) =
    (strip k (d+1) (r+2^d*b) f).vals := by
  apply List.map_congr_left
  intro i mem
  have lt := List.mem_range.mp mem
  rw [get_both _ _ _ _ (by omega : b+2*i≤2*k+1)]
  congr 1
  ring

theorem expand_exact (k d r : ℕ) (f : ℕ → Tag) :
    expand k d f (strip k d r f) =
      (strip k (d+1) r f,strip k (d+1) (r+2^d) f) := by
  change (Cache.mk r (cut k 0 ((strip k d r f).vals ++ (added k d r).map f)),
    Cache.mk (r+2^d) (cut k 1 ((strip k d r f).vals ++ (added k d r).map f)))=_
  rw [child _ _ _ _ (by decide : 0≤1),child _ _ _ _ (by decide : 1≤1),
      Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  rfl

theorem keep_exact (k d r : ℕ) :
    keep k (strip k d r (sample k)) = openAt k d r := by
  apply Bool.eq_iff_iff.mpr
  rw [open_iff]
  simp only [keep,List.any_eq_true,List.mem_range,bne_iff_ne]
  rw [get_start _ _ _ _ (Nat.zero_le _),Nat.mul_zero,Nat.add_zero]
  exact ⟨fun ⟨i,l,e⟩ => ⟨i,l,by rw [get_start _ _ _ _ l] at e;exact e⟩,
    fun ⟨i,l,e⟩ => ⟨i,l,by rw [get_start _ _ _ _ l];exact e⟩⟩

theorem ring_exact {k : ℕ} (hk : 0<k) (d r : ℕ) :
    ringAt k d (strip k d r (sample k)) = true ↔ Extra (r+2^d) k := by
  rw [ringAt,Bool.and_eq_true,decide_eq_true_eq,get_start _ _ _ _ (by omega : 1≤k),
    Nat.mul_one,sample_exact]
  exact (power_iff _ _).symm

end Window.Narrow
