import OneResidue
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def rowOK (k q image start size : ℕ) :=
  (List.range size).all fun j => image.testBit ((along (start+j) k).2%q)

def columnOK (q image mask start size : ℕ) :=
  (List.range size).all fun j =>
    !image.testBit (2^(start+j)%q) || mask.testBit (start+j)

def RowOK (k q image size : ℕ) :=
  ∀ i, i < size → image.testBit ((along i k).2%q) = true

def ColumnOK (q image mask size : ℕ) :=
  ∀ i, i < size → image.testBit (2^i%q) = true → mask.testBit i = true

theorem row_part {lo len image : ℕ} (g : rowOK k q image lo len=true)
    (left : lo ≤ i) (right : i < lo+len) : image.testBit ((along i k).2%q)=true := by
  have step := List.all_eq_true.mp g (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le left] using step

theorem column_part {lo len image mask : ℕ} (g : columnOK q image mask lo len=true)
    (left : lo ≤ i) (right : i < lo+len) (h : image.testBit (2^i%q)=true) :
    mask.testBit i=true := by
  have step := List.all_eq_true.mp g (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le left,h,Bool.not_true,Bool.false_or] using step

theorem shift (wrap : 2^d ≡ 1 [MOD q]) (b : ℕ) :
    2^b ≡ 2^(b%d) [MOD q] := by
  conv_lhs => rw [←Nat.mod_add_div b d,pow_add,pow_mul]
  simpa only [one_pow,mul_one] using (wrap.pow (b/d)).mul_left (2^(b%d))

/-- The table can overestimate the image without losing any real possibility. -/
structure Meter where
  q : ℕ
  d : ℕ
  mask : ℕ

def Pass (b : ℕ) (g : Meter) := g.mask.testBit (b%g.d)

structure Honest (k : ℕ) (g : Meter) : Prop where
  prime : g.q.Prime
  high : k<g.q
  loop : 2^g.d ≡ 1 [MOD g.q]
  admitRow : ∀ n b : ℕ, ways n k ≡ 2^b [MOD g.q] → Pass b g=true

theorem make {image mask : ℕ}
    (hp : q.Prime) (hi : k<q) (pos : 0<d) (wrap : 2^d ≡ 1 [MOD q])
    (rows : RowOK k q image q) (cols : ColumnOK q image mask d) :
    Honest k ⟨q,d,mask⟩ := by
  refine ⟨hp,hi,wrap,?_⟩
  intro n b e
  have seen := rows (n%q) (Nat.mod_lt _ hp.pos)
  rw [along_exact] at seen
  have rel := (row_digit hp (Nat.mod_modEq n q) hi).trans
    (e.trans (shift wrap b))
  exact cols _ (Nat.mod_lt b pos) (by
    rw [←show ways (n%q) k%q=2^(b%d)%q from rel];exact seen)

def Observed (k D b : ℕ) :=
  ∃ n, ∀ q : ℕ, q.Prime → k<q → 2^D ≡ 1 [MOD q] → ways n k ≡ 2^b [MOD q]

theorem enlarge (dv : d∣N) (wrap : 2^d ≡ 1 [MOD q]) : 2^N ≡ 1 [MOD q] := by
  obtain ⟨c,rfl⟩ := dv
  rw [pow_mul]
  simpa only [one_pow] using wrap.pow c

theorem project (dv : d∣N) (ok : Observed k N b) : Observed k d b := by
  obtain ⟨n,h⟩ := ok
  exact ⟨n,fun q prime hi wrap => h q prime hi (enlarge dv wrap)⟩

theorem observed (eq : ways n k=2^b) (D : ℕ) : Observed k D b :=
  ⟨n,fun _ _ _ _ => by rw [eq]⟩

end Window.Exponents
