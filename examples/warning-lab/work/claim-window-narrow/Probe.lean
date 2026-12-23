import Mixed
namespace Window.Narrow
open Window.K Window.Warning

-- The base value and exactly k further queries suffice for an entire disk.
def openAt (k d r : ℕ) : Bool :=
  let z := zeros k r
  (List.range k).any fun i => zeros k (r+2^d*(i+1)) != z

theorem open_iff (k d r : ℕ) : openAt k d r = true ↔
    ∃ i<k, zeros k (r+2^d*(i+1)) ≠ zeros k r := by
  simp only [openAt,List.any_eq_true,List.mem_range,bne_iff_ne]

theorem shut {k d r : ℕ} (h : openAt k d r = false) (t : ℕ) :
    zeros k (r+2^d*t)=zeros k r := by
  apply stable
  intro i le
  cases i with
  | zero => simp
  | succ i =>
    exact by_contra fun ne => Bool.false_ne_true (h.symm.trans ((open_iff k d r).mpr ⟨i,by omega,ne⟩))

theorem along_class {k d r : ℕ} (h : openAt k d r = false)
    {x : ℕ} (same : x%2^d=r) : zeros k x=zeros k r := by
  have e := shut h (x/2^d)
  rwa [show r+2^d*(x/2^d)=x by rw [←same,Nat.mod_add_div]] at e

theorem test_exact {k d r : ℕ} (sm : r<2^d) :
    openAt k d r = true ↔ Mixed k d r := by
  constructor
  · intro e
    obtain ⟨i,_,ne⟩ := (open_iff _ _ _).mp e
    have a := Nat.mod_eq_of_lt sm
    have b : (r+2^d*(i+1))%2^d=r := (Nat.add_mul_mod_self_left _ _ _).trans a
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨_,_,b,a,lt⟩
    · exact ⟨_,_,a,b,gt⟩
  · intro m
    obtain ⟨x,y,s,t,lt⟩ := m
    cases e : openAt k d r with
    | true => rfl
    | false =>
      exact (lt.ne ((along_class e s).trans (along_class e t).symm)).elim

theorem only_first {k d r : ℕ} (hk : 0<k) (h : openAt k d r=false)
    {n : ℕ} (f : n%2^d=r) : Extra n k ↔ n=r ∧ Extra r k := by
  constructor
  · intro hit
    have le : r≤n := f ▸ Nat.mod_le _ _
    have e := le_antisymm
      (le_of_not_gt (fun lt => (strict_depth hk lt hit).ne (along_class h f).symm)) le
    exact ⟨e,e ▸ hit⟩
  · rintro ⟨rfl,hit⟩;exact hit

theorem open_zero {k : ℕ} (hk : 0<k) : Mixed k 0 0 := by
  have h := hit_mixed hk (halfway k) (by rw [Nat.pow_zero];omega : 2^0≤2*k+1)
  simpa [Nat.mod_one] using h

end Window.Narrow
