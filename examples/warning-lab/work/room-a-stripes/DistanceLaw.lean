import ResponsiveRoot

noncomputable section
namespace Stripes.Full
open Window.K Window.Settling Window.Roots Window.Rung Window.Samples Window.Slots
open Window.Warning.Lift Window.Cover

/-- The count's b zero bits are precisely agreement with z through
    another b input bits, throughout this entire residue class. -/
def Tracks (k a : ℕ) (z : D) : Prop :=
  ∀ n : ℕ, n ≡ a [MOD 2^k.log2] → ∀ b : ℕ,
    view (k.log2+b) z = view (k.log2+b) (n:D) ↔ 2^b ∣ ways n k

def Located (k a : ℕ) (z : D) : Prop :=
  z ∈ places k ∧ view k.log2 z = view k.log2 (a:D)

variable {k a : ℕ} {z : D}

theorem seed (hk : 0 < k) (mem : a ∈ live k.log2 k) : Live k ⟨a,0,0⟩ := by
  obtain ⟨small,odd⟩ := Finset.mem_filter.mp mem
  exact ⟨Finset.mem_range.mp small,le_rfl,responsive _ _ _ _ (Window.Binary.top k hk).2 odd,
    one_dvd _⟩

theorem reads (hk : 0 < k) (mem : a ∈ live k.log2 k) (root : Located k a z) :
    Tracks k a z := by
  intro n eq b
  have law := distance hk (seed hk mem) root.1 root.2 (n:=n) eq b
  simpa using law

theorem unique (hk : 0 < k) (mem : a ∈ live k.log2 k) : ∃! z : D, Located k a z := by
  obtain ⟨z,root,loc⟩ := branch_root hk (seed hk mem)
  have found : Located k a z := ⟨(places_iff k z).mpr root,loc⟩
  refine ⟨z,found,?_⟩
  intro w fits
  apply PadicInt.ext_of_toZModPow.mp
  intro b
  obtain ⟨x,dv,q⟩ := word fits.1 b (k.log2+b)
  have same := (coarsen (Nat.le_add_right _ b) q).trans fits.2
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at same
  exact coarsen (Nat.le_add_left b k.log2) (q.symm.trans ((reads hk mem found x same b).mpr dv).symm)

/-- A two-row obstruction. In an inactive class both a and a+2^m
    have an even count and disagree in the next bit. -/
theorem collision (hk : 0 < k) (small : a < 2^k.log2) (miss : a ∉ live k.log2 k) :
    2 ∣ ways a k ∧ 2 ∣ ways (a+2^k.log2) k := by
  obtain ⟨lo,hi⟩ := Window.Binary.top k hk
  have off : response (2^k.log2) a k % 2 ≠ 1 :=
    fun h => miss (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,h⟩)
  have nz : a ≠ 0 := by
    intro eq
    apply off
    rw [eq,response,ite_eq_left lo,ways]
  have dv : 2 ∣ ways a k := by rw [saturated _ _ (small.le.trans lo)];exact dvd_pow_self _ nz
  refine ⟨dv,?_⟩
  have jump := pulse a k k.log2 0 hi
  rw [Nat.add_zero,pow_zero,one_mul,Nat.zero_add,pow_one] at jump
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem tracks_iff (hk : 0 < k) (small : a < 2^k.log2) :
    (∃ z : D, z ∈ places k ∧ Tracks k a z) ↔ a ∈ live k.log2 k := by
  constructor
  · rintro ⟨z,_,law⟩
    by_contra miss
    obtain ⟨u,v⟩ := collision hk small miss
    have l := (law a (Nat.ModEq.refl _) 1).mpr (by simpa)
    have eq : a+2^k.log2 ≡ a [MOD 2^k.log2] := Nat.add_mod_right _ _
    have r := (law _ eq 1).mpr (by simpa)
    have same := l.symm.trans r
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at same
    have pos := Nat.two_pow_pos k.log2
    rw [pow_succ] at same
    have := same.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · intro mem
    obtain ⟨z,fits,_⟩ := unique hk mem
    exact ⟨z,fits.1,reads hk mem fits⟩

end Stripes.Full
