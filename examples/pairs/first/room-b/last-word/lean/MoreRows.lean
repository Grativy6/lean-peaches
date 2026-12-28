import Needle

/- A false positive for every fixed depth and every sufficiently high
   address floor. The depth is fixed before the row is selected. -/
namespace Later
open Window.K Window.Warning Window.Rung Window.Samples Window.Slots Window.Census Endings

def mock (k d n : ℕ) :=
  2^d ∣ ways n k ∧ ¬2^(d+1) ∣ ways n k ∧ ¬Extra n k

def late (k a : ℕ) :=
  ∀ d ≥ 2*k, ∀ T : ℕ, ∃ n > T, n%256=a ∧ mock k d n

theorem longer {k n : ℕ} (h : 0<k) : n < ways n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [one_count];omega
    | succ k => rw [increment];have := ih (by omega);omega

theorem miss {k d n : ℕ} (pos : 0<k) (wide : 2^d ≤ n)
    (yes : 2^d∣ways n k) (no : ¬2^(d+1)∣ways n k) : mock k d n := by
  refine ⟨yes,no,?_⟩
  intro h
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp h
  have gt := wide.trans_lt (longer pos)
  rw [e] at gt
  apply no
  rw [e]
  exact Nat.pow_dvd_pow 2 ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp gt)

theorem lift_odd {k d : ℕ} {p : Seed} (hk : 0<k) (live : Live k p)
    (room : p.v≤d) (T : ℕ) :
    ∃ n, T<n ∧ Fits k p n ∧ mock k d n := by
  let b := d-p.v
  have paid : p.v+b=d := Nat.add_sub_of_le room
  have deep := (live.all hk (d+1)).zero
  obtain ⟨z,hz⟩ := index_of live (nested k p (d+1))
  have span : d+1 ≤ precision (d+1) := by
    exact Nat.le_sub_of_add_le (Nat.lt_two_pow_self (n:=d+1+1))
  rw [(advance _ _ _).2,hz] at deep
  have ref : 2^(d+1) ∣ reading k k.log2 p.a p.r z :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : d+1≤p.v+precision (d+1))) deep
  let m := 2*(T+2^d+1)+1
  let t := z+2^b*m
  let n := p.r+step k p*t
  have long : T+2^d < n := by
    have p1 : m ≤ 2^b*m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have p2 : t ≤ step k p*t := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    unfold n
    dsimp [t,m] at *
    omega
  have eq (j : ℕ) (lim : p.v+j≤d+1) :
      2^(p.v+j) ∣ ways n k ↔ 2^j ∣ 2^b*m := by
    have h0 := dvd_trans (Nat.pow_dvd_pow 2 lim) ref
    have cmp := live.smooth.precision (Window.Binary.top _ hk).2 z t j
    rw [Nat.modEq_iff_dvd' (show z≤t by unfold t;omega),show t-z=2^b*m by unfold t;omega] at cmp
    rw [←cmp,Nat.ModEq,Nat.mod_eq_zero_of_dvd h0,eq_comm,Nat.dvd_iff_mod_eq_zero]
    rfl
  refine ⟨n,by omega,?_,miss hk (by omega) ?_ ?_⟩
  · exact Nat.add_mul_mod_self_left _ _ _
  · rw [←paid]
    exact (eq b (by omega)).mpr (dvd_mul_right _ _)
  · intro more
    have nv := (eq (b+1) (by omega)).mp (by rw [←Nat.add_assoc,paid];exact more)
    rw [pow_succ] at nv
    have even := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) nv
    unfold m at even
    omega

theorem after {k B : ℕ} (hk : 4≤k) (enough : B+6 ≤ 2*k) (top : 2*k≤62)
    (table : Table k B (seeds k B).toFinset) (a : ℕ) :
    late k a ↔ candidates k a := by
  constructor
  · intro h
    obtain ⟨n,_,eq,test,_⟩ := h (2*k) le_rfl 0
    exact ⟨n,test,eq⟩
  · intro h d hd T
    have inc := (exact_list hk enough top table a).mp h
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp inc
    have live := table.good s (List.mem_toFinset.mpr mem)
    obtain ⟨n,big,fit,bad⟩ := lift_odd (by omega) live.1 (by have := live.2;omega : s.v≤d) T
    have test := dvd_trans (Nat.pow_dvd_pow 2 hd) bad.1
    exact ⟨n,big,Endings.extract hk enough table (List.mem_toFinset.mpr mem) fit test,bad⟩

theorem sixteen (a : ℕ) : late 16 a ↔ candidates 16 a := after (by decide) (by decide) (by decide) table16 a
theorem eighteen (a : ℕ) : late 18 a ↔ candidates 18 a := after (by decide) (by decide) (by decide) table18 a
theorem twenty (a : ℕ) : late 20 a ↔ candidates 20 a := after (by decide) (by decide) (by decide) table20 a

def available (k d T a : ℕ) := ∃ n > T, n%256=a ∧ mock k d n

def separates (k d T m : ℕ) :=
  ∀ a b, available k d T a → available k d T b → m &&& a = m &&& b → a=b

theorem exact_test {k d : ℕ} (same : ∀ a, late k a ↔ candidates k a)
    (hi : 2*k≤d) (T m : ℕ) : separates k d T m ↔ separatesByte k m := by
  have e (a : ℕ) : available k d T a ↔ candidates k a := by
    constructor
    · rintro ⟨n,_,eq,test,_⟩
      exact ⟨n,dvd_trans (Nat.pow_dvd_pow 2 hi) test,eq⟩
    · exact fun h => (same a).mpr h d hi T
  simp only [separates,separatesByte,e]

theorem five {d m : ℕ} (T : ℕ) (hi : 36≤d) (sm : m<256) :
    separates 18 d T m ↔ keeps m 143 :=
  (exact_test eighteen hi T m).trans (mask18 sm)

theorem six {d m : ℕ} (T : ℕ) (hi : 40≤d) (sm : m<256) :
    separates 20 d T m ↔ keeps m 175 :=
  (exact_test twenty hi T m).trans (mask20 sm)

end Later
