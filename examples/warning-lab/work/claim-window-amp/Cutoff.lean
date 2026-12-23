import Private
namespace Window.Amp
open Window.K

def Fixed (k n a : ℕ) := width k n≤spacing k n a
instance (k n a : ℕ) : Decidable (Fixed k n a) := by unfold Fixed;infer_instance

theorem fixed_iff {k n : ℕ} (hk : 0<k) (far : 2*k≤n) (a : ℕ) :
    Fixed k n a ↔ Enough k n a 1 := by rw [capacity hk far,one_mul,Fixed]

theorem pay (k n a : ℕ) (lo : k<n) :
    mass (n+a) (k+a) ≤ L k*spacing k n a := by
  have q : common k n a ∣ L k*spacing k n a :=
    (spacing_spec (Nat.lcmUpto_pos k) (spacing k n a)).mp (dvd_refl _)
  have cap := (across_rule (n+a) (k+a) _).mp q
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos k) (spacing_pos lo _))
    (common_mass _ _ _ (by omega) cap)

theorem always {k n : ℕ} (hk : 0<k) (far : 3*k<n) : Fixed k n (2*k) := by
  have c := pay k n (2*k) (by omega)
  rw [show k+2*k=3*k by omega] at c
  have mul := (sufficient_mass n k far).trans c
  exact (width_lt hk far).le.trans (Nat.le_of_mul_le_mul_left mul (Nat.lcmUpto_pos k))

theorem late {k n : ℕ} (hk : 0<k) (far : 3*k<n)
    (le : L k*k ≤ (n-k)*gap k n) : Fixed k n 0 := by
  have g : 0<gap k n := by unfold gap;omega
  have next : gap k n*width k n < k*top k n := by
    have t : 0<top k n := by rw [top_eq];exact (Nat.choose_pos (by omega))
    unfold width
    exact (Nat.mul_div_le _ _).trans_lt (Nat.sub_lt (Nat.mul_pos hk t) (by omega))
  have c := pay k n 0 (by omega)
  rw [Nat.add_zero,Nat.add_zero,mass,←top_eq] at c
  have m : L k*gap k n*width k n < L k*gap k n*spacing k n 0 := calc
    _ = L k*(gap k n*width k n) := by ring
    _ < L k*(k*top k n) := Nat.mul_lt_mul_of_pos_left next (Nat.lcmUpto_pos _)
    _ = L k*k*top k n := by ring
    _ ≤ (n-k)*gap k n*top k n := Nat.mul_le_mul_right _ le
    _ = gap k n*((n-k)*top k n) := by ring
    _ ≤ gap k n*(L k*spacing k n 0) := Nat.mul_le_mul_left _ c
    _ = _ := by ring
  exact (Nat.lt_of_mul_lt_mul_left m).le

theorem short_decode {k n a : ℕ} (hk : 0<k) (far : 2*k≤n) (ok : Fixed k n a) (x : ℕ) :
    Near k n x ∧ Agrees k n x a ↔ x=ways n k := by
  have h := true_near n k hk far
  have e := honest k n a (by omega)
  refine ⟨fun ⟨s,m⟩ => ?_,by rintro rfl;exact ⟨h,e⟩⟩
  obtain ⟨f,v⟩ := (fixed_iff hk far a).mp ok
  exact v _ _ s h ((same_iff e).mp m) (Subsingleton.elim _ _)

def find (k n : ℕ) :=
  (List.range (2*k+1)).find? fun a => decide (Fixed k n a)

def cutoff (k n : ℕ) := (find k n).getD (2*k)

theorem shortest {k n : ℕ} (hk : 0<k) (far : 3*k<n) :
    cutoff k n≤2*k ∧ Fixed k n (cutoff k n) ∧ ∀ i < cutoff k n, ¬Fixed k n i := by
  rw [cutoff]
  cases h : find k n with
  | none =>
    have fail := List.find?_eq_none.mp h (2*k) (List.mem_range.mpr (by omega))
    exact (fail (decide_eq_true (always hk far))).elim
  | some a =>
    obtain ⟨f,m,t⟩ := List.find?_range_eq_some.mp h
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp m),of_decide_eq_true f,
      fun i le => by simpa using t i le⟩

theorem enough_by {k n : ℕ} (hk : 0<k) (far : 3*k<n) {a : ℕ}
    (yes : Fixed k n a) : cutoff k n≤a :=
  le_of_not_gt fun lt => (shortest hk far).2.2 _ lt yes

theorem useful {k n : ℕ} (hk : 0<k) (far : 3*k<n) :
    Window.Warning.Extra n k ↔ Clears k n (cutoff k n) := by
  rw [outside_iff hk far,Clears,decode hk far,Clears,
    short_decode hk (by omega) (shortest hk far).2.1]

end Window.Amp
