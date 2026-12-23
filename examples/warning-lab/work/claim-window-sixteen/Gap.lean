import Handoff

/- Low ending agreement provides an exact test of the distance between
   two hits on the same branch. All powers of two share this proof. -/
namespace Window.Warning.Lift
open Window.K

theorem compare (m b x y : Nat) (same : x%2^m=y%2^m) :
    ways x (2^m) % 2^b = ways y (2^m) % 2^b ↔
    x%2^(m+b) = y%2^(m+b) := by
  have needle := (rebuild_spec m b y (ways y (2^m))).mp rfl
  rw [rebuild_spec m b x (ways y (2^m)),same,←needle]

theorem strict_runs (k n x : Nat) (pos : 0 < k) (lt : x < n) :
    ways x k < ways n k := by
  cases k with
  | zero => omega
  | succ k =>
    apply Nat.lt_of_lt_of_le _ (ways_mono_runs _ (x+1) _ lt)
    rw [show ways (x+1) (k+1) = ways x (k+1) + ways x k from rfl]
    exact Nat.lt_add_of_pos_right (positive _ _)

theorem later_power (n k x d : Nat) (pos : 0 < k) (lt : x<n) (pin : ways x k = 2^d)
    (hit : Extra n k) : 2^(d+1) ∣ ways n k := by
  obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
  have eq := strict_runs k n x pos lt
  rw [pin,h] at eq
  rw [h]
  exact Nat.pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp eq)

theorem separation (m n x d : Nat) (lt : x<n) (same : n%2^m=x%2^m)
    (pin : ways x (2^m)=2^d) (hit : Extra n (2^m)) :
    2^(m+d) ∣ n-x ∧ ¬ 2^(m+d+1) ∣ n-x := by
  have dv := later_power n _ x d (Nat.two_pow_pos m) lt pin hit
  have low := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : d ≤ d+1)) dv
  have near : n%2^(m+d)=x%2^(m+d) := by
    apply (compare m d n x same).mp
    rw [Nat.mod_eq_zero_of_dvd low,pin,Nat.mod_self]
  have far : n%2^(m+d+1) ≠ x%2^(m+d+1) := by
    intro bad
    have eq := (compare m (d+1) n x same).mpr bad
    rw [Nat.mod_eq_zero_of_dvd dv,pin,Nat.mod_eq_of_lt
        (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : d<d+1))] at eq
    exact (Nat.ne_of_gt (Nat.two_pow_pos d)) eq.symm
  constructor
  · obtain ⟨a,b,e⟩ := Nat.mod_eq_mod_iff.mp near
    have z : (n-x)%2^(m+d)=0%2^(m+d) := Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩
    exact Nat.dvd_of_mod_eq_zero (z.trans (Nat.zero_mod _))
  · rintro ⟨j,hj⟩
    apply far
    have hn : n=x+2^(m+d+1)*j := by omega
    rw [hn,Nat.add_mul_mod_self_left]

-- Each branch has a small reference count equal to a power of two. If n is on the halfway
-- branch, the next possible hit has a much larger required gap.
theorem same_halfway_branch (m n : Nat)
    (lt : 2*2^m+1 < n) (same : n%2^m=(2*2^m+1)%2^m) (paid : Extra n (2^m)) :
    2^(m+2*2^m) ∣ n-(2*2^m+1) ∧ ¬2^(m+2*2^m+1) ∣ n-(2*2^m+1) :=
  separation m n _ _ lt same (odd_half _).1 paid

theorem branch_start (m n r : Nat) (hr : r ≤ 2^m) (same : n%2^m=r%2^m)
    (paid : Extra n (2^m)) :
    2^(m+r) ∣ n-r ∧ ¬2^(m+r+1) ∣ n-r := by
  have h := lower_half _ _ paid
  exact separation m n r r (by omega) same (saturated _ _ hr) paid

theorem gap (m n : Nat) (hit : Extra n (2^m)) :
    n = 2*2^m+1 ∨ 4*2^m+2 ≤ n := by
  have h := lower_half _ _ hit
  rcases Nat.eq_or_lt_of_le h with e|lt
  · exact Or.inl e.symm
  right
  have pp := Nat.two_pow_pos m
  by_cases same : n%2^m=(2*2^m+1)%2^m
  · have d := (same_halfway_branch m n lt same hit).1
    have u := Nat.le_of_dvd (by omega : 0 < n-(2*2^m+1)) d
    have lb := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ 2*2^m)
    rw [Nat.pow_add] at u
    have mul := Nat.mul_le_mul_left (2^m) lb
    omega
  · have eq : (2*2^m+1)%2^m=1%2^m := by rw [Nat.add_comm,Nat.add_mul_mod_self_right]
    rw [eq] at same
    have big : 1 < 2^m := by
      cases m with
      | zero => simp [Nat.mod_one] at same
      | succ m => rw [Nat.pow_succ];have := Nat.two_pow_pos m;omega
    let r := if n%2^m = 0 then 2^m else n%2^m
    have rle : r ≤ 2^m := by unfold r;split;exact Nat.le_refl _;exact Nat.le_of_lt (Nat.mod_lt n pp)
    have req : n%2^m=r%2^m := by
      unfold r
      split
      · rename_i z;rw [z,Nat.mod_self]
      · exact (Nat.mod_mod n _).symm
    have rge : 2 ≤ r := by
      rw [Nat.mod_eq_of_lt big] at same
      unfold r;split <;> omega
    have dv := (branch_start m n r rle req hit).1
    have u := Nat.le_of_dvd (by omega : 0 < n-r) dv
    rw [Nat.pow_add] at u
    have lb := Nat.mul_le_mul_left (2^m) (Nat.pow_le_pow_right (by decide : 0<2) rge)
    omega

end Window.Warning.Lift
