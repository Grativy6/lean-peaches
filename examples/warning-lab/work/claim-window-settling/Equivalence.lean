import Critical
import SharpLine
namespace Window.Settling
open Window.K Window.Warning Window.Census Window.Cover Window.Samples Window.Block
open Polynomial Finset

theorem near_spread {k y n a : ℕ} (h : Near k y (a+a) n) {x : ℕ}
    (eq : n ≡ x [MOD 2^a]) :
    (2:ℤ)^(a+a) ∣ (cleared k).eval (x:ℤ) - (k.factorial:ℤ)*y := by
  rw [Nat.modEq_iff_dvd] at eq
  push_cast at eq
  have sq : (2:ℤ)^(a+a) ∣ ((x:ℤ)-n)^2 := by
    rw [pow_add,pow_two]
    exact mul_dvd_mul eq eq
  have d := dvd_trans sq (remainder (cleared k) (n:ℤ) (x:ℤ))
  have m := dvd_mul_of_dvd_right h.2 ((x:ℤ)-n)
  exact (dvd_add (dvd_add d m) h.1).trans (dvd_of_eq (by ring))

theorem strip_factor {c p q n y : ℕ} (hc : HasDepth c p)
    (h : (2:ℤ)^(p+q) ∣ (c:ℤ)*n - (c:ℤ)*y) :
    y ≡ n [MOD 2^q] := by
  obtain ⟨w,odd,e⟩ := depth_form hc
  rw [←mul_sub,e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_assoc,
    mul_dvd_mul_iff_left (by positivity : (2:ℤ)^p ≠ 0),mul_comm (w:ℤ),odd_remove q w odd] at h
  rw [Nat.modEq_iff_dvd]
  exact_mod_cast h

theorem force_cloud {k : ℕ} {y : ℕ → ℕ} (s : Stream y) (crit : Critical k y)
    (p t : ℕ) (hp : HasDepth k.factorial p) :
    2^t ≤ (rows k (p+2*t) (y (p+2*t))).card := by
  let a := p+t
  let b := p+2*t
  obtain ⟨n,h⟩ := crit (a+a)
  have share := s b (a+a) (by unfold b a;omega)
  let r := n%2^a
  have rp : r < 2^a := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [←card_range (2^t)]
  apply card_le_card_of_injOn (fun j => r+2^a*j)
  · intro j hj
    rw [Finset.mem_coe,mem_rows]
    dsimp only
    constructor
    · have cap := Nat.mul_le_mul_left (2^a) (show j+1 ≤ 2^t from mem_range.mp hj)
      have e : r+2^a*j < 2^a*2^t := by rw [Nat.mul_succ] at cap;omega
      rw [←pow_add] at e
      exact e.trans_le (Nat.pow_le_pow_right (by decide) (by unfold a;omega))
    · have same : n ≡ r+2^a*j [MOD 2^a] := by
        rw [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rp]
      have d := near_spread h same
      rw [cleared_at] at d
      have reduced := strip_factor (q:=b) hp (by rw [←show a+a=p+b by unfold a b;omega];exact d : (2:ℤ)^(p+b) ∣ (k.factorial:ℤ)*ways (r+2^a*j) k - (k.factorial:ℤ)*y (a+a))
      exact share.trans reduced
  · intro i _ j _ eq
    exact Nat.mul_left_cancel (Nat.two_pow_pos a) (Nat.add_left_cancel eq)

theorem critical_unbounded {k : ℕ} {y : ℕ → ℕ} (s : Stream y)
    (h : Critical k y) : ¬Bounded k y := by
  obtain ⟨p,hp⟩ := depth_exists k.factorial (Nat.factorial_pos _)
  rintro ⟨c,small⟩
  have big := force_cloud s h p (c.log2+1) hp
  exact (Nat.not_le.mpr (Nat.lt_log2_self (n:=c))) (big.trans (small _ (by omega)))

theorem critical_iff {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (s : Stream y) :
    Critical k y ↔ ¬Fixed k y :=
  ⟨fun h f => critical_unbounded s h (fixed_bounded s f),open_critical hk s⟩

theorem finite_exclusion {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (s : Stream y) :
    Fixed k y ↔ ∃ q, ∀ n, ¬Near k (y q) q n := by
  rw [←not_iff_not,←critical_iff hk s,Critical]
  push Not
  rfl

theorem finite_at {k q y : ℕ} (hk : 0<k) (exclude : ∀ n, ¬Near k y q n) :
    ∃ c, forest k (2*(k.log2+q)) y = some c := by
  cases e : forest k (2*(k.log2+q)) y with
  | none =>
    obtain ⟨n,hn⟩ := critical_digit hk (by omega : k.log2+(2*(k.log2+q))/2+q ≤ 2*(k.log2+q))
      (by omega) e
    exact (exclude n hn).elim
  | some c => exact ⟨c,rfl⟩

end Window.Settling
