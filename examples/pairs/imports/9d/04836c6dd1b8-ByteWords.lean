import ByteTest
namespace Six
open Window.K Window.Warning

theorem read (n : ℕ) (H : 256 ∣ ways n 18) : n%256 ∈ bytes := by
  let a := n%256
  have U : 6 ≤ level (a%64) := high _ 6 n (by decide)
      (Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256)).symm
      (dvd_trans (by decide : 2^6 ∣ 256) H)
  have e := List.all_eq_true.mp checked a (List.mem_range.mpr (Nat.mod_lt n (by decide)))
  simp only [check,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    bne_iff_ne,counted] at e
  rcases e with (h|h)|h
  · omega
  · exact h
  · exfalso
    apply h
    have E := straight byte_init a (n/256)
    rw [show a+256*(n/256)=n from Nat.mod_add_div _ _] at E
    obtain ⟨L,R⟩ := Nat.gcd_dvd 256 (slope 256 a)
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right R _)).mp
      ((E.dvd_iff L).mp (dvd_trans L H)))

theorem rejected (b : ℕ) : ∃ n, b<n ∧ n%256=101 ∧ 128 ∣ ways n 18 := by
  refine ⟨101+256*b,by omega,by rw [Nat.add_mul_mod_self_left],?_⟩
  exact ((straight byte_init 101 b).dvd_iff (by decide : 128 ∣ 256)).mpr
    (dvd_add last_extra.1 (dvd_mul_of_dvd_right last_extra.2 _))

theorem all_in (d b : ℕ) :
    (∀ n, b<n → 2^d ∣ ways n 18 → n%256 ∈ bytes) ↔ 8 ≤ d := by
  constructor
  · intro H
    by_contra! h
    obtain ⟨n,L,E,T⟩ := rejected b
    have V := H n L (dvd_trans (Nat.pow_dvd_pow 2 (by omega : d ≤ 7)) T)
    exact different.2.2 (E ▸ V)
  · intro D n _ H
    exact read n (dvd_trans (Nat.pow_dvd_pow 2 D) H)

theorem hit (n : ℕ) (H : Extra n 18) : n%256 ∈ bytes :=
  read n (dvd_trans (by decide : 256 ∣ 2^(2*18)) (halfway_divides _ _ H))

theorem twins (x y : ℕ) (X : x ∈ bytes) (Y : y ∈ bytes)
    (lt : x<y) (e : x%64=y%64) : x=37 ∧ y=165 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp only x X) y Y
  simp only [consistent,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  omega
end Six
