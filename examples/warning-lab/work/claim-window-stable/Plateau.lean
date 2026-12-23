import Permanent

namespace Window.Census
open Window.K Window.Samples Window.Cover Window.Warning Finset

def harvest (k B y : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | i+1 => combine (harvest k B y i) (tree k k.log2 B y B 0 i)

def forest (k B y : ℕ) := harvest k B y (2^k.log2)

theorem whole {k B y c : ℕ} (ok : forest k B y = some c)
    (b x : ℕ) (enough : B ≤ b) (agree : y ≡ x [MOD 2^B]) :
    (rows k b x).card = c := by
  have hi : k < 2*2^k.log2 := by
    have h := Nat.lt_log2_self (n:=k)
    rwa [Nat.pow_succ'] at h
  have partialSum (i z : ℕ) (h : harvest k B y i = some z) :
      ∑ r ∈ range i, count k k.log2 0 r b x = z := by
    induction i generalizing z with
    | zero => simpa [harvest,eq_comm] using h
    | succ i ih =>
      rw [harvest] at h
      obtain ⟨u,v,left,right,e⟩ := combine_eq h
      rw [sum_range_succ,ih _ left,certified hi (by simp) right b x enough agree,e]
  rw [census]
  exact partialSum _ _ ok

theorem fork (k b y : ℕ) (hy : y < 2^b) :
    2*(rows k b y).card = (rows k (b+1) y).card + (rows k (b+1) (y+2^b)).card := by
  have hi : k < 2*2^k.log2 := by
    have h := Nat.lt_log2_self (n:=k)
    rwa [Nat.pow_succ'] at h
  have e (z : ℕ) :
      yes k (b+1) y z + yes k (b+1) (y+2^b) z = yes k b y z := by
    let t := ways z k % 2^(b+1)
    have lt : t < 2^b*2 := by rw [←pow_succ]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have eq : t%2^b = ways z k%2^b :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : b ≤ b+1))
    have d : t = ways z k % 2^b ∨ t = ways z k % 2^b + 2^b := by
      rw [←eq]
      by_cases a : t < 2^b
      · exact Or.inl (Nat.mod_eq_of_lt a).symm
      · right
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : t-2^b < 2^b)]
        omega
    have l : y+2^b < 2^(b+1) := by rw [pow_succ];omega
    have l' : y < 2^(b+1) := by omega
    have z' := Nat.mod_lt (ways z k) (Nat.two_pow_pos b)
    unfold yes
    rw [Nat.mod_eq_of_lt l',Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt hy]
    change (if t=y then 1 else 0) + (if t=y+2^b then 1 else 0) = _
    split_ifs <;> omega
  simp only [rows,card_filter,←sum_add_distrib]
  change 2*(∑ i ∈ range (2^(k.log2+b)), yes k b y i) =
    ∑ i ∈ range (2^(k.log2+(b+1))), (yes k (b+1) y i+yes k (b+1) (y+2^b) i)
  simp_rw [e]
  rw [←Nat.add_assoc,pow_succ,mul_two,sum_range_add,two_mul]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [Nat.add_comm]
  unfold yes
  rw [Lift.period_upper _ _ _ hi n (Nat.zero_le _)]

def Flat (k J B c : ℕ) : Prop :=
  ∀ b ≥ B, ∀ y : ℕ, 2^J ∣ y → (rows k b y).card = c

theorem descend {k J B c : ℕ} (h : Flat k J (B+1) c) (le : J ≤ B) :
    Flat k J B c := by
  intro b hb y hy
  rcases Nat.eq_or_lt_of_le hb with rfl|lt
  · let z := y%2^B
    have dz : 2^J ∣ z := by
      rw [Nat.dvd_iff_mod_eq_zero]
      exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)).trans (Nat.mod_eq_zero_of_dvd hy)
    have r : rows k B z = rows k B y := by simp [rows,z]
    have u := fork k B z (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [h _ le_rfl _ dz,h _ le_rfl _ (dvd_add dz (Nat.pow_dvd_pow _ le)),r] at u
    omega
  · exact h _ lt _ hy

theorem down {k J B c : ℕ} (h : Flat k J B c) (le : J ≤ B) : Flat k J J c := by
  induction B, le using Nat.le_induction with
  | base => exact h
  | succ i e ih => exact ih (descend h e)

def ProofAt (k J B c : ℕ) : Prop :=
  ∀ i : Fin (2^(B-J)), forest k B (2^J*i.val) = some c
instance (k J B c : ℕ) : Decidable (ProofAt k J B c) := by
  unfold ProofAt
  infer_instance

theorem plateau {k J B c : ℕ} (le : J ≤ B) (cert : ProofAt k J B c) :
    Flat k J J c := by
  apply down (B:=B) _ le
  intro b hb y hy
  obtain ⟨z,rfl⟩ := hy
  apply whole (cert ⟨z%2^(B-J),Nat.mod_lt _ (Nat.two_pow_pos _)⟩) _ _ hb
  have h := (Nat.mod_modEq z (2^(B-J))).mul_left' (c:=2^J)
  rw [←Nat.pow_add,Nat.add_sub_of_le le] at h
  exact h

end Window.Census
