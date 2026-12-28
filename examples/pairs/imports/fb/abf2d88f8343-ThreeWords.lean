import Slots46
import NearMiss

/- The three projections suffice for all short rows. They are checked
   computationally in sheet.py and also follow from the older finite theorem. -/
namespace ThreeWords
open Window.K Window.Warning Window.FalseRows Window.Samples Window.Roots Window.Missing
set_option exponentiation.threshold 150000

def top : ℕ := 16982
def strictMiss (x : ℕ) :=
  x≤46 ∨ x=93 ∨ ∃ p : ℕ, 2^p < ways x 46 ∧ ways x 46 < 2^(p+1)
def checkedAt (z w : ℕ) := strictMiss (z % 2^w)
def entry (r v z : ℕ) :=
  z<2^top ∧ z%2^13=r ∧ 2^(v+(top-13)) ∣ ways z 46 ∧
  checkedAt z 16 ∧ checkedAt z 377 ∧ checkedAt z top
def sheet := ∀ r v, cell r v → ∃ z, entry r v z

def route (a b : ℕ) :=
  13≤a ∧ a+3≤92 ∧ a<b ∧ b+3≤46*(a-7) ∧ b<top ∧ top+3≤46*(b-7)

theorem short : route 16 377 := by unfold route;decide
theorem least {a b : ℕ} (h : route a b) : 16≤a ∧ 377≤b := by
  unfold route top at h
  omega
theorem two {a : ℕ} (h : a+3≤92) : 46*(a-7)<top+3 := by unfold top;omega

variable {x r v z w d : ℕ}

lemma size (p : Extra x 46) (bound : d≤46*(x.log2-7)) : 2^d ∣ ways x 46 := by
  obtain ⟨lt,b,e⟩ := (power_iff _ _).mp p
  have h := (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : x≠0)) 46).trans
    (Window.Difference.growth x 46 (by have := lower_half _ _ p;omega))
  rw [←pow_mul,e,←pow_add,Nat.mul_comm x.log2] at h
  have pay := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  rw [show Window.Difference.cost 46=322 by decide] at pay
  rw [e]
  exact Nat.pow_dvd_pow 2 (by omega)

lemma impossible (p : Extra x 46) (bad : strictMiss x) : x=93 := by
  obtain ⟨lt,b,q⟩ := (power_iff _ _).mp p
  rcases bad with a|a|⟨j,h,k⟩
  · omega
  · exact a
  rw [q] at h k
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp k
  omega

lemma same_at (c : cell r v) (hx : x%2^13=r) (hz : z%2^13=r) (lo : 13≤w)
    (dx : 2^(v+(w-13)) ∣ ways x 46) (dz : 2^(v+(w-13)) ∣ ways z 46) :
    x%2^w=z%2^w := by
  have h := (translated c hx hz (w-13)).mp
    ((Nat.mod_eq_zero_of_dvd dx).trans (Nat.mod_eq_zero_of_dvd dz).symm)
  rwa [Nat.add_sub_of_le lo] at h

lemma use_word (c : cell r v) (data : entry r v z) (atx : x%2^13=r)
    (p : Extra x 46) (lo : 13≤w) (hi : w≤top) (len : x.log2<w)
    (paid : 2^(w+3) ∣ ways x 46) (ok : checkedAt z w) : x=93 := by
  obtain ⟨_,a,deep,_⟩ := data
  have cap := (unpack c).2.1
  have cut := same_at c atx a lo (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) paid)
    (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) deep)
  have small : x<2^w := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) len)
  rw [Nat.mod_eq_of_lt small] at cut
  apply impossible p
  rwa [cut]

theorem earlier (input : sheet) (hit : Extra x 46) (young : x.log2<top) : x=93 := by
  have pay := halfway_divides _ _ hit
  obtain ⟨v,c⟩ := deep_cell x (dvd_trans (Nat.pow_dvd_pow 2 (by decide)) pay)
  obtain ⟨z,e⟩ := input _ _ c
  obtain ⟨a,b,f⟩ := e.2.2.2
  by_cases first : x.log2<16
  · exact use_word c e rfl hit (by decide) (by decide) first
      (dvd_trans (Nat.pow_dvd_pow 2 (by decide)) pay) a
  by_cases middle : x.log2<377
  · exact use_word c e rfl hit (by decide) (by decide) middle (size hit (by omega)) b
  exact use_word c e rfl hit (by decide) le_rfl young (size hit (by unfold top;omega)) f

lemma label (z w : ℕ) (small : w≤top) : checkedAt z w := by
  let x := z%2^w
  change strictMiss x
  by_cases sat : x≤46
  · exact Or.inl sat
  by_cases known : x=93
  · exact Or.inr (Or.inl known)
  have limited : x<2^131075 := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (Nat.pow_le_pow_right (by decide) (small.trans (by decide)))
  have nz := Window.K.positive x 46
  refine Or.inr (Or.inr ⟨(ways x 46).log2,?_,Nat.lt_log2_self⟩)
  apply lt_of_le_of_ne (Nat.log2_self_le nz.ne')
  intro e
  exact known ((finite46 x limited).mp ((power_iff _ _).mpr ⟨by omega,_,e.symm⟩))

theorem supplied : sheet := by
  intro r v c
  obtain ⟨x,hit⟩ := reached c (top-13)
  let z := address r x % 2^top
  have small : z<2^top := Nat.mod_lt _ (Nat.two_pow_pos top)
  have same : address r x % 2^top = z%2^top := (Nat.mod_eq_of_lt small).symm
  have bit := low c x
  have lowZ := (low_places (by decide : 13≤top) same).symm.trans bit
  refine ⟨z,small,lowZ,?_,label z 16 (by decide),label z 377 (by decide),label z top le_rfl⟩
  have eq := (translated c bit lowZ (top-13)).mpr same
  rw [Nat.dvd_iff_mod_eq_zero,←eq]
  exact Nat.mod_eq_zero_of_dvd hit

end ThreeWords
