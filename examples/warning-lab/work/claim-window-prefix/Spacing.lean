import Ends
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Meters Window.Growing
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}
variable {g h c W v j' D : ℕ}

/-- One fixed split. Keep at most k/2 low bits and spend the rest on the front. -/
def highPart (k W b : ℕ) := min b (W-baseBits k)
def lowPart (k W b : ℕ) := min (baseBits k) (min b W)

def Close (k W b : ℕ) :=
  ∃ n, Front k (highPart k W b) n b ∧ 2^lowPart k W b ∣ ways n k

def Covered (k a h c b : ℕ) := Close k (a*b/h-c) b

theorem split_budget (k W b : ℕ) : highPart k W b+lowPart k W b≤W := by
  unfold highPart lowPart;omega

theorem counts_hit (k W : ℕ) (late : k<n) (eq : ways n k=2^b) : Close k W b :=
  ⟨n,hit_front late eq (min_le_left ..),by
    rw [eq];exact Nat.pow_dvd_pow 2 ((min_le_right ..).trans (min_le_left ..))⟩

theorem counts_echo (w : Imitates Q k b W) : Close k W b := by
  obtain ⟨n,_,e⟩ := w _ _ (split_budget k W b)
  have lo := e.2.2.2.2.2.1
  have dv : 2^lowPart k W b ∣ 2^b :=
    Nat.pow_dvd_pow 2 ((min_le_right ..).trans (min_le_left ..))
  exact ⟨n,echo_front e,Nat.modEq_zero_iff_dvd.mp (lo.trans (Nat.modEq_zero_iff_dvd.mpr dv))⟩

def floorAt (k h c : ℕ) :=
  beginAt k 0 + h*(Cost k 0+c)

theorem begun (k g : ℕ) : beginAt k g ≤ beginAt k 0+g := by
  unfold beginAt
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  rw [pow_add]
  generalize (Window.Turn.threshold k).natAbs = v
  generalize (Window.Turn.cost k).natAbs = y
  rw [pow_zero,mul_one]
  have key := Nat.le_pow_clog (by decide : 1<2) (max v (4*y))
  apply max_le
  · exact (le_max_left _ _).trans (key.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g)))
  rw [mul_assoc,mul_comm (2^g),←mul_assoc]
  exact Nat.mul_le_mul_right _ ((le_max_right ..).trans key)

theorem price_growth (k g : ℕ) : Cost k g = Cost k 0+g := by unfold Cost;omega


theorem surplus (den : 0<h) (fast : h<a*k) (bands : h≤(a*k-h)*D)
    (near : floorAt k h c+D*g≤b/k) :
    beginAt k g≤b/k ∧ Cost k g≤b/k ∧ b/k+Cost k g≤a*b/h-c := by
  let y := b/k
  have ph : 0<D := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at bands;omega
  have bound := Nat.le_mul_of_pos_left g ph
  have cheap := Nat.le_mul_of_pos_left (Cost k 0+c) den
  unfold floorAt at near
  have M : (Cost k 0+g+c)*h≤(a*k-h)*y := by
    have t := Nat.mul_le_mul_left (a*k-h)
      (show h*(Cost k 0+c)+D*g≤y from by dsimp [y];omega)
    have u := Nat.le_mul_of_pos_left (h*(Cost k 0+c)) (show 0<a*k-h by omega)
    have v := Nat.mul_le_mul_right g bands
    exact le_trans (by nlinarith only [u,v]) t
  have bonus : y+Cost k 0+g+c≤a*b/h := by
    apply (Nat.le_div_iff_mul_le den).mpr
    have t := Nat.mul_le_mul_left a (Nat.mul_div_le b k)
    have u := Nat.mul_le_mul_right y fast.le
    change a*(k*y)≤a*b at t
    rw [Nat.sub_mul] at M
    have help : (Cost k 0+g+c)*h+h*y ≤ a*k*y := by omega
    nlinarith only [t,help]
  rw [price_growth]
  exact ⟨(begun k g).trans (by omega),by omega,by change y+_≤_;omega⟩

theorem budget_front (hk : 2≤k) (den : 0<h) (fast : h<a*k) (bands : h≤(a*k-h)*D)
    (near : floorAt k h c+D*g≤b/k)
    (one : Covered k a h c b) : ∃ n L, Front k L n b ∧
    askHigh k g b ≤ L ∧ 2^baseBits k ∣ ways n k := by
  obtain ⟨n,fr,dv⟩ := one
  obtain ⟨_,small,paid⟩ := surplus den fast bands near
  have two : 2*(b/k)≤b := (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le b k)
  unfold Cost at small paid
  refine ⟨n,_,fr,?_,?_⟩
  · unfold askHigh highPart;omega
  unfold lowPart at dv
  rw [min_eq_left (by omega : baseBits k ≤ min b (a*b/h-c))] at dv
  exact dv

/-- Two successes on the same residue track must separate by a constant fraction. -/
theorem spaced (hk : 2≤k) (den : 0<h) (fast : h<a*k)
    (bands : h≤(a*k-h)*D) (long : jump k≤g)
    (one : Covered k a h c b) (two : Covered k a h c (b+k*g)) :
    b/k<floorAt k h c+D*g := by
  by_contra! near
  have grow : b/k≤(b+k*g)/k := Nat.div_le_div_right (by omega)
  have start := (surplus den fast bands near).1
  obtain ⟨_,_,fr,req,_⟩ := budget_front hk den fast bands near one
  obtain ⟨_,_,fr',req',dv⟩ := budget_front hk den fast bands (near.trans grow) two
  exact forbidden_pair hk fr fr' start req req' long rfl dv

theorem jump_pos (k : ℕ) : 0<jump k := by unfold jump;split <;> omega

theorem track (hk : 2≤k) (den : 0<h) (fast : h<a*k)
    (bands : h≤(a*k-h)*D) (lt : b<v)
    (same : b%(k*jump k)=v%(k*jump k))
    (one : Covered k a h c b) (two : Covered k a h c v) :
    b/k < floorAt k h c+D*(v/k-b/k) := by
  obtain ⟨j,gap⟩ := (Nat.modEq_iff_dvd' lt.le).mp (show b ≡ v [MOD k*jump k] from same)
  have pos : 0<j := by by_contra! off;rw [show j=0 by omega,mul_zero] at gap;omega
  rw [Nat.mul_assoc] at gap
  have val : v=b+k*(jump k*j) := by omega
  subst v
  rw [Nat.add_mul_div_left _ _ (by omega : 0<k),Nat.add_sub_cancel_left]
  exact spaced hk den fast bands (Nat.le_mul_of_pos_right _ pos) one two

end Window.Prefix
