import LowGuard

namespace Window.Growing
open Window.Meters

-- Each split may choose its own witness. Leading bits exclude the leading one.
def Covers (k m b W : ℕ) : Prop :=
  ∀ L d : ℕ, L+d≤W → ∃ n, Echo k (2^d*m) L n b

def Cost (k g : ℕ) := k.log2+g+7+baseBits k

variable {k m b c g t a h C W : ℕ}

theorem down {V : ℕ} (le : V≤W) (ok : Covers k m b W) : Covers k m b V :=
  fun L d cap => ok L d (cap.trans le)

theorem one_budget (hm : 0<m) :
    Covers 1 m b W ↔ W+m.log2<b := by
  constructor
  · intro all
    have h := (sharp_split hm).mp (all W 0 (by omega))
    omega
  · intro l L d cap
    apply (sharp_split hm).mpr
    omega

theorem low_budget (hk : 0<k) (hm : Odd m) (room : W+charge k m≤b/k) :
    Covers k m b W ↔ Attainable k m b := by
  have size (L d : ℕ) (bound : L+d ≤ W) : Room k m b L d := by
    rw [Room,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hk).mp (by omega)
  constructor
  · exact fun e => (attainable_iff hk hm (size W 0 (by omega))).mp (e W 0 (by omega))
  · exact fun e L d l => enough hk hm (size L d l) e

theorem edge (hk : 2≤k) (m : ℕ) (late : beginAt k g≤b/k)
    (long : jump k≤g) (pair : c=b+k*g) (big : baseBits k≤c) :
    ¬Covers k m b (b/k+Cost k g) ∨ ¬Covers k m c (c/k+Cost k g) := by
  have use (v : ℕ) : askHigh k g v+baseBits k≤v/k+Cost k g := by
    unfold askHigh Cost
    omega
  rcases forced_miss hk late le_rfl le_rfl long pair big m with bad|bad
  · exact Or.inl (fun cover => bad (cover _ _ (use b)))
  · exact Or.inr (fun cover => bad (cover _ _ (use c)))

-- The word "always" quantifies over the exponent progression and every
-- allocation of the total budget between its two ends.
def Always (k m t a h : ℕ) : Prop :=
  ∃ C B : ℕ, ∀ b, B≤b → t∣b → Covers k m b (a*b/h-C)

theorem all_residues_rate (hk : 0<k) (hm : Odd m) (available : ∀ b, t∣b → Attainable k m b)
    (den : 0<h) (slope : a*k≤h) : Always k m t a h := by
  refine ⟨charge k m,k*charge k m,?_⟩
  intro b late step
  have small : charge k m≤b/k :=
    (Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm])
  have bound : a*b/h≤b/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    apply (Nat.le_of_mul_le_mul_left _ den)
    have v := Nat.mul_le_mul_right k (Nat.div_mul_le_self (a*b) h)
    have u := Nat.mul_le_mul_right b slope
    nlinarith only [v,u]
  rw [low_budget hk hm (by omega)]
  exact available _ step

theorem available_multiples (k : ℕ) (cycle_ok : 2^t ≡ 1 [MOD m])
    (b : ℕ) (step : t∣b) : Attainable k m b := by
  obtain ⟨r,e⟩ := step
  rw [e]
  simpa only [Nat.zero_add] using accepted_multiples cycle_ok (Nat.zero_le k) r

theorem too_much (hk : 0<k) (den : 0<h) (fast : h<a*k)
    (big : h*(W+C)≤b) :
    k*b/k+W ≤ a*(k*b)/h-C := by
  rw [Nat.mul_div_cancel_left _ hk]
  have gap := Nat.mul_le_mul_right b (show h+1≤a*k by omega)
  have r : b+W+C≤a*(k*b)/h := by
    rw [Nat.le_div_iff_mul_le den]
    nlinarith only [gap,big]
  omega

theorem above_rate (hk : 2≤k) (period : 0<t) (den : 0<h) (fast : h<a*k) :
    ¬Always k m t a h := by
  rintro ⟨c,B,all⟩
  let g := t*jump k
  let A := B+beginAt k g+baseBits k+h*(Cost k g+c)
  let x := t*A
  have large : A≤x := Nat.le_mul_of_pos_left A period
  have long : jump k≤g := Nat.le_mul_of_pos_left _ period
  have pos : 0<k := by omega
  have atBoth (i : ℕ) (big : A ≤ i) (step : t ∣ i) : Covers k m (k*i) (k*i/k+Cost k g) := by
    have high := Nat.le_mul_of_pos_left i pos
    have amount := too_much pos den fast (W:=Cost k g) (C:=c)
      (by unfold A at big;omega : h*(Cost k g+c) ≤ i)
    exact down amount (all _ (by unfold A at big;omega) (dvd_mul_of_dvd_right step _))
  have l := atBoth x large (dvd_mul_right t A)
  have r := atBoth (x+g) (by omega) (dvd_add (dvd_mul_right t A) (dvd_mul_right t (jump k)))
  have lm : beginAt k g≤k*x/k := by rw [Nat.mul_div_cancel_left _ pos];unfold A at large;omega
  have csize : baseBits k≤k*(x+g) := by
    have := Nat.le_mul_of_pos_left (x+g) pos
    unfold A at large;omega
  exact (edge hk m lm long (Nat.mul_add k x g) csize).elim (fun bad => bad l) (fun bad => bad r)

theorem one_too_fast (hm : 0<m) (period : 0<t) (den : 0<h) (fast : h<a*1) :
    ¬Always 1 m t a h := by
  rintro ⟨c,B,all⟩
  let x := t*(B+h*c)
  have big : B+h*c≤x := Nat.le_mul_of_pos_left _ period
  have r := (one_budget hm).mp (all x (by omega) (dvd_mul_right _ _))
  have more := too_much (by decide : 0<1) den fast (W:=0) (C:=c) (by rw [zero_add];omega : h*(0+c)≤x)
  simp only [one_mul,Nat.div_one,Nat.add_zero] at more
  omega

theorem exact_rate (hk : 0<k) (hm : Odd m) (period : 0<t)
    (cycle_ok : 2^t ≡ 1 [MOD m]) (den : 0<h) :
    Always k m t a h ↔ a*k≤h := by
  refine ⟨fun law => le_of_not_gt fun fast => ?_,all_residues_rate hk hm (available_multiples k cycle_ok) den⟩
  by_cases one : k=1
  · subst k
    exact one_too_fast hm.pos period den fast law
  exact above_rate (by omega : 2≤k) period den fast law

end Window.Growing
