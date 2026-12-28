import TwoCounters
/- Price of the whole triangular reading. The last exponent is read once,
   then reused in each ordinary row. The coupling may differ at every row. -/
namespace LastColumn
open Narrow

def Recovers {J : Type} (q a p : ℕ) (w : J → ℕ) :=
  ∀ (l m : ℕ) (x y : J → ℕ), p*l ≡ p*m [MOD 2^q] →
     (∀ i, 2^a*x i + w i*l ≡ 2^a*y i + w i*m [MOD 2^q]) →
     l%2=m%2 ∧ ∀ i, x i%2=y i%2

theorem price {J : Type} (index : J) (a c t p : ℕ) (w : J → ℕ)
    (bottom : 2^c ∣ p) (deep : ¬2^(c+1) ∣ p)
    (le : t≤a) (common : ∀ i, 2^t ∣ w i)
    (exact0 : t=a ∨ ∃ i, ¬2^(t+1) ∣ w i) (q : ℕ) :
    Recovers q a p w ↔ max a (c+(a-t)) < q := by
  constructor
  · intro full
    have own : a<q := by
      by_contra! small
      have h := full 0 0 (fun _ => 1) (fun _ => 0) (Nat.ModEq.refl _) (fun i => by
        simp [Nat.ModEq,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 small)])
      have := h.2 index
      simp at this
    apply max_lt own
    by_contra! small
    let x := fun i => w i / 2^t
    have prod (i : J) : 2^t*x i=w i := Nat.mul_div_cancel' (common i)
    have gone : 2^q ∣ p*2^(a-t) := by
      apply dvd_trans (Nat.pow_dvd_pow 2 small)
      rw [pow_add]
      exact Nat.mul_dvd_mul_right bottom _
    have h := full 0 (2^(a-t)) x (fun _ => 0)
      (by simp [Nat.ModEq,Nat.mod_eq_zero_of_dvd gone]) (fun i => by
        simp only [mul_zero,add_zero,zero_add]
        have eq : 2^a*x i=w i*2^(a-t) := by
          calc
            _ = (2^t*2^(a-t))*x i := by rw [←pow_add,Nat.add_sub_of_le le]
            _ = 2^t*x i*2^(a-t) := by ring
            _ = _ := by rw [prod]
        rw [eq])
    rcases exact0 with rfl|⟨i,off⟩
    · simpa using h.1
    · apply off
      have bit := Nat.dvd_of_mod_eq_zero (show x i%2=0 from h.2 i)
      rw [←prod i,pow_succ]
      exact Nat.mul_dvd_mul_left _ bit
  · intro bound l m x y cross rows
    obtain ⟨own,large⟩ := max_lt_iff.mp bound
    have last := pivot (a:=a-t) (by omega : a-t<q)
      (show ¬2^(q-(a-t)) ∣ p from fun bad =>
        deep (dvd_trans (Nat.pow_dvd_pow _ (by omega : c+1≤q-(a-t))) bad)) cross
    refine ⟨last.of_dvd (Nat.pow_dvd_pow _ (by omega : 1≤a-t+1)),?_⟩
    intro i
    obtain ⟨z,hz⟩ := common i
    have saved := ((last.mul_left z).mul_left' (c:=2^t))
    rw [←mul_assoc,←mul_assoc,←hz,←pow_add,show t+(a-t+1)=a+1 by omega] at saved
    have both := (rows i).of_dvd (Nat.pow_dvd_pow _ (by omega : a+1≤q))
    have core := Nat.ModEq.add_right_cancel saved both
    rw [pow_succ] at core
    exact Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos a).ne' core

end LastColumn
namespace Examples
open LastColumn

def eightA : Fin 11 → ℕ := ![4263539441960,4954914488320,4783181135872,5325820592128,6333105242112,4719084306432,6041558319104,6131367936000,6148320002048,2720496418814,8127491801088]
theorem eightA_price (q : ℕ) :
    Recovers q 2 7796796555264 eightA ↔ 19≤q := by
  rw [price 0 2 17 1 7796796555264 eightA (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (Or.inr ⟨9,by decide +kernel⟩)]
  omega

def eightB : Fin 11 → ℕ := ![4973601554656,5408026198016,5002491854852,5620182089728,6622245879808,4921534971908,6696093089788,6450297569280,6395406974978,2872301125629,8334278328320]
theorem eightB_price (q : ℕ) :
    Recovers q 2 8396347670528 eightB ↔ 20≤q := by
  rw [price 0 2 17 0 8396347670528 eightB (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (Or.inr ⟨9,by decide +kernel⟩)]
  omega

def eightC : Fin 11 → ℕ := ![4444551970900,4540240429056,5220492902408,5190135906304,6133138653184,4356579000324,5761437532152,6600598355968,6117371281412,2964878065660,8216919605252]
theorem eightC_price (q : ℕ) :
    Recovers q 2 7687117602816 eightC ↔ 18≤q := by
  rw [price 0 2 17 2 7687117602816 eightC (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (Or.inl rfl)]
  omega

def ten : Fin 14 → ℕ := ![3875700836,6394445824,5421105152,5580554241,3455188992,4372922368,3286466560,5226463232,3309436927,4801691648,5782863872,6746374144,6830129152,3261038591]
theorem ten_price (q : ℕ) :
    Recovers q 0 5653970944 ten ↔ 15≤q := by
  rw [price 0 0 14 0 5653970944 ten (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (Or.inl rfl)]
  omega

def twelve : Fin 17 → ℕ := ![11469505167898,7160820400128,3942774210559,6882966634497,7841946009600,4435802587135,7619538321408,4318155505664,9767739195392,5253658836992,7372758581248,8451918921728,9824671629311,5045846802432,7348792852481,6634340351999,7890346704897]
theorem twelve_price (q : ℕ) :
    Recovers q 0 4924998418432 twelve ↔ 20≤q := by
  rw [price 0 0 19 0 4924998418432 twelve (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (Or.inl rfl)]
  omega

def fourteen : Fin 19 → ℕ := ![2365676861791050,2849822973362176,2371211094917120,3133768479014912,2848819981058046,3304467080413184,2934907999354878,1827636183564288,2797944667373570,3049084277489664,2185983487377406,2572529986174974,3543870897913856,3209707422482432,2426666387243008,1901313478623232,2780919949688830,2533530886209536,2869789605232640]
theorem fourteen_price (q : ℕ) :
    Recovers q 1 3384990196826112 fourteen ↔ 23≤q := by
  rw [price 0 1 22 1 3384990196826112 fourteen (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (Or.inl rfl)]
  omega

def altered : Fin 19 → ℕ := ![2365676861791051,2849822973362176,2371211094917120,3133768479014912,2848819981058046,3304467080413184,2934907999354878,1827636183564288,2797944667373570,3049084277489664,2185983487377406,2572529986174974,3543870897913856,3209707422482432,2426666387243008,1901313478623232,2780919949688830,2533530886209536,2869789605232640]
theorem altered_price (q : ℕ) :
    Recovers q 1 3384990196826112 altered ↔ 24≤q := by
  rw [price 0 1 22 0 3384990196826112 altered (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (Or.inr ⟨0,by decide +kernel⟩)]
  omega

end Examples
