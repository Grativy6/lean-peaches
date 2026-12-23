import Resolution
namespace Window.Amp

-- The reader sees a common residue and a private label of its choice.
-- Correctness is requested for every integer in the stated interval.
def Enough (k n a m : ℕ) :=
  ∃ encode : ℕ → Fin m, ∀ x y, Near k n x → Near k n y →
    x ≡ y [MOD spacing k n a] → encode x=encode y → x=y

def layer (k n a x : ℕ) := (x-(top k n+1))/spacing k n a

theorem recover {k n a x y : ℕ} (hx : Near k n x) (hy : Near k n y)
    (same : x ≡ y [MOD spacing k n a]) (eq : layer k n a x=layer k n a y) : x=y := by
  let D := spacing k n a
  let T := top k n+1
  have l : T≤x := hx.1
  have r : T≤y := hy.1
  have h : (x-T)%D=(y-T)%D := Nat.ModEq.sub l r same (Nat.ModEq.refl _)
  have p := Nat.div_add_mod (x-T) D
  have q := Nat.div_add_mod (y-T) D
  change (x-T)/D=(y-T)/D at eq
  rw [eq,h] at p
  omega

theorem capacity {k n a : ℕ} (hk : 0<k) (far : 2*k≤n) (m : ℕ) :
    Enough k n a m ↔ width k n ≤ m * spacing k n a := by
  let T := top k n+1
  let D := spacing k n a
  have dp : 0<D := spacing_pos (by omega : k<n) _
  constructor
  · rintro ⟨encode,ok⟩
    by_contra! deficit
    let x := fun i : Fin (m+1) => T+i.val*D
    have fits (i : Fin (m+1)) : Near k n (x i) := by
      rw [width_rule hk far]
      have t := (Nat.mul_le_mul_right D (Nat.le_of_lt_succ i.isLt)).trans_lt deficit
      unfold x T
      omega
    have inj : Function.Injective (fun i => encode (x i)) := by
      intro i j eq
      have same : x i ≡ x j [MOD D] :=
        (Nat.add_mul_mod_self_right _ _ _).trans (Nat.add_mul_mod_self_right _ _ _).symm
      have u := ok _ _ (fits i) (fits j) same eq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right dp (Nat.add_left_cancel u))
    have h := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fin] at h
    omega
  · intro budget
    have mp : 0<m := by
      have := width_pos hk far
      by_contra! z
      rw [show m=0 by omega,zero_mul] at budget
      omega
    have fits (x : ℕ) (h : Near k n x) : layer k n a x<m := by
      rw [layer,Nat.div_lt_iff_lt_mul dp]
      obtain ⟨l,u⟩ := (width_rule hk far _).mp h
      change width k n≤m*D at budget
      omega
    refine ⟨fun x => ⟨layer k n a x%m,Nat.mod_lt _ mp⟩,?_⟩
    intro x y l r h eq
    apply recover l r h
    have e : layer k n a x%m=layer k n a y%m := congrArg Fin.val eq
    rwa [Nat.mod_eq_of_lt (fits x l),Nat.mod_eq_of_lt (fits y r)] at e

def states (k n a : ℕ) := (width k n-1)/spacing k n a + 1

theorem least_states {k n : ℕ} (hk : 0<k) (far : 2*k≤n) (a m : ℕ) :
    Enough k n a m ↔ states k n a≤m := by
  have p := width_pos hk far
  rw [capacity hk far,states,Nat.succ_le_iff,
    Nat.div_lt_iff_lt_mul (spacing_pos (by omega : k<n) _)]
  omega

theorem bits {k n : ℕ} (hk : 0<k) (far : 2*k≤n) (a b : ℕ) :
    Enough k n a (2^b) ↔ Window.K.width (states k n a)≤b := by
  rw [least_states hk far,Window.K.width_iff]

end Window.Amp
