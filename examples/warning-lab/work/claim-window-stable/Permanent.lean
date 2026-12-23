import Census
namespace Window.Census
open Finset Window.K Window.Samples Window.Cover Window.Warning

def closeAt (k m a r b y d : ℕ) :=
  let A := (along r k).2
  let D := (along (r+stride m a) k).2 - A
  let v := min (min b (2*a+2)) d
  if D%2^v = 0 ∧ A%2^v ≠ y%2^v then some 0
  else if a ≤ d ∧ d ≤ 2*a ∧ d ≤ b ∧ D%2^(d+1) = 2^d then
    some (if A%2^d = y%2^d then 2^(d-a) else 0)
  else none

theorem no_match {k m a r b y v : ℕ} (hi : k < 2*2^m) (lo : v ≤ 2*a+2)
    (tiny : 2^v ∣ slope k r (stride m a)) (miss : ways r k%2^v ≠ y%2^v)
    (enough : v ≤ b) : count k m a r b y = 0 := by
  apply sum_eq_zero
  intro t _
  unfold yes
  rw [ite_eq_right]
  intro h
  apply miss
  have c : ways (r+stride m a*t) k ≡ y [MOD 2^b] := h
  have d := ((two_readings _ _ _ r t hi).of_dvd (Nat.pow_dvd_pow 2 lo)).trans
    (c.of_dvd (Nat.pow_dvd_pow _ enough))
  have q : forecast k r (stride m a) t ≡ ways r k [MOD 2^v] := by
    have p := (Nat.modEq_zero_iff_dvd.mpr tiny).mul_left t
    rw [Nat.mul_zero] at p
    exact (p.add_left (ways r k)).trans (by rw [Nat.add_zero])
  exact q.symm.trans d

-- The proposed d need not be trusted. Both exits check precisely the
-- information they spend. A missed certificate leaves the branch open.
theorem closed {k m a r B y d c : ℕ} (hi : k < 2*2^m)
    (ok : closeAt k m a r B y d = some c) (b x : ℕ)
    (enough : B ≤ b) (agree : y ≡ x [MOD 2^B]) : count k m a r b x = c := by
  let v := min (min B (2*a+2)) d
  have le : v ≤ B := by unfold v;omega
  simp only [closeAt,along_exact] at ok
  split at ok
  · rename_i cond
    have same : y%2^v=x%2^v := agree.of_dvd (Nat.pow_dvd_pow _ le)
    have miss : ways r k%2^v≠x%2^v := fun h => cond.2 (h.trans same.symm)
    rw [←Option.some.inj ok]
    exact no_match hi (by omega) (Nat.dvd_of_mod_eq_zero cond.1) miss (by omega)
  split at ok
  · rename_i cond
    obtain ⟨low,cap,l,e⟩ := cond
    have stable : Stable k m a r d := by
      have lt := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : d<d+1)
      exact ⟨cap,Eq.trans e (Nat.mod_eq_of_lt lt).symm⟩
    have same : y%2^d=x%2^d := agree.of_dvd (Nat.pow_dvd_pow _ l)
    rw [←Option.some.inj ok,live_count stable hi _ _ (by omega) low,same]
  · contradiction

def check (k m a r B y : ℕ) :=
  let D := (along (r+stride m a) k).2-(along r k).2
  closeAt k m a r B y D.trailingZeros

def combine (x y : Option ℕ) : Option ℕ :=
  match x,y with
  | some u,some v => some (u+v)
  | _,_ => none

def tree (k m B y : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,a,r => check k m a r B y
  | f+1,a,r =>
    match check k m a r B y with
    | some c => some c
    | none => combine (tree k m B y f (a+1) r) (tree k m B y f (a+1) (r+stride m a))

theorem combine_eq {x y : Option ℕ} {z : ℕ} (h : combine x y = some z) :
    ∃ u v, x=some u ∧ y=some v ∧ z=u+v := by
  cases x <;> cases y <;> simp_all [combine,eq_comm]

theorem certified {k m B y f a r c : ℕ} (hi : k < 2*2^m)
    (limit : a+f ≤ B) (ok : tree k m B y f a r = some c)
    (b x : ℕ) (enough : B ≤ b) (agree : y ≡ x [MOD 2^B]) :
    count k m a r b x = c := by
  induction f generalizing a r c with
  | zero =>
    rw [tree,check] at ok
    exact closed hi ok b x enough agree
  | succ f ih =>
    rw [tree] at ok
    split at ok
    · rename_i z h
      rw [←Option.some.inj ok]
      exact closed hi (show closeAt _ _ _ _ _ _ _ = some z from h) b x enough agree
    · obtain ⟨u,v,l,r',eq⟩ := combine_eq ok
      rw [divide _ _ _ _ _ _ (by omega),ih (by omega) l,ih (by omega) r',eq]

end Window.Census
