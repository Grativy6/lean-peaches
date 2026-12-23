import LinearClass
namespace Window.Samples
open Window.K Window.Warning

/-- A successful test prescribes e low bits of t, beginning at r+Q*t.
    With e = 0 all t survive. None means no t survives. -/
def route (k m a r b : ℕ) : Option (ℕ × ℕ) :=
  let M := 2^b
  let A := (along r k).2
  let D := (along (r+stride m a) k).2-A
  if A%(M.gcd D) = 0 then
    some (phase M A D,(spacing M D).log2)
  else none

theorem route_spec (k m a r b t : ℕ) (hi : k < 2*2^m) (limit : b ≤ 2*a+2) :
    2^b ∣ ways (r+stride m a*t) k ↔
    ∃ u e, route k m a r b = some (u,e) ∧ t%2^e = u := by
  let A := ways r k
  let D := slope k r (stride m a)
  let M := 2^b
  have eq : A+D*t ≡ ways (r+stride m a*t) k [MOD M] := by
    rw [Nat.mul_comm D t]
    exact (two_readings _ _ _ _ _ hi).of_dvd (Nat.pow_dvd_pow _ limit)
  have repr : route k m a r b = if M.gcd D ∣ A then
      some (phase M A D,(spacing M D).log2) else none := by
    simp only [route,along_exact,A,D,M,slope,Nat.dvd_iff_mod_eq_zero]
  have same : 2^b ∣ ways (r+stride m a*t) k ↔ M ∣ A + D*t := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
    exact (congrArg (· = 0) (Eq.symm eq)).to_iff
  rw [same,linear_iff M _ _ _ (Nat.two_pow_pos b),repr]
  split
  · rename_i d
    have h := spacing_pow b D
    change spacing M D = _ at h
    constructor
    · exact fun ht => ⟨_,_,rfl,by rw [←h];exact ht.2⟩
    · rintro ⟨u,e,f,g⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj f)
      exact ⟨d,by rwa [h]⟩
  · simp_all

theorem route_unique (k m a r b u e : ℕ) (hi : k < 2*2^m) (limit : b ≤ 2*a+2)
    (path : route k m a r b = some (u,e)) (t : ℕ) :
    2^b ∣ ways (r+stride m a*t) k ↔ t%2^e = u := by
  rw [route_spec _ _ _ _ _ _ hi limit]
  constructor
  · rintro ⟨x,y,h,g⟩
    have eq := Option.some.inj (h.symm.trans path)
    cases eq
    exact g
  · exact fun ht => ⟨u,e,path,ht⟩

theorem route_bound {k m a r b u e : ℕ} (path : route k m a r b = some (u,e)) :
    u < 2^e := by
  unfold route at path
  dsimp only at path
  split at path
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj path)
    rw [←spacing_pow]
    exact phase_small _ _ _ (Nat.two_pow_pos b)
  · contradiction

theorem route_empty (k m a r b : ℕ) (hi : k < 2*2^m) (limit : b ≤ 2*a+2) :
    route k m a r b = none ↔ ∀ t, ¬2^b ∣ ways (r+stride m a*t) k := by
  constructor
  · intro h t
    rw [route_spec _ _ _ _ _ _ hi limit,h]
    simp
  · intro h
    cases v : route k m a r b with
    | none => rfl
    | some val =>
      obtain ⟨u,e⟩ := val
      exact (h u ((route_unique _ _ _ _ _ _ _ hi limit v u).mpr (Nat.mod_eq_of_lt (route_bound v)))).elim

-- Ask for as many digits as both the slope and the current size justify.
-- This threshold grows even on even allowances with no known last row.
def bits (k a r : ℕ) := min (width (along r k).2) (2*a+2)

theorem necessary {k r q t : ℕ} (a : ℕ) (hit : Extra (r+q*t) k) :
    2^bits k a r ∣ ways (r+q*t) k := by
  obtain ⟨_,e,h⟩ := (power_iff _ _).mp hit
  have le := ways_mono_runs k r (r+q*t) (by omega)
  rw [h] at le ⊢
  rw [bits,along_exact]
  exact Nat.pow_dvd_pow _ ((min_le_left _ _).trans ((width_iff _ _).mpr le))

theorem retain {k m a r t : ℕ} (hi : k < 2*2^m)
    (hit : Extra (r+stride m a*t) k) :
    ∃ u e, route k m a r (bits k a r) = some (u,e) ∧ t%2^e = u :=
  (route_spec _ _ _ _ _ _ hi (min_le_right _ _)).mp (necessary a hit)

-- These digits are the full information forced by the divisibility
-- observation alone. Two compatible rows already differ at digit e.
theorem first_free {k m a r b u e : ℕ} (hi : k < 2*2^m) (limit : b ≤ 2*a+2)
    (path : route k m a r b = some (u,e)) :
    2^b ∣ ways (r+stride m a*u) k ∧
    2^b ∣ ways (r+stride m a*(u+2^e)) k ∧
    u%2^(e+1) ≠ (u+2^e)%2^(e+1) := by
  have small := route_bound path
  have h := route_unique _ _ _ _ _ _ _ hi limit path
  refine ⟨(h _).mpr (Nat.mod_eq_of_lt small), (h _).mpr ?_,?_⟩
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt small]
  · have pos := Nat.two_pow_pos e
    rw [Nat.pow_succ,Nat.mod_eq_of_lt (by omega : u < 2^e*2),
      Nat.mod_eq_of_lt (by omega : u+2^e < 2^e*2)]
    omega

end Window.Samples
