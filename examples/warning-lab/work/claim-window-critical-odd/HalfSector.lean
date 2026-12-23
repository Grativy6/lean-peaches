import SeparationOdd

namespace Window.Block
open Window.K Window.Warning

variable {t n x : ℕ}

theorem limit_odd (t : ℕ) : Odd (limit t) := by
  have := limit_succ t
  rw [widthAt,Nat.pow_succ'] at this
  exact ⟨2^t-1,by omega⟩

theorem big_limit (p : 0<t) : 3≤limit t := by
  have := limit_large t p
  omega

theorem four_available (p : 0<t) (h : Extra n (limit t)) :
    n+1 ∣ Nat.lcmUpto (limit t)*4 :=
  (optimal_odd _ _ (big_limit p) (limit_odd t)).mpr (fun _ => dvd_refl _) n h

theorem enough_zeros (k n : ℕ) (hit : Extra n k) : 2^(2*k)∣ways n k := by
  have h := ways_mono_runs k _ _ (lower_half _ _ hit)
  obtain ⟨_,b,e⟩ := (power_iff ..).mp hit
  rw [(odd_half k).1,e] at h
  rw [e]
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h)

theorem eligible (p : 0<t) (h : Extra n (limit t)) (hx : n+1=widthAt t*x) :
    Candidate t x := by
  have v := four_available p h
  rw [mul_comm, hx] at v
  have e : position t x=n := by unfold position;omega
  exact ⟨Nat.pos_of_ne_zero (by intro z;rw [z,mul_zero] at hx;omega),
    v,by rw [e];exact enough_zeros _ _ h⟩

theorem two_eligible (p : 0<t) : Candidate t 2 :=
  eligible p (halfway _) (by rw [←limit_succ];omega)

theorem even_unique (lo : 3≤t) (h : Candidate t x) (even : Even x) : x=2 :=
  unique_parity lo h (two_eligible (by omega)) (even.add (by decide))

theorem aligned (lo : 2≤t) (dv : 2*widthAt t ∣ n+1) :
    Extra n (limit t) ↔ n=2*limit t+1 := by
  refine ⟨?_,fun e => e.symm ▸ halfway _⟩
  intro hit
  rcases Nat.eq_or_lt_of_le lo with e|e
  · subst t
    exact (seven_iff n).mp hit
  obtain ⟨x,h⟩ := dv
  rw [mul_comm 2,mul_assoc] at h
  have u := even_unique e (eligible (by omega) hit h) (even_two_mul _)
  rw [u,←limit_succ] at h
  omega

theorem odd_unique (lo : 3≤t) (h : Candidate t x) {y : ℕ} (m : Candidate t y)
    (ox : Odd x) (oy : Odd y) : x=y :=
  unique_parity lo h m (by
    have := Nat.odd_iff.mp ox
    have := Nat.odd_iff.mp oy
    rw [Nat.even_iff];omega)

theorem twice_needed (lo : 2≤t) (hit : Extra n (limit t))
    (other : n≠2*limit t+1) :
    n+1∣Nat.lcmUpto (limit t)*2 := by
  let L := Nat.lcmUpto (limit t)
  have dv : n+1 ∣ L*4 := four_available (by omega) hit
  have gone : ¬2*widthAt t∣n+1 := fun v => other ((aligned lo v).mp hit)
  have max : (n+1).factorization 2≤t+1 := by
    by_contra! high
    apply gone
    rw [widthAt,←pow_succ',Nat.prime_two.pow_dvd_iff_le_factorization (by omega)]
    exact high
  have eq : L.factorization 2=t := by
    rw [show L=Nat.lcmUpto (limit t) from rfl,Nat.factorization_lcmUpto _ Nat.prime_two]
    have e : 2^t≤limit t := by
      have := Nat.two_pow_pos t
      have h := limit_succ t
      rw [widthAt,pow_succ'] at h
      omega
    have small : limit t<2^(t+1) := by have h := limit_succ t;rw [widthAt] at h;omega
    exact Nat.log_eq_of_pow_le_of_lt_pow e small
  have nz : L≠0 := Nat.lcmUpto_ne_zero _
  change n+1∣L*2
  rw [←Nat.factorization_le_iff_dvd (by omega) (mul_ne_zero nz (by decide))]
  rw [←Nat.factorization_le_iff_dvd (by omega) (mul_ne_zero nz (by decide))] at dv
  intro q
  have h := dv q
  rw [Nat.factorization_mul nz (by decide),Finsupp.add_apply]
  rw [Nat.factorization_mul nz (by decide),Finsupp.add_apply] at h
  by_cases e : q=2
  · rw [e,eq,Nat.prime_two.factorization_self];exact max
  · rw [show (4:ℕ)=2^2 by decide,Nat.prime_two.factorization_pow,Finsupp.single_apply,
      ite_eq_right (Ne.symm e),add_zero] at h
    exact h.trans (Nat.le_add_right _ _)

end Window.Block
