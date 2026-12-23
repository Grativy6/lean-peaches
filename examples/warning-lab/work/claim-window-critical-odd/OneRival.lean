import BalancedOdd

namespace Window.Block
open Window.K Window.Warning

variable {t x n k : ℕ}

theorem as_limit (d : ℕ) (hk : 5≤k) (e : k+1=2^d) :
    2≤d-1 ∧ k=limit (d-1) := by
  have l : 3≤d := by
    by_contra! lt
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤2)
    omega
  exact ⟨by omega,by rw [limit,widthAt,Nat.sub_add_cancel (by omega),←e,Nat.add_sub_cancel]⟩

theorem bigger_limit (hk : 5≤k) (odd : Odd k) (hit : Extra n k)
    (later : n≠2*k+1) (no : ¬n+1∣Nat.lcmUpto k) :
    ∃ t≥5, k=limit t ∧ Live t ∧ n=position t (proposed t) := by
  by_cases all : ∃ d, k+1=2^d
  · obtain ⟨d,e⟩ := all
    obtain ⟨low,eq⟩ := as_limit d hk e
    subst k
    let s := d-1
    obtain ⟨x,_,v,h,f⟩ := outside low hit later no
    have high : 5≤s := by
      by_contra! m
      change s≥2 at low
      change Candidate s x at h
      change Follows s x at f
      rcases (by omega : s=2 ∨ s=3 ∨ s=4) with e|e|e
      · change Extra n (limit s) at hit
        change n≠2*limit s+1 at later
        rw [e] at hit later
        exact later ((seven_iff _).mp hit)
      · rw [e] at h;exact gone15 h v
      · rw [e] at f;exact gone31 f
    exact ⟨s,high,rfl,(ordinary_or_one high hit later).resolve_left no⟩
  exact (no (ordinary _ _ (by omega) odd all hit)).elim

theorem not_ordinary (lo : 5≤t) (pos : 0<x) :
    ¬position t x+1 ∣ Nat.lcmUpto (limit t) := by
  intro h
  rw [positive_position _ pos] at h
  have a : 2^(t+1) ∣ Nat.lcmUpto (limit t) := dvd_trans (dvd_mul_right _ x) h
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
      Nat.factorization_lcmUpto _ Nat.prime_two] at a
  have nz : limit t≠0 := by have := room_first (by omega : 2≤t);omega
  have bad := (Nat.le_log_iff_pow_le (by decide : 1<2) nz).mp a
  change widthAt t≤limit t at bad
  have := limit_succ t
  omega

theorem outside_iff (lo : 5≤t) :
    (∃ n, Extra n (limit t) ∧ n≠2*limit t+1 ∧ ¬n+1∣Nat.lcmUpto (limit t)) ↔
    Live t ∧ Extra (position t (proposed t)) (limit t) := by
  constructor
  · rintro ⟨m,h,late,no⟩
    obtain ⟨u,rfl⟩ := (ordinary_or_one lo h late).resolve_left no
    exact ⟨u,h⟩
  · rintro ⟨yes,h⟩
    have big : 2≤radix t := Nat.pow_le_pow_right (by decide : 0<2)
      (show 1≤separation t by unfold separation;have := room_first (by omega : 2≤t);omega)
    have high : 2<proposed t := by
      have := Nat.le_mul_of_pos_right (radix t) yes.2.2.pos
      unfold proposed;omega
    have v := Nat.mul_lt_mul_of_pos_left high (width_pos t)
    have a := positive_position t (by omega : 0<proposed t)
    have c := limit_succ t
    exact ⟨_,h,by omega,not_ordinary lo (by omega)⟩

theorem exception_is_real : Extra 23 3 ∧ ¬24∣Nat.lcmUpto 3*2 :=
  ⟨(power_iff _ _).mpr ⟨by decide,11,by
    rw [show ways 23 3=(along 23 3).2 by rw [along_exact]]
    decide +kernel⟩,by decide +kernel⟩

end Window.Block
