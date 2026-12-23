import Complement

namespace Window.Block
open Window.K Window.Warning

variable {t x n k : ℕ}

def Live (t : ℕ) := 0<bottom t ∧ bottom t ∣ upper t ∧ Odd (upper t/bottom t)
def proposed (t : ℕ) := 1+radix t*(upper t/bottom t)

theorem single_test (lo : 5≤t) (x : ℕ) :
    Follows t x ↔ Live t ∧ x=proposed t := by
  constructor
  · intro h
    obtain ⟨_,a,b,c,e⟩ := recover h lo
    exact ⟨⟨a,b,c⟩,e⟩
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    refine ⟨⟨bottom t,?_⟩,_,c,rfl⟩
    calc
      pool t = bottom t+radix t*upper t := (Nat.mod_add_div _ _).symm
      _ = proposed t*bottom t := by
        rw [proposed,add_mul,one_mul,mul_assoc,Nat.div_mul_cancel b]

theorem live_small (h : Live t) : bottom t≤upper t := by
  have hz := h.2.2.pos
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (by intro e;rw [e,Nat.zero_div] at hz;omega)) h.2.1

theorem remove_factor (hit : Extra n (limit t)) (lo : 2≤t)
    (later : n≠2*limit t+1) (miss : ¬widthAt t∣n+1) :
    n+1 ∣ Nat.lcmUpto (limit t) := by
  obtain ⟨r,e⟩ := twice_needed lo hit later
  rcases Nat.even_or_odd r with even|odd
  · obtain ⟨a,rfl⟩ := even
    refine ⟨a,Nat.eq_of_mul_eq_mul_right (by decide : 0<2) ?_⟩
    rw [e];ring
  · have dv : widthAt t∣(n+1)*r := by
      rw [←e,←scale_pool,widthAt,pow_succ,mul_right_comm]
      exact dvd_mul_right _ _
    have cop : Nat.Coprime (widthAt t) r := (Nat.coprime_two_left.mpr odd).pow_left _
    exact (miss (cop.dvd_of_dvd_mul_right dv)).elim

theorem outside (lo : 2≤t) (hit : Extra n (limit t))
    (later : n≠2*limit t+1) (miss : ¬n+1∣Nat.lcmUpto (limit t)) :
    ∃ x, n=position t x ∧ Odd x ∧ Candidate t x ∧ Follows t x := by
  have h : widthAt t∣n+1 := by
    by_contra ne
    exact miss (remove_factor hit lo later ne)
  obtain ⟨x,e⟩ := h
  have odd : Odd x := by
    rcases Nat.even_or_odd x with even|odd
    · obtain ⟨v,f⟩ := even
      have q : 2*widthAt t∣n+1 := ⟨v,by rw [e,f];ring⟩
      exact (later ((aligned lo q).mp hit)).elim
    · exact odd
  have c := eligible (by omega) hit e
  exact ⟨x,by unfold position;omega,odd,c,c.follows lo odd⟩

theorem ordinary_or_one (lo : 5≤t) (hit : Extra n (limit t))
    (later : n≠2*limit t+1) :
    n+1∣Nat.lcmUpto (limit t) ∨ (Live t ∧ n=position t (proposed t)) := by
  by_cases h : n+1∣Nat.lcmUpto (limit t)
  · exact Or.inl h
  obtain ⟨x,e,_,_,a⟩ := outside (by omega) hit later h
  obtain ⟨gate,rfl⟩ := (single_test lo _).mp a
  exact Or.inr ⟨gate,e⟩

theorem ordinary_if (lo : 5≤t) (no : ¬Live t) (hit : Extra n (limit t))
    (later : n≠2*limit t+1) : n+1 ∣ Nat.lcmUpto (limit t) :=
  (ordinary_or_one lo hit later).resolve_right (fun h => no h.1)

theorem even_divisor (low : 5≤k) (odd : Odd k) (hit : Extra n k)
    (later : n≠2*k+1) : n+1∣Nat.lcmUpto k*2 := by
  by_cases high : ∃ d, k+1=2^d
  · obtain ⟨d,e⟩ := high
    have l : 3≤d := by
      by_contra! lt
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤2)
      omega
    have eq : k=limit (d-1) := by
      rw [limit,widthAt,Nat.sub_add_cancel (by omega),←e,Nat.add_sub_cancel]
    subst k
    exact twice_needed (by omega) hit later
  exact dvd_mul_of_dvd_left (ordinary _ _ (by omega) odd high hit) _

theorem unique_outside (low : 5≤k) (odd : Odd k)
    {r : ℕ} (a : Extra n k) (b : Extra r k)
    (na : n≠2*k+1) (nb : r≠2*k+1)
    (d : ¬n+1∣Nat.lcmUpto k) (e : ¬r+1∣Nat.lcmUpto k) : n=r := by
  by_cases high : ∃ d, k+1=2^d
  · obtain ⟨d',h⟩ := high
    have l : 3≤d' := by
      by_contra! lt
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d'≤2)
      omega
    have eq : k=limit (d'-1) := by
      rw [limit,widthAt,Nat.sub_add_cancel (by omega),←h,Nat.add_sub_cancel]
    subst k
    by_cases j : d'=3
    · subst d';exact (na ((seven_iff _).mp a)).elim
    obtain ⟨x,s,u,m,_⟩ := outside (by omega) a na d
    obtain ⟨y,g,v,p,_⟩ := outside (by omega) b nb e
    rw [s,g,odd_unique (by omega) m p u v]
  exact (d (ordinary _ _ (by omega) odd high a)).elim

end Window.Block
