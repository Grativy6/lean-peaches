import ExactMove

/-! A gap chooses where to look. A change in the reading recovers
the prime itself when it divides the fixed integer. -/
namespace PrimeWorkshop.Handle

variable {n d p g : ℕ}

/-- The step must reach the band of multiples before the two ends meet. -/
def target (n p : ℕ) := p.Prime ∧ p ≤ n ∧ n-p+1 < p

def jump (n g d : ℕ) := fresh (reading n g d) (reading n g (d+1))

theorem edge (h : target n p) :
    (¬ p ∣ n.choose (n-p)) ∧ p ∣ n.choose (n-p+1) := by
  obtain ⟨pr,le,lt⟩ := h
  rw [Frontier.left_window pr le (by omega) (by omega),
      Frontier.left_window pr le (by omega) lt]
  omega

theorem detect (h : target n p) (g : ℕ) :
    jump n g (n-p) = Nat.gcd g p := by
  have gap := edge h
  obtain ⟨pr,le,lt⟩ := h
  have step : n-p < n := by omega
  have high := (neighbors g step).1
  rw [Nat.sub_sub_self le] at high
  by_cases hit : p ∣ g
  · rw [Nat.gcd_eq_right hit]
    exact Nat.dvd_antisymm high (crossing pr (fun t => gap.1 (t.trans
      (Nat.gcd_dvd_right ..))) (Nat.dvd_gcd hit gap.2))
  rw [(pr.coprime_iff_not_dvd.mpr hit).symm.gcd_eq_one]
  exact (pr.eq_one_or_self_of_dvd _ high).resolve_right (fun eq =>
    hit (by
      have h := Nat.div_dvd_of_dvd
        (Nat.gcd_dvd_right (reading n g (n-p)) (reading n g (n-p+1)))
      rw [←eq]
      exact h.trans (Nat.gcd_dvd_left ..)))

theorem recover (h : target n p) (hit : p ∣ g) :
    jump n g (n-p) = p := (detect h g).trans (Nat.gcd_eq_right hit)

theorem earliest (h : target n p) (hit : p ∣ g) :
    IsLeast {i : ℕ | 0 < i ∧ i < n ∧ p ∣ reading n g i} (n-p+1) := by
  have e := edge h
  obtain ⟨pr,le,lt⟩ := h
  refine ⟨⟨by omega,by omega,Nat.dvd_gcd hit e.2⟩,?_⟩
  rintro i ⟨_,small,div⟩
  have := ((Frontier.window pr le (by omega) small.le).mp
    (div.trans (Nat.gcd_dvd_right ..))).1
  omega

theorem first_clean (h : target n p) (hit : p ∣ g) (clear : reading n g (n-p) = 1) :
    IsLeast {i : ℕ | 0 < i ∧ i < n ∧ reading n g i = p} (n-p+1) := by
  have atEdge := recover h hit
  rw [jump,fresh,clear,Nat.gcd_one_left,Nat.div_one] at atEdge
  have first := earliest h hit
  exact ⟨⟨first.1.1,first.1.2.1,atEdge⟩,fun _ hi =>
    first.2 ⟨hi.1,hi.2.1,dvd_of_eq hi.2.2.symm⟩⟩

/-- If a nontrivial panel gcd escapes every prime factor in the short
tail above p, it necessarily contains p and the preceding reading is one. -/
def avoids (n p g : ℕ) :=
  ∀ q ∈ Frontier.candidates n p, q ≠ p → ¬q ∣ g

theorem tail (h : target n p) {I : List ℕ} (legal : Frontier.valid n I.length I)
    (miss : Frontier.value n I ≠ 1) (skip : avoids n p (Frontier.value n I)) :
    p ∣ Frontier.value n I := by
  obtain ⟨pr,le,lt⟩ := h
  obtain ⟨q,prime,d⟩ := Nat.exists_prime_and_dvd miss
  obtain ⟨r,mem,_,wider⟩ := Frontier.pool_window pr le (by omega) q prime
  have dr := (Frontier.common ..).mpr fun i hi =>
    wider i (legal.2 i hi) ((Frontier.common ..).mp d i hi)
  by_cases eq : r = p
  · exact eq ▸ dr
  exact (skip r mem eq dr).elim

theorem clear_tail (h : target n p) (skip : avoids n p g) :
    reading n g (n-p) = 1 := by
  by_contra ne
  obtain ⟨q,pq,d⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨left,right⟩ := Nat.dvd_gcd_iff.mp d
  have neqp : q ≠ p := fun e => (edge h).1 (e ▸ right)
  have lt := (Frontier.first_floor pq n).trans ((Frontier.first_char pq n).2 _ right)
  have b : q ∣ n-n%q := by
    rw [show n-n%q = q*(n/q) by have := Nat.mod_add_div n q;omega]
    exact dvd_mul_right ..
  have top : q ≤ n := Frontier.bound pq (Nat.sub_le ..) right
  have mem : q ∈ Frontier.candidates n p :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),pq,_,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,b⟩)
  exact skip _ mem neqp left

theorem one_more (h : target n p) {I : List ℕ} (legal : Frontier.valid n I.length I)
    (miss : Frontier.value n I ≠ 1) (skip : avoids n p (Frontier.value n I)) :
    IsLeast {i : ℕ | 0 < i ∧ i < n ∧ Frontier.value n (i::I) = p} (n-p+1) := by
  have result := first_clean h (tail h legal miss skip) (clear_tail h skip)
  simpa only [reading,Frontier.value,List.map_cons,List.foldr_cons,Nat.gcd_comm] using result

end PrimeWorkshop.Handle
