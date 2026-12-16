import Spacing

/-! A collection of prime targets admits a shared last reading at gap d
exactly when its pairs satisfy the window and spacing inequalities. -/
namespace PrimeWorkshop.Handle

def allowed (d : ℕ) (S : Finset ℕ) :=
  ∀ p ∈ S, Nat.Prime p ∧ d+1 < p

def compatible (d : ℕ) (S : Finset ℕ) :=
  ∀ p ∈ S, ∀ q ∈ S, p < q → q ≤ p+d ∧ 2*p ≤ q+d

def shares (d : ℕ) (S : Finset ℕ) :=
  ∃ b : ℕ, ∀ p ∈ S, ∃ w : Case, w.p = p ∧ gap w = d ∧ current w = b

variable {d n p q : ℕ} {S : Finset ℕ}

theorem necessary (seen : shares d S) : compatible d S := by
  obtain ⟨b,s⟩ := seen
  intro p hp q hq lt
  obtain ⟨x,rfl,hx,a⟩ := s p hp
  obtain ⟨y,rfl,hy,c⟩ := s q hq
  have eq := a.trans c.symm
  have lo := fits_row eq
  have hi := far eq lt
  have xx := x.ok.2
  have yy := y.ok.2
  unfold gap at hx hy
  omega

theorem direct (hp : p.Prime) (bound : d+1 < p) : target (p+d) p :=
  ⟨hp,by omega,by omega⟩

/-- Both primes divide both entries. The larger prime appears once in
the first numerator interval. Twice the smaller appears in the second. -/
theorem both_edges (pp : p.Prime) (pq : q.Prime) (bound : d+1 < p)
    (lt : p < q) (lo : q ≤ p+d) (hi : 2*p ≤ q+d) :
    q ∣ (p+d).choose (d+1) ∧ p ∣ (q+d).choose (d+1) := by
  constructor
  · apply (Frontier.left_window pq lo (by omega) (by omega : d+1 < q)).mpr
    omega
  by_contra fail
  have le := ((Frontier.lucas_step pp).mp fail).1
  rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_sub_mod (by omega : p ≤ q+d),
      Nat.mod_eq_sub_mod (by omega : p ≤ q+d-p),
      Nat.mod_eq_of_lt (by omega : q+d-p-p < p)] at le
  omega

theorem product_divides (pr : ∀ p ∈ S, Nat.Prime p)
    (hits : ∀ p ∈ S, p ∣ n) : S.prod id ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have hp := pr _ (Finset.mem_insert_self ..)
    have rest : ∀ q ∈ S, Nat.Prime q := fun _ h => pr _ (Finset.mem_insert_of_mem h)
    have cop : p.Coprime (S.prod id) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro bad
      obtain ⟨q,hq,dvd⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff id |>.mp bad
      have e : q = p := ((rest q hq).dvd_iff_eq hp.ne_one).mp dvd
      exact out (e ▸ hq)
    rw [Finset.prod_insert out,id_eq]
    exact cop.mul_dvd_of_dvd_of_dvd (hits _ (Finset.mem_insert_self ..))
      (ih rest (fun _ h => hits _ (Finset.mem_insert_of_mem h)))

theorem product_reading (good : allowed d S) (pairs : compatible d S) (h : p ∈ S) :
    reading (p+d) (S.prod id) (d+1) = S.prod id := by
  apply Nat.gcd_eq_left
  apply product_divides (fun _ mem => (good _ mem).1)
  intro q hq
  rcases lt_trichotomy p q with lt|eq|gt
  · obtain ⟨a,b⟩ := pairs _ h _ hq lt
    exact (both_edges (good p h).1 (good q hq).1 (good p h).2 lt a b).1
  · subst q
    simpa using (edge (direct (good p h).1 (good p h).2)).2
  obtain ⟨a,b⟩ := pairs _ hq _ h gt
  exact (both_edges (good q hq).1 (good p h).1 (good q hq).2 gt a b).2

theorem all_together (good : allowed d S) : shares d S ↔ compatible d S := by
  refine ⟨necessary,fun pairs => ⟨S.prod id,?_⟩⟩
  intro p h
  have dvd : p ∣ S.prod id := Finset.dvd_prod_of_mem id h
  refine ⟨⟨p+d,p,S.prod id,direct (good p h).1 (good p h).2,dvd⟩,rfl,?_,?_⟩
  · simp [gap]
  simpa [current,ask,gap] using product_reading good pairs h

#print axioms all_together
end PrimeWorkshop.Handle
