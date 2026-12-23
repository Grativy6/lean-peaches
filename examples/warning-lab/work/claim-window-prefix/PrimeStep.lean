import RowAssembly
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}

def Reaches (Q k m r : ℕ) := ∃ n b, Fits Q k n b ∧ b%m=r

def Returns (Q k m r : ℕ) :=
  ∀ L, ∃ n b, L<n ∧ L<b ∧ FalsePass Q k n b ∧ b%m=r

theorem real_label (ret : Returns Q k m r) : Reaches Q k m r := by
  obtain ⟨n,b,_,_,v,e⟩ := ret 0
  exact ⟨n,b,v.1,e⟩

theorem roll (pm : 2^m ≡ 1 [MOD q]) (h : b ≡ a [MOD m]) :
    2^b ≡ 2^a [MOD q] := by
  apply (shift pm b).trans
  rw [show b%m=a%m from h]
  exact (shift pm a).symm

theorem fermat (p : q.Prime) (h : 2<q) : 2^(q-1) ≡ 1 [MOD q] := by
  rw [←Nat.totient_prime p]
  exact Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (p.odd_of_ne_two h.ne'))

/-- The exponent is shared across tests. Every prime whose q-1 misses f can
    be given the original exponent r while staying in copy i modulo f. -/
theorem offset (pr : f.Prime) (Q k i L : ℕ) :
    ∃ t>L, t ≡ i [MOD f] ∧
      ∀ ⦃q : ℕ⦄, q.Prime → k<q → q≤Q → ¬f∣q-1 → q-1∣t := by
  let s := (primes Q k).filter fun q => ¬f∣q-1
  let D := ∏ q∈s, (q-1)
  have free : f.Coprime D := Nat.coprime_prod_right_iff.mpr
    (fun _ h => pr.coprime_iff_not_dvd.mpr (mem_filter.mp h).2)
  have pd : 0<D := by
    apply prod_pos
    intro q h
    exact Nat.sub_pos_of_lt (prime_key.mp (mem_filter.mp h).1).1.one_lt
  obtain ⟨x,xf,xd⟩ := Nat.chineseRemainder free i 0
  let z := f*D*(L+1)
  have zz : L+1≤z := Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos pd)
  refine ⟨x+z,by omega,?_,?_⟩
  · exact (Nat.add_modEq_left_iff.mpr ((dvd_mul_right f D).trans (dvd_mul_right _ _))).trans xf
  have dv : D∣x+z := Nat.modEq_zero_iff_dvd.mp
    ((Nat.add_modEq_left_iff.mpr ((dvd_mul_left D f).trans (dvd_mul_right _ _))).trans xd)
  intro q hp lo hi miss
  have mem : q∈s := mem_filter.mpr ⟨prime_key.mpr ⟨hp,lo,hi⟩,miss⟩
  exact (dvd_prod_of_mem (fun q => q-1) mem).trans dv

def Rel (k Q f q : ℕ) := q.Prime ∧ k<q ∧ q≤Q ∧ f∣q-1

/-- For a proposed lift only these primes can rule it out, provided their
    exponent periods divide the new modulus. -/
def Visible (k Q m f : ℕ) :=
  ∀ ⦃q : ℕ⦄, Rel k Q f q → 2^(m*f) ≡ 1 [MOD q]

def Slots (k Q f a : ℕ) :=
  ∀ ⦃q : ℕ⦄, Rel k Q f q → Possible q k a

theorem join (hk : 2≤k) (pm : 0<m) (pf : f.Prime) (hr : r<m)
    (hi : i<f) (base : ways x k=2^r)
    (periods : Visible k Q m f) (all : Slots k Q f (r+m*i)) :
    Returns Q k (m*f) (r+m*i) := by
  intro L
  obtain ⟨t,large,w,away⟩ := offset pf Q k i L
  have rem : r+m*t ≡ r+m*i [MOD m*f] := (w.mul_left' m).add_left r
  have ok : feasible Q k (r+m*t) := by
    intro q h lo cap
    by_cases z : f∣q-1
    · have member : Rel k Q f q := ⟨h,lo,cap,z⟩
      obtain ⟨y,e⟩ := all member
      exact ⟨y,e.trans (roll (periods member) rem).symm⟩
    have same : r+m*t ≡ r [MOD q-1] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (away h lo cap z) m)
    exact ⟨x,by rw [base];exact (roll (fermat h (by omega)) same).symm⟩
  obtain ⟨n,big,wrong⟩ := (common_row hk).mp ok L
  have ub : r+m*i<m*f := by
    have aux := Nat.mul_le_mul_left m hi
    rw [Nat.mul_succ] at aux
    omega
  refine ⟨n,_,big,?_,wrong,?_⟩
  · have := Nat.le_mul_of_pos_left t pm;omega
  exact (show (r+m*t)%(m*f)=(r+m*i)%(m*f) from rem).trans (Nat.mod_eq_of_lt ub)

theorem slot_necessary (periods : Visible k Q m f)
    (h : Reaches Q k (m*f) a) : Slots k Q f a := by
  obtain ⟨n,b,ok,rem⟩ := h
  intro q r
  refine ⟨n,(ok r.1 r.2.1 r.2.2.1).trans ?_⟩
  rw [←rem]; exact shift (periods r) _

theorem slots_iff (hk : 2≤k) (pm : 0<m) (pf : f.Prime) (hr : r<m)
    (hi : i<f) (base : ways x k=2^r) (periods : Visible k Q m f) :
    Reaches Q k (m*f) (r+m*i) ↔ Slots k Q f (r+m*i) :=
  ⟨slot_necessary periods,fun h => real_label (join hk pm pf hr hi base periods h)⟩

end Window.Prefix
