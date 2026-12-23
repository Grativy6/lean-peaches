import Bounded
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}

structure Entry where
  prime : ℕ
  row : ℕ
  cycle : ℕ

def includesAll (Q f : ℕ) (xs : List Entry) :=
  ∀ i∈List.range ((Q-1)/f+1), Nat.Prime (f*i+1) →
    ∃ v∈xs, v.prime=f*i+1

def consistent (k N a : ℕ) (xs : List Entry) :=
  ∀ v∈xs, v.cycle∣N ∧ 2^v.cycle%v.prime=1%v.prime ∧
    (along v.row k).2%v.prime=2^(a%v.cycle)%v.prime

/-- To cover all primes in a short progression, each skipped term must be
    smaller than two or come with a proper factor. -/
def covered (Q f : ℕ) (xs : List Entry) :=
  ∀ i∈List.range ((Q-1)/f+1), f*i+1<2 ∨
    (∃ v∈xs, v.prime=f*i+1) ∨
    ∃ d∈[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
      83,89,97,101,103,107,109,113,127,131], 1<d ∧ d<f*i+1 ∧ d∣f*i+1

theorem cover_prime {xs : List Entry} (ok : covered Q f xs) : includesAll Q f xs := by
  intro i h hp
  rcases ok i h with lt|yes|⟨d,_,lo,hi,dv⟩
  · exact (lt.not_ge hp.two_le).elim
  · exact yes
  rcases (Nat.dvd_prime hp).mp dv with a|a <;> omega

theorem from_index {xs : List Entry}
    (complete : includesAll Q f xs) (here : Rel k Q f q) :
    ∃ v∈xs, v.prime=q := by
  obtain ⟨hp,_,hq,dv⟩ := here
  have eq : f*((q-1)/f)+1=q := by rw [Nat.mul_div_cancel' dv,Nat.sub_add_cancel hp.pos]
  have idx : (q-1)/f ∈ List.range ((Q-1)/f+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hq 1)))
  obtain ⟨v,hv,e⟩ := complete _ idx (eq.symm ▸ hp)
  exact ⟨v,hv,e.trans eq⟩

theorem good_rows {xs : List Entry}
    (complete : includesAll Q f xs) (ok : consistent k (m*f) a xs) :
    Visible k Q m f ∧ Slots k Q f a := by
  have both : ∀ q, Rel k Q f q → 2^(m*f) ≡ 1 [MOD q] ∧ Possible q k a := by
    intro q member
    obtain ⟨v,hv,eq⟩ := from_index complete member
    subst q
    obtain ⟨dv,cycle,h⟩ := ok v hv
    rw [along_exact] at h
    have wrap : 2^v.cycle ≡ 1 [MOD v.prime] := cycle
    have pass : ways v.row k ≡ 2^(a%v.cycle) [MOD v.prime] := h
    exact ⟨enlarge dv wrap,v.row,pass.trans (shift wrap a).symm⟩
  exact ⟨fun p h => (both p h).1,fun p h => (both p h).2⟩

theorem recovered {xs : List Entry} (pf : f.Prime) (hr : r<m)
    (small : original r) (hi : i<f) (val : r+m*i=a) (dest : m*f=N)
    (complete : includesAll Q f xs) (ok : consistent 16 N a xs) :
    Returns Q 16 N a := by
  subst a N
  have pair := good_rows complete ok
  exact join (by decide) (by omega) pf hr hi (small_power small) pair.1 pair.2

theorem missing (rises : Returns Q 16 m a) (bad : ¬original a) : ¬Forces Q m := by
  intro h
  obtain ⟨n,b,ok,w⟩ := real_label rises
  exact bad (w ▸ h ok)

theorem price {q : ℕ} (enough : Forces (q+1) m) (fails : ¬Forces q m) :
    Forces Q m ↔ q+1≤Q := by
  constructor
  · intro h; by_contra! small; exact fails (upper h (by omega))
  exact upper enough

end Window.Prefix
