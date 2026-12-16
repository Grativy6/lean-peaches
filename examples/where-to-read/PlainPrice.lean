import HitMenu
import Mathlib.NumberTheory.PrimesCongruentOne

/-! A fixed menu of absolute indices can be defeated if it omits
any possible first column. One extra prime makes later readings too large. -/
namespace PrimeWorkshop.Column
open Handle

variable {N s i b p q : ℕ}

def positions (N : ℕ) := Finset.Icc 1 N

theorem size (N : ℕ) : (positions N).card = N := by simp [positions]

theorem ask_mem {x : Case} (cap : ask x ≤ N) : ask x ∈ positions N :=
  Finset.mem_Icc.mpr ⟨(query_first x).1.1,cap⟩

theorem exact_gain {L : Finset ℕ} (cover : covers gain N L) : positions N ⊆ L := by
  intro j h
  obtain ⟨pos,le⟩ := Finset.mem_Icc.mp h
  obtain ⟨i,mem,hg⟩ := cover (tight j pos) (by rwa [tight_ask]) (tight_clear pos)
  rw [gain_iff,tight_ask] at hg
  exact hg ▸ mem

theorem gain_price : price gain N b ↔ N ≤ b := by
  constructor
  · rintro ⟨L,le,h⟩
    simpa only [size] using (Finset.card_le_card (exact_gain h)).trans le
  intro h
  exact ⟨positions N,by rwa [size],fun _ cap _ => ⟨_,ask_mem cap,gain_iff.mpr rfl⟩⟩

/-- For every fixed finite menu one can pick the same two primes for
all requested starting positions. The larger is the target. -/
theorem primes_above (B : ℕ) :
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ B < q ∧ q < p ∧ p%q = 1 := by
  obtain ⟨q,hq,pr⟩ := exists_after B
  obtain ⟨p,pp,hp,e⟩ := Nat.exists_prime_gt_modEq_one q pr.ne_zero
  exact ⟨q,p,pr,pp,hq,hp,Eq.trans (show p%q = 1%q from e) (Nat.mod_eq_of_lt pr.one_lt)⟩

theorem blocker (pos : 0 < s) (small : s < q) (pq : q.Prime) (res : p%q = 1)
    (lo : i < q) :
    q ∣ (p+(s-1)).choose i ↔ s < i := by
  apply not_iff_not.mp
  rw [Frontier.lucas_step pq,Nat.mod_eq_of_lt lo,Nat.div_eq_of_lt lo,Nat.choose_zero_right]
  have eq : (p+(s-1))%q = s := by
    rw [Nat.add_mod,res,Nat.mod_eq_of_lt (by omega : s-1 < q),
        Nat.add_sub_of_le pos,Nat.mod_eq_of_lt small]
  simp [eq,pq.not_dvd_one]

def tuned (pos : 0 < s) (small : s < q) (lt : q < p) (pp : p.Prime) : Case where
  n := p+(s-1)
  p := p
  g := p*q
  ok := ⟨pp,by omega,by omega⟩
  hit := dvd_mul_right ..

theorem tuned_ask (pos : 0 < s) (small : s < q) (lt : q < p) (pp : p.Prime) :
    ask (tuned pos small lt pp) = s := by simp [tuned,ask,gap,Nat.sub_add_cancel pos]

theorem tuned_clear (pos : 0 < s) (small : s < q) (lt : q < p) (pp : p.Prime)
    (pq : q.Prime) (res : p%q = 1) : clear (tuned pos small lt pp) := by
  let x := tuned pos small lt pp
  have a := (edge x.ok).1
  have c : ¬q ∣ x.n.choose (x.n-x.p) := by
    change ¬q ∣ (p+(s-1)).choose (p+(s-1)-p)
    rw [Nat.add_sub_cancel_left,blocker pos small pq res (by omega)]
    omega
  have h := (pp.coprime_iff_not_dvd.mpr a).mul_left (pq.coprime_iff_not_dvd.mpr c)
  exact h.gcd_eq_one

theorem tuned_only (pos : 0 < s) (small : s < q) (lt : q < p) (pp : p.Prime)
    (pq : q.Prime) (res : p%q = 1) (below : i < q)
    (success : raw (tuned pos small lt pp) i) : i = s := by
  have a := (band.mp (exact_hit success)).1
  rw [tuned_ask] at a
  by_contra ne
  have h : q ∣ (p+(s-1)).choose i := (blocker pos small pq res below).mpr (by omega)
  have d : q ∣ reading (p+(s-1)) (p*q) i := Nat.dvd_gcd (dvd_mul_left ..) h
  have e : reading (p+(s-1)) (p*q) i = p := success.2.2
  rw [e] at d
  exact lt.ne ((pp.dvd_iff_eq pq.ne_one).mp d).symm

theorem every_address {L : Finset ℕ} (cover : covers raw N L) : positions N ⊆ L := by
  obtain ⟨q,p,pq,pp,bound,lt,res⟩ := primes_above (max N (L.sup id))
  intro j hj
  obtain ⟨pos,le⟩ := Finset.mem_Icc.mp hj
  have small : j < q := by omega
  obtain ⟨i,mem,ok⟩ := cover (tuned pos small lt pp)
    (by rwa [tuned_ask]) (tuned_clear pos small lt pp pq res)
  have upper : i ≤ L.sup id := Finset.le_sup (f:=id) mem
  exact (tuned_only pos small lt pp pq res (by omega : i < q) ok) ▸ mem

theorem raw_price : price raw N b ↔ N ≤ b := by
  constructor
  · rintro ⟨L,le,h⟩
    simpa only [size] using (Finset.card_le_card (every_address h)).trans le
  intro h
  exact ⟨positions N,by rwa [size],fun _ cap pre => ⟨_,ask_mem cap,first_raw pre⟩⟩

#print axioms raw_price
#print axioms gain_price
end PrimeWorkshop.Column
