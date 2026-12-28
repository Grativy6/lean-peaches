import SixPrices
namespace Six
open Polynomial Window.Settling Window.Roots Stripes.Phase ComplexConjugate
open scoped Classical
noncomputable section

def counted (k : ℕ) := (overC k).roots.toFinset.card=k
def onAxis (k : ℕ) := ∀ z : ℂ, z∈(overC k).roots ∧ z.im=0 ↔ k%2=1 ∧ z=-1

theorem axis (k : ℕ) : onAxis k := by
  intro z
  rcases Nat.even_or_odd k with ⟨n,e⟩|⟨n,e⟩
  · rw [show k=2*n by omega]
    exact ⟨fun h => (true_even _ _ h.1 h.2).elim,fun h => by omega⟩
  · subst k
    let k := 2*n+1
    obtain ⟨s,c,ok⟩ := Stripes.Phase.pairs k
    have mn : (-1:ℂ)∈(overC k).roots.toFinset := Stripes.Phase.is_root (odd_root n)
    have absent : (-1:ℂ)∉s := fun h => (ok (-1) h).1 (by simp)
    have sub : insert (-1) s⊆(overC k).roots.toFinset :=
      Finset.insert_subset mn fun w h => Stripes.Phase.is_root (ok _ h).2
    have full := Finset.eq_of_subset_of_card_le sub (by
      rw [distinct_complex,Finset.card_insert_of_notMem absent]
      unfold k at *
      omega)
    constructor
    · rintro ⟨mem,real⟩
      change z∈(overC k).roots at mem
      rw [←Multiset.mem_toFinset,←full] at mem
      exact ⟨by omega,(Finset.mem_insert.mp mem).resolve_right (fun h => (ok _ h).1 real)⟩
    · rintro ⟨_,rfl⟩
      exact ⟨Multiset.mem_toFinset.mp mn,by simp⟩

theorem alternating (k : ℕ) :
    F k (-1)=(if k%2=0 then (k.factorial:ℂ) else 0) ∧
    fall k (-1)=(-1:ℂ)^k*k.factorial := by
  induction k with
  | zero => simp [F,fall,cleared,falling]
  | succ k ih =>
    rw [F_succ,fall_succ,ih.2,ih.1,Nat.factorial_succ,pow_succ]
    push_cast
    rcases Nat.even_or_odd k with e|o
    · have parity : k%2=0 := by obtain ⟨i,h⟩ := e;omega
      rw [e.neg_one_pow]
      split_ifs <;> first | omega | constructor <;> ring
    · have parity : k%2=1 := by obtain ⟨i,h⟩ := o;omega
      rw [o.neg_one_pow]
      split_ifs <;> first | omega | constructor <;> ring

def turns (k : ℕ) :=
  ∃ point : ℕ → ℂ, (∀ i, i<k/2 → 0<(point i).im ∧ F k (point i)=0 ∧
    phase k (point i)=2*Real.pi*(i+1:ℕ)) ∧
    (∀ z i j, phase k z=2*Real.pi*(i+1:ℕ) → phase k z=2*Real.pi*(j+1:ℕ) → i=j) ∧
    (∀ z, F k z=0 → F k (conj z)=0 ∧ (conj z).im = -z.im) ∧
    (k%2=1 → F k (-1)=0) ∧ (∀ s : Finset ℂ, (∀ x∈s, F k x=0) → s.card≤k)

theorem supplied (k : ℕ) : turns k := by
  have raw (i : ℕ) : ∃ z : ℂ, i<k/2 → 0<z.im ∧ F k z=0 ∧ phase k z=2*Real.pi*(i+1:ℕ) := by
    by_cases p : i<k/2
    · obtain ⟨z,h⟩ := phase_root k (i+1) (by omega) (by omega)
      exact ⟨z,fun _ => h⟩
    · exact ⟨0,fun h => (p h).elim⟩
  choose point proof using raw
  refine ⟨point,proof,?_,?_,?_,?_⟩
  · intro z i j hi hj
    have same := mul_left_cancel₀ (by positivity : 2*Real.pi≠0) (hi.symm.trans hj)
    exact Nat.succ.inj (Nat.cast_injective same)
  · intro z h
    exact ⟨by rw [F_conj,h,map_zero],Complex.conj_im z⟩
  · intro odd
    rw [(alternating k).1,ite_eq_right (by omega)]
  · intro s roots
    have sub : s⊆(overC k).roots.toFinset := fun x m => Stripes.Phase.is_root (roots _ m)
    exact (Finset.card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (C_degree k).le))

theorem mod_two_exact (x : ℤ) :
    (cleared 6).eval x=g x+2*(358+221*x+152*x^2-37*x^3+26*x^4-3*x^5) := by
  norm_num [cleared,falling,g]
  ring

end
end Six
