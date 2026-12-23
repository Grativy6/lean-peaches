import NeighbourBits

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {a' n' q' : ℕ}

def agrees (a n r x : ℕ) :=
  x%2^19=start a r ∧ High (moment (headAt a n) x 1) ((n:ℤ)+3)

theorem Prefix.agree (p : Prefix A a n) (h : Seed x A q) : agrees a n (x%2) x := by
  have bit := Nat.mod_lt x (by decide : 0 < 2)
  have w := p.window bit
  have c := w.from_seed (p.info bit).2.2.1.symm h
  have cost := c.prices
  have big := c.large
  have extra := p.extra
  have := p.info bit
  rw [agrees,← p.eq]
  exact ⟨c.same,c.high.of_le (by omega)⟩

theorem representative (p : Prefix A a n) (bit : r < 2) :
    ∃ x, agrees a n r x := by
  obtain ⟨x,_,_,_,c⟩ := (p.window bit).choose
  have h := p.agree c.hit
  have rem := parity_of_mod (by decide : 1 ≤ 19)
    (c.same.trans (Nat.mod_eq_of_lt (p.info bit).2.1).symm)
  rw [rem,(p.info bit).2.2.1] at h
  exact ⟨x,h⟩

theorem shared_step (a r n : ℕ) : shared a r (n+1)=shared a r n+1 := by
  unfold shared;split_ifs <;> omega

/-- All longer words agree in the bit immediately following the
    common prefix. It is opposite to the bit of the shorter word. -/
theorem diverge (base : a=138 ∨ a=394 ∨ a=650) (lo : 40 ≤ n)
    (bit : r < 2) (gap : n < n') (one : agrees a n r x) (two : agrees a n' r y) :
    x%2^(shared a r n)=y%2^(shared a r n) ∧
      x%2^(shared a r n+1)≠y%2^(shared a r n+1) := by
  have consecutive (u v t : ℕ) (large : 40 ≤ t) (l : agrees a t r u) (h : agrees a (t+1) r v) :
      u%2^(shared a r t)=v%2^(shared a r t) ∧
        u%2^(shared a r t+1)≠v%2^(shared a r t+1) := by
    have p : Prefix (headAt a t) a t := ⟨large,base,rfl⟩
    have high := h.2
    rw [head_step large] at high
    exact p.comparison bit l.1 h.1 l.2 (high.of_le (by omega))
  induction n',gap using Nat.le_induction generalizing y with
  | base => exact consecutive _ _ _ lo one two
  | succ j past ih =>
    obtain ⟨z,mid⟩ := representative
      (show Prefix (headAt a j) a j from ⟨by omega,base,rfl⟩) bit
    have e := ih mid
    have link := (consecutive _ _ _ (by omega) mid two).1
    have lt : shared a r n < shared a r j := by unfold shared;split_ifs <;> omega
    exact ⟨e.1.trans (Deep.trim lt.le link),fun same => e.2 (same.trans (Deep.trim lt link).symm)⟩

theorem Prefix.one_place (p : Prefix A a n) (p' : Prefix z a' n')
    (first : Seed k A q) (second : Seed k z q') :
    a=a' ∧ n=n' ∧ A=z ∧ q=q' := by
  have l := p.agree first
  have h := p'.agree second
  have bit := Nat.mod_lt k (by decide : 0 < 2)
  have same : a=a' := by
    have eq := l.1.symm.trans h.1
    rcases p.base with rfl|rfl|rfl <;> rcases p'.base with rfl|rfl|rfl <;>
      by_cases parity : k%2=0 <;> simp [start,parity] at eq ⊢
  subst a'
  have equal : n=n' := by
    rcases lt_trichotomy n n' with lt|eq|gt
    · exact ((diverge p.base p.old bit lt l h).2 rfl).elim
    · exact eq
    exact ((diverge p.base p'.old bit gt h l).2 rfl).elim
  subst n'
  have place := p.eq.trans p'.eq.symm
  subst z
  have big : 8 ≤ A := by have := p.limits;omega
  exact ⟨rfl,rfl,rfl,unique_seed (mature big first.1) (mature big second.1) first second⟩

theorem one_late_loss (p : Prefix A a n) (p' : Prefix z a' n')
    (old : 14 ≤ q) (old' : 14 ≤ q') (lo : A < 2^q) (lo' : z < 2^q')
    (left : 0 < loss (cleared k) A q) (right : 0 < loss (cleared k) z q') :
    a=a' ∧ n=n' ∧ A=z ∧ q=q' := by
  have first : Seed k A q := by
    by_contra no
    exact left.ne' (last_two le_rfl lo (by omega) (p.index k old lo) no).2.2
  have second : Seed k z q' := by
    by_contra no
    exact right.ne' (last_two le_rfl lo' (by omega) (p'.index k old' lo') no).2.2
  exact p.one_place p' first second

end Stripes.Lifted
