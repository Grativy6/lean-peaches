import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-! The signed residue observation on positive integers in a bounded window.
All congruences here are about ordinary natural numbers. -/
namespace TwoPrimes
variable {p q D a b : ℕ}

structure Frame (p q : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  low : 7 ≤ p
  lt : p < q
  p4 : p % 4 = 3
  q4 : q % 4 = 3

def Admitted (p q D a : ℕ) := 0 < a ∧ a ≤ D ∧ ¬p ∣ a ∧ ¬q ∣ a
def Match (p a b : ℕ) := a ≡ b [MOD p] ∨ p ∣ a+b
def Together (p q a b : ℕ) := Match p a b ∧ Match q a b

theorem Frame.cop (h : Frame p q) : Nat.Coprime p q :=
  (Nat.coprime_primes h.hp h.hq).mpr h.lt.ne

theorem Frame.period (h : Frame p q) : p+q < p*q := by
  have := h.low
  have := h.lt
  nlinarith

theorem match_symm (e : Match p a b) : Match p b a := by
  rcases e with e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rwa [Nat.add_comm])

theorem together_symm (e : Together p q a b) : Together p q b a :=
  ⟨match_symm e.1, match_symm e.2⟩

theorem sum_match {m a b : ℕ} (e : m ∣ a+b) (t : ¬m ∣ a) : ¬m ∣ b := by
  exact fun d => t ((Nat.dvd_add_iff_left d).mpr e)

theorem inherited (e : Match p a b) (h : ¬p ∣ a) : ¬p ∣ b := by
  rcases e with e|e
  · exact fun d => h (Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr d)))
  · exact sum_match e h

theorem first_lower (h : Frame p q) (lt : a < b) (e : Together p q a b) :
    p+q ≤ 2*b := by
  obtain ⟨u,v⟩ := e
  unfold Match at u v
  rw [Nat.modEq_iff_dvd' lt.le] at u v
  have bound := h.period
  rcases u with u|u <;> rcases v with v|v
  · have := Nat.le_of_dvd (by omega : 0 < b-a) (h.cop.mul_dvd_of_dvd_of_dvd u v)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < b-a) u
    have := Nat.le_of_dvd (by omega : 0 < a+b) v
    omega
  · have := Nat.le_of_dvd (by omega : 0 < a+b) u
    have := Nat.le_of_dvd (by omega : 0 < b-a) v
    omega
  · have := Nat.le_of_dvd (by omega : 0 < a+b) (h.cop.mul_dvd_of_dvd_of_dvd u v)
    omega

theorem first_pair (h : Frame p q) (large : p+q ≤ 2*D) :
    ∃ a b, Admitted p q D a ∧ Admitted p q D b ∧
      Together p q a b ∧ a < b ∧ b < p*q := by
  have hp := h.low
  have hl := h.lt
  have p4 := h.p4
  have q4 := h.q4
  let x := (q-p)/2
  let y := (q+p)/2
  have add : x+y=q := by unfold x y; omega
  have diff : y-x=p := by unfold x y; omega
  have xy : x < y := by omega
  have ax : 0 < x := by unfold x; omega
  have ux : ¬ p ∣ x := by
    intro bad
    have dz : p ∣ q := by
      rw [show q=x+x+p by omega]
      exact dvd_add (dvd_add bad bad) (dvd_refl _)
    exact (Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < p) (dvd_refl p) dz) h.cop
  have vx : ¬ q ∣ x := fun d => (not_le.mpr (by omega : x < q)) (Nat.le_of_dvd ax d)
  have m : Together p q x y := ⟨Or.inl ((Nat.modEq_iff_dvd' xy.le).mpr
      (by rw [diff])),Or.inr (by rw [add])⟩
  have := h.period
  exact ⟨x,y,⟨ax,by omega,ux,vx⟩,⟨by omega,by omega,inherited m.1 ux,inherited m.2 vx⟩,m,xy,by omega⟩

/-- At the center of an odd period the two opposite representatives share
a reading with a third, obtained by mixing their two coordinates. -/
theorem three (h : Frame p q) (large : p*q ≤ 2*D) :
    ∃ a b c, Admitted p q D a ∧ Admitted p q D b ∧ Admitted p q D c ∧
      Together p q a b ∧ Together p q a c ∧ a < b ∧ b < c ∧ c < p*q := by
  have hp := h.low
  have hl := h.lt
  have p4 := h.p4
  have q4 := h.q4
  have big := h.period
  have odd : (p*q)%2=1 := by rw [Nat.mul_mod]; simp [show p%2=1 by omega,show q%2=1 by omega]
  let b := p*q/2
  let c := b+1
  have bc : b+c=p*q := by unfold c b; omega
  have near : c=b+1 := rfl
  have pb : ¬p ∣ b := by
    intro hb
    have z := (Nat.dvd_add_iff_right hb).mpr (show p ∣ b+c by rw [bc];exact dvd_mul_right _ _)
    exact h.hp.not_dvd_one ((Nat.dvd_add_iff_right hb).mpr z)
  have qb : ¬q ∣ b := by
    intro hb
    have z := (Nat.dvd_add_iff_right hb).mpr (show q ∣ b+c by rw [bc];exact dvd_mul_left _ _)
    exact h.hq.not_dvd_one ((Nat.dvd_add_iff_right hb).mpr z)
  have mc : Together p q b c :=
    ⟨Or.inr (by rw [bc];exact dvd_mul_right _ _),Or.inr (by rw [bc];exact dvd_mul_left _ _)⟩
  have sep (m : ℕ) (lo : 2 ≤ m) : ¬ b ≡ c [MOD m] := by
    rw [Nat.modEq_iff_dvd' (by omega : b ≤ c), show c-b=1 by omega]
    exact fun d => by have := Nat.le_of_dvd (by decide : 0 < 1) d; omega
  let t := Nat.chineseRemainder h.cop b c
  let r := t.val % (p*q)
  have hr := Nat.mod_lt t.val (by omega : p*q > 0)
  have rlt : r < p*q := hr
  have tr : r ≡ t.val [MOD p*q] := by simp [Nat.ModEq,r]
  obtain ⟨pr,qr⟩ := (Nat.modEq_and_modEq_iff_modEq_mul h.cop).mpr tr
  have rb := pr.trans t.property.1
  have rc := qr.trans t.property.2
  have pos : 0 < r := Nat.pos_of_ne_zero fun eq => pb (Nat.modEq_zero_iff_dvd.mp
    (show b ≡ 0 [MOD p] from eq ▸ rb.symm))
  have neqB : r ≠ b := by intro g; rw [g] at rc; exact sep q (by omega) rc
  have neqC : r ≠ c := by intro g; rw [g] at rb; exact sep p (by omega) rb.symm
  have lowmatch : Together p q r b ∧ Together p q r c := by
    have aux {m x y z : ℕ} (s : x ≡ y [MOD m]) (d : m ∣ y+z) : m ∣ x+z :=
      Nat.modEq_zero_iff_dvd.mp ((s.add_right _).trans (Nat.modEq_zero_iff_dvd.mpr d))
    exact ⟨⟨Or.inl rb,Or.inr (aux rc (by rw [Nat.add_comm,bc];exact dvd_mul_left _ _))⟩,
      ⟨Or.inr (aux rb (by rw [bc];exact dvd_mul_right _ _)),Or.inl rc⟩⟩
  have pick : ∃ a, 0 < a ∧ a < b ∧ Together p q a b ∧ Together p q a c := by
    by_cases above : r < b
    · exact ⟨r,pos,above,lowmatch⟩
    have flip {m y : ℕ} (md : m ∣ p*q) (e : Match m r y) :
        Match m (p*q-r) y := by
      rcases e with e | e
      · exact Or.inr (Nat.modEq_zero_iff_dvd.mp (((e.symm.add_left (p*q-r))).trans
          (Nat.modEq_zero_iff_dvd.mpr (by rwa [Nat.sub_add_cancel rlt.le]))))
      · apply Or.inl
        have same : (p*q-r)+r ≡ y+r [MOD m] := by
          rw [Nat.sub_add_cancel rlt.le]
          exact (Nat.modEq_zero_iff_dvd.mpr md).trans (Nat.modEq_zero_iff_dvd.mpr
            (by rwa [Nat.add_comm])).symm
        exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl r) same
    have f {y : ℕ} (e : Together p q r y) : Together p q (p*q-r) y :=
      ⟨flip (dvd_mul_right _ _) e.1,flip (dvd_mul_left _ _) e.2⟩
    exact ⟨p*q-r,by omega,by omega,f lowmatch.1,f lowmatch.2⟩
  obtain ⟨a,pa,ab,first,second⟩ := pick
  exact ⟨a,b,c,⟨pa,by omega,inherited (together_symm first).1 pb,inherited (together_symm first).2 qb⟩,
     ⟨by omega,by omega,pb,qb⟩,⟨by omega,by omega,inherited mc.1 pb,inherited mc.2 qb⟩,
     first,second,ab,by omega,by omega⟩

end TwoPrimes
