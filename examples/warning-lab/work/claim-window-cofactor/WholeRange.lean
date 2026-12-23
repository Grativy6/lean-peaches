import QuestionOrder
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- For a late row, take a prime power out of the exponent and inspect what remains. -/
theorem interval (hp : p.Prime) (ha : 0<a) (short : a<16775000)
    (far : Far 16 a p) (lo : 16<n) (late : n≠33) (eq : ways n 16=2^(a*p^e)) :
    (a≤16 ∧ n ≡ a [MOD 120*p] ∧ (a%2=1 ∨ a%8=0 → n%16=a%16) ∧ n ≡ a [MOD oddMod a]) ∨
    (a=32 ∧ n%16=1 ∧ n%6435=33 ∧ n ≡ 33 [MOD p] ∧ 2^36∣n-33 ∧ ¬2^37∣n-33) := by
  obtain ⟨c,_,h⟩ := force (m:=8) hp ha far eq
  rcases before_height short h with ⟨le,_⟩|⟨rfl,_⟩
  · exact Or.inl ⟨le,if_short hp ha le far lo late eq⟩
  exact Or.inr ⟨rfl,return33 hp far lo late eq⟩

theorem explicit_gap (hp : p.Prime) (ha : 16<a) (short : a<16775000) (skip : a≠32)
    (eq : ways n 16=2^(a*p^e)) : p < 2^(8*(a+20)) := by
  by_contra! big
  have u : 0<a := by omega
  obtain ⟨c,_,land⟩ := force (m:=8) hp u (convenient u big) eq
  rcases before_height short land with s|s
  · exact ha.not_ge s.1
  exact skip s.1

theorem determine (pa : 0<a) (sa : a≤16) (pb : 0<b) (sb : b≤16)
    (lo : 16<n) (late : n≠33)
    (hp : p.Prime) (hq : q.Prime) (big : Far 16 a p) (far : Far 16 b q)
    (e1 : ways n 16=2^(a*p^e)) (e2 : ways n 16=2^(b*q^t)) : a=b := by
  have k := (if_short hp pa sa big lo late e1).1.of_dvd (dvd_mul_right 120 p)
  have h := (if_short hq pb sb far lo late e2).1.of_dvd (dvd_mul_right 120 q)
  exact (k.symm.trans h).eq_of_lt_of_lt (by omega) (by omega)

theorem counts (s : Finset ℕ) (pa : 1≤a) (sa : a≤16)
    (all : ∀ n∈s, n≠33 ∧ 16<n ∧ ∃ p e : ℕ, p.Prime ∧ Far 16 a p ∧ ways n 16=2^(a*p^e)) :
    s.card ≤ (if a%2=1 ∨ a%8=0 then 1 else 2) := by
  have masks (z : ℕ) (hz : z∈s) : z%16∈
      (if a%2=1 ∨ a%8=0 then ({a%16} : Finset ℕ) else {a%8,a%8+8}) ∧ Extra z 16 ∧ z≠33 := by
    obtain ⟨ne,lo,p,e,hp,far,h⟩ := all z hz
    obtain ⟨w,u,_⟩ := if_short hp pa sa far lo ne h
    refine ⟨?_,(power_iff ..).mpr ⟨lo,_,h⟩,ne⟩
    split
    · next cond => exact mem_singleton.mpr (u cond)
    have y : z ≡ a [MOD 8] := (w.of_dvd (dvd_mul_right 120 p)).of_dvd (by decide)
    rw [mem_insert,mem_singleton];unfold Nat.ModEq at y;omega
  have cap := card_le_card_of_injOn (fun n : ℕ => n%16) (s:=s)
    (t:=if a%2=1 ∨ a%8=0 then ({a%16} : Finset ℕ) else {a%8,a%8+8})
    (fun i hi => (masks i hi).1) (by
      intro i hi j hj h
      exact Window.Slots.low_four _ _ (masks i hi).2.1 (masks j hj).2.1
        (masks i hi).2.2 (masks j hj).2.2 h)
  apply cap.trans
  split <;> simp

def dynamic (n : ℕ) := (adaptive n,decide (3∣n))

theorem local_reader (u : n∈rows) (v : y∈rows) :
    dynamic n=dynamic y ↔ n=y := by
  have neq (w : ℕ) (late : Later w) : dynamic w≠dynamic 33 := by
    intro same
    have sameLow := (copy_steps (Or.inl late)).symm.trans (congrArg Prod.fst same)
    have tag : adaptive 33 = adaptive (location 0) := by decide +kernel
    have sel : pick w=0 := two_steps _ _ (sameLow.trans tag)
    have t := (ticket (Or.inl late)).2.2
    rw [sel,show (door 0).val=1 by decide] at t
    obtain ⟨off,a,pos,sm,h⟩ := late
    have lab := label pos sm off h
    have bit : decide (3∣w) = decide (3∣33) := congrArg Prod.snd same
    have yes : 3∣w := of_decide_eq_true bit
    have := lab.2.1 (Nat.mod_eq_zero_of_dvd yes)
    omega
  constructor
  · intro same
    rcases member.mp u with rfl|lu <;> rcases member.mp v with rfl|lv
    · rfl
    · exact (neq _ lv same.symm).elim
    · exact (neq _ lu same).elim
    exact (changing (Or.inl lu) (Or.inl lv)).mp (congrArg Prod.fst same)
  rintro rfl; rfl

end Window.Cofactor
