import FiveBases
import JustOne
import Base2
import Base3
import Base5
import Base7
import Base11
import Base13
import Base8191
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

def Rare (p : ℕ) := 23≤p ∧ p≠31 ∧ p≠43 ∧ p≠127 ∧ p≠8191

theorem enough (big : 16775000≤p^a) (size : 1<p) (z : p^t<16775000) : t≤a := by
  exact ((Nat.pow_lt_pow_iff_right size).mp (z.trans_le big)).le

theorem small_cases (hp : p.Prime) (lo : 16<n) (away : n≠33)
    (e : ways n 16=2^(p^a)) : 16<p ∧ p≠8191 ∧ 0<a := by
  have hit : Extra n 16 := (power_iff ..).mpr ⟨lo,p^a,e⟩
  have big := long_enough hit away e
  have pos : 0<a := by
    by_contra! low
    rw [show a=0 by omega,pow_zero] at big;omega
  refine ⟨?_,?_,pos⟩
  · by_contra! low
    have opts : ∀ z : Fin 17, Nat.Prime z.val → z.val=2 ∨ z.val=3 ∨ z.val=5 ∨
        z.val=7 ∨ z.val=11 ∨ z.val=13 := by decide
    have f : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := opts ⟨p,by omega⟩ hp
    rcases f with rfl|rfl|rfl|rfl|rfl|rfl
    · exact cutoff2 n a (enough big hp.one_lt (by decide)) e
    · exact cutoff3 n a (enough big hp.one_lt (by decide)) e
    · exact cutoff5 n a (enough big hp.one_lt (by decide)) e
    · exact cutoff7 n a (enough big hp.one_lt (by decide)) e
    · exact cutoff11 n a (enough big hp.one_lt (by decide)) e
    · exact cutoff13 n a (enough big hp.one_lt (by decide)) e
  rintro rfl
  exact cutoff8191 n a pos e

theorem first_only (hp : p.Prime) (lo : 16<n) (away : n≠33)
    (e : ways n 16=2^(p^a)) :
    n%16=1 ∧ n%6435=1 ∧ Rare p ∧ Window.Inside.Split n 16 (p^a) 1 2 := by
  obtain ⟨hi,exception,pos⟩ := small_cases hp lo away e
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have hb : Stem p (p^(i+1)) := ⟨hp,i+1,rfl⟩
  obtain ⟨c,d,s⟩ := pieces (m:=8) e
  have v := source hp hi s e
  have shapes := seven s hb hi lo e
  rcases shapes with ⟨slot,rfl,rfl,r⟩|⟨_,rfl,_,rfl⟩|⟨_,rfl,_,rfl⟩|
    ⟨_,rfl,_,rfl⟩|⟨_,_,_,bad⟩|⟨_,rfl,_,f⟩|⟨_,rfl,_,rfl⟩
  · refine ⟨slot,r,⟨?_,?_,?_,?_,exception⟩,s⟩
    · by_contra! less
      have options : p=17 ∨ p=19 := by
        have f : ∀ x : Fin 23, 16<x.val → Nat.Prime x.val → x.val=17 ∨ x.val=19 := by decide
        exact f ⟨p,less⟩ hi hp
      rcases options with rfl|rfl
      · exact no_17_1 v
      exact no_19_1 v
    · rintro rfl;exact no_31_1 v
    · rintro rfl;exact both43 (Or.inl rfl) v
    rintro rfl;exact no_127_1 v
  · exact (no_31_6 v).elim
  · exact (no_17_9 v).elim
  · exact (no_31_11 v).elim
  · exact (exception bad).elim
  · rcases f with rfl|rfl
    · exact (both43 (Or.inr rfl) v).elim
    exact (no_127_15 v).elim
  exact (no_19_77 v).elim

end Window.Signs
