import JustOne
import NinetyNine
import PriceWitness
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

def LargeBase (n : ℕ) :=
  16<n ∧ ∃ p b, 16775000 ≤ p ∧ Stem p b ∧ ways n 16=2^b

theorem large_options (hb : Stem p b) (big : 16775000≤p) (e : ways n 16=2^b) :
    (n%16=1 ∧ n ≡ 1 [MOD p] ∧ n*((n+1)/2) ∣ 2^b-1) ∨
    (n%16=7 ∧ ((p=1218083957 ∧ n ≡ 39 [MOD p]) ∨ (p=16771074169 ∧ n ≡ 55 [MOD p]))) := by
  obtain ⟨c,s,z⟩ := reduction (m:=8) hb
    (by change Nat.lcmUpto 16+1<p;rw [constants.1];omega)
    (by change fee 16<p;rw [constants.2];omega) (by omega) e
  have l : c∣720720 := constants.1 ▸ (show c ∣ Nat.lcmUpto 16 from s.left)
  have r : c+1∣1680 := constants.2 ▸ (show c+1 ∣ fee 16 from s.right)
  have odd := hb.odd (by omega)
  have digit := small_anchor hb s.low
  rcases short_list hb.1 big l r z with rfl|⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨a,u⟩ := frame odd s
    exact Or.inl ⟨a,digit,u⟩
  · obtain ⟨y,dv,f⟩ := s.high
    have r := divisor_eight odd dv
    exact Or.inr ⟨by omega,Or.inl ⟨h,digit⟩⟩
  obtain ⟨y,dv,f⟩ := s.high
  have r := divisor_eight odd dv
  exact Or.inr ⟨by omega,Or.inr ⟨h,digit⟩⟩

theorem large_fact (hit : LargeBase n) :
    (Extra n 16 ∧ n≠33) ∧ (n%16=1 ∨ n%16=7) := by
  obtain ⟨lt,p,b,big,hp,e⟩ := hit
  have price := (power_iff ..).mpr ⟨lt,b,e⟩
  have off : n≠33 := by
    intro h
    rw [h,show ways 33 16=2^32 from (odd_half 16).1] at e
    have same := (Nat.pow_right_injective (by decide : 1<2)) e
    obtain ⟨_,a,rfl⟩ := hp
    by_cases z : a=0
    · rw [z,pow_zero] at same;omega
    have : p≤p^a := Nat.le_self_pow z _
    omega
  exact ⟨⟨price,off⟩,(large_options hp big e).imp And.left And.left⟩

theorem two_slots (s : Finset ℕ) (all : ∀ n∈s, LargeBase n) : s.card≤2 := by
  have maps : Set.MapsTo (fun n : ℕ => n%16) (↑s) ↑({1,7} : Finset ℕ) := by
    intro n mem
    simpa only [mem_coe,mem_insert,mem_singleton] using (large_fact (all n mem)).2
  apply le_trans (card_le_card_of_injOn _ maps _) (by decide)
  intro n hn y hy e
  obtain ⟨⟨a,b⟩,_⟩ := large_fact (all n hn)
  obtain ⟨⟨c,d⟩,_⟩ := large_fact (all y hy)
  exact Window.Slots.low_four n y a c b d e

theorem prime_included (h : PrimeHit n) : LargeBase n := by
  obtain ⟨lt,b,p,e⟩ := h
  exact ⟨lt,b,b,long_enough ((power_iff ..).mpr ⟨lt,b,e⟩) (no_halfway p e) e,by_itself p,e⟩

end Window.Inside
