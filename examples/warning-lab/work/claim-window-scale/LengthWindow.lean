import Prices
import FactorialMargin
namespace Window.Scale
open Window.EvenRoot Window.Turn Window.K Window.Warning

theorem inc {n r b c m : ℕ} (pos : 0<m) (lt : n<r)
    (h : ways n (2*m)=2^b) (f : ways r (2*m)=2^c) : b<c := by
  have p := (strictMono_nat_of_lt_succ (fun i => grows i (2*m) (by omega))) lt
  change ways n (2*m)<ways r (2*m) at p
  rw [h,f] at p
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp p

def BandHit (m v w n : ℕ) := Extra n (2*m) ∧ 2^v≤n ∧ n<2^(v+w)

structure Room (m v w : ℕ) : Prop where
  positive : 0<m
  ready : BaseReady m v
  square : (2*m)^2≤2^v
  length : ∃ a d, Price m a ∧ d+a≤v*depth m ∧ m*w≤d+credit m

theorem distinguish {n r m b c v w : ℕ} (space : Room m v w)
    (hn : BandHit m v w n) (hr : BandHit m v w r)
    (h : ways n (2*m)=2^b) (f : ways r (2*m)=2^c) (lt : n<r) : b%2≠c%2 := by
  intro e
  obtain ⟨pos,ready,sq,a,d,paid,scale,ok⟩ := space
  have q : r<n*2^w := by
    apply hr.2.2.trans_le
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hn.2.1
  have s := sharp_spread (by omega : 2≤2*m) (by omega)
    (sq.trans hn.2.1) lt.le q h f e
  have gap := same_parity pos h f lt.le (pay pos ready paid hn.2.1 scale) (inc pos lt h f) e
  rw [Nat.mul_assoc] at s
  omega

def label (n m : ℕ) : Fin 2 := ⟨(ways n (2*m)).log2%2,by omega⟩

theorem separate {m n r v w : ℕ} (space : Room m v w)
    (a : BandHit m v w n) (b : BandHit m v w r) (e : label n m=label r m) : n=r := by
  obtain ⟨_,i,hi⟩ := (power_iff _ _).mp a.1
  obtain ⟨_,j,hj⟩ := (power_iff _ _).mp b.1
  have same := congrArg Fin.val e
  simp only [label,hi,hj,Nat.log2_two_pow] at same
  rcases Nat.lt_trichotomy n r with l|l|l
  · exact (distinguish space a b hi hj l same).elim
  · exact l
  · exact (distinguish space b a hj hi l same.symm).elim

theorem two_max {m v w : ℕ} (space : Room m v w)
    (s : Finset ℕ) (h : ∀ n∈s, BandHit m v w n) : s.card≤2 := by
  have inj : Set.InjOn (fun n => label n m) s :=
    fun x hx y hy eq => separate space (h x hx) (h y hy) eq
  have a := Finset.card_image_of_injOn inj
  rw [←a]
  simpa using (Finset.card_le_univ (s.image (fun n => label n m)))

end Window.Scale
