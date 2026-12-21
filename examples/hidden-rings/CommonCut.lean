import Coalition

/- Pick one cut, twice the longest block. Every recording that could
   agree on its own will be constant on each block we actually touch. -/
noncomputable section
namespace CommonCut
open GapWord Hidden Camera Calendar Pattern Coalition Precision Watch WindowPeriod
open WindowDeal TwoEnds
variable {n k D m : ℕ} {w : Rates} {p q : Word}

def cut (n : ℕ) := 2*longest (n+2)
def slots (n : ℕ) := (n+2).minFac-2

theorem ready (comp : ¬Nat.Prime (n+2)) (odd : (n+2)%2=1) :
    cut n≤n ∧ late (n+2) (cut n) := by
  obtain ⟨l,u,d,g⟩ := maximum (by omega) comp
  exact ⟨Recording.room odd _ l u d,fun j x y h => Nat.mul_le_mul_left 2 (g j x y h)⟩

theorem now (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2))
    (odd : (n+2)%2=1) :
    0<slots n ∧ solo n w D n (slots n) := by
  have z : 3≤(n+2).minFac := by
    have l := (Nat.minFac_prime (by omega : n+2≠1)).two_le
    by_contra! e
    have f := Nat.minFac_dvd (n+2)
    rw [show (n+2).minFac=2 by omega] at f
    have := Nat.mod_eq_zero_of_dvd f
    omega
  have pos : 0<slots n := by unfold slots;omega
  obtain ⟨b,t⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine ⟨pos,?_⟩
  rw [solo,Arrival.first a le_rfl pos,t,← Precision.exact_start (b:=b) a le_rfl,latest a comp]
  unfold slots at t
  omega

theorem width (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2))
    (l : k≤n) (g : solo n w D k (m+1)) :
    cut n≤k ∧ ∀ d, 2≤d → d<n+2 → d∣n+2 → cut n+m*d≤k := by
  have z := ((Arrival.first a l (by omega : 0<m+1)).mp g).resolve_left comp
  change (m+2)*longest (n+2)≤k at z
  rw [Nat.add_mul] at z
  unfold cut
  refine ⟨by omega,?_⟩
  intro d x y v
  have u := Nat.mul_le_mul_left m ((maximum (by omega) comp).2.2.2 d x y v)
  omega

theorem parent (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2))
    (l : cut n≤n) (g : late (n+2) (cut n)) (odd : (n+2)%2=1)
    {d : Tag} (x : p∈block n (cut n) d)
    (z : transfer l g odd p≠0) (y : q∈block n (cut n) d)
    (le : k≤n) (cam : solo n w D k m) (pos : 0<m) :
    record m (n-k) p=record m (n-k) q := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨v,u⟩ := width a comp le cam
  exact Activity.constant l g odd le v u x z y

theorem prepend (l : k≤n) (u : Word)
    (e : record m (n-k) p=record m (n-k) q) :
    record m (u.length+n-k) (u++p)=record m (u.length+n-k) (u++q) := by
  rw [record,record,Prod.mk.injEq] at e ⊢
  rw [List.take_append,List.take_append,List.drop_append,List.drop_append,
    show u.length+n-k-u.length=n-k by omega,e.1,
    List.drop_eq_nil_of_le (by omega : u.length≤u.length+n-k),List.nil_append,List.nil_append,e.2]
  exact ⟨rfl,rfl⟩

end CommonCut
