import RateSteps
import OnePerRoot

/- Re-use the original auxiliary pair and root certificates. Keep the k term
   in the cost of evaluation instead of charging all rows at the k=16 rate. -/
noncomputable section
namespace Ticket
open Window.Roots Window.FiniteHits Window.Settling Window.Warning Window.K
open Window.Derivative Window.Missing Window.Shorter Finset

variable {k u v d x y t j a b : ℕ}

def admitRow (k n : ℕ) := start k≤n.log2 ∧ 2^charge k n.log2 ∣ ways n k

theorem from_offer (hk : 16≤k) (high : start k≤x.log2)
    (h : 2^offer (grade k) k x.log2 ∣ ways x k) : admitRow k x :=
  ⟨high,dvd_trans (Nat.pow_dvd_pow 2 (tariff hk high)) h⟩

theorem old_rows (hk : 16≤k) (r : rare k x) : admitRow k x := by
  obtain ⟨h,q⟩ := (ask k x).mp r
  apply from_offer hk h
  have le : grade k≤31 := by unfold grade;split_ifs <;> omega
  apply dvd_trans _ q
  apply Nat.pow_dvd_pow
  have := Nat.mul_le_mul_right (k*x.log2) le
  unfold offer request
  omega

theorem show_root (hk : 16≤k) (h : admitRow k x) :
    ∃ z∈places k, ∃ i, (8*k+17)*x.log2≤10*i ∧ first k ≤ i ∧ x%2^i=addr i z := by
  obtain ⟨high,pass⟩ := h
  let d := charge k x.log2
  have price : (8*k+17)*x.log2 + 10*cutoff k ≤ 10*d := by
    unfold d charge need
    omega
  have cap := price_safe (by omega : 2≤k)
  have bound := peak_le cap
  have f := (fee_room hk high).1
  have pos : 0<x.log2 := by unfold start at high;omega
  have dep : Deep k (cutoff k) d := by
    unfold Deep
    rw [add_mul,mul_assoc] at price
    omega
  obtain ⟨r,⟨m,al⟩,_⟩ := (all_passes cap dep x).mp pass
  refine ⟨r,m,last k d,?_,(first_le cap).trans (wide cap dep),
    (at_address _ _ _).mp (coarsen (last_le m d) al)⟩
  unfold last
  omega

theorem pay (ht : 2≤t) (large : start k≤u)
    (saved : (8*k+17)*u≤10*a) (low : 5*(t*u)≤v) (high : 2*(v+1)≤15*(t*u))
    (early : j≤t) :
    10*spend k t u v ≤ (8*k+17)*v ∧ spend k t u v ≤ a*(6*t-j) := by
  have cap : 2*(spend k t u v + Window.Difference.cost k) ≤ (8*k+17)*(t*u) := by
    have p := overhead ht large
    unfold spend Window.Shorter.width
    unfold Window.Shorter.width at p
    nlinarith only [p,high]
  constructor
  · nlinarith only [cap,Nat.mul_le_mul_left (8*k+17) low,Nat.zero_le (Window.Difference.cost k)]
  · apply le_trans (b:=a*(5*t)) _ (Nat.mul_le_mul_left a (by omega))
    nlinarith only [cap,Nat.mul_le_mul_left t saved,Nat.zero_le (Window.Difference.cost k)]

theorem forbid (hk : 16≤k) (px : 0<x) (xy : x<y)
    (large : start k≤x.log2) (saved : (8*k+17)*x.log2≤10*a)
    (near : x%2^a=y%2^a) (second : admitRow k y) : False := by
  have pu : 0<x.log2 := by unfold start at large;omega
  have e : x ≡ y [MOD 2^a] := near
  have sep : a≤y.log2 := (Nat.le_log2 (by omega : y≠0)).mpr
    ((Nat.le_of_dvd (by omega : 0<y-x) ((Nat.modEq_iff_dvd' xy.le).mp e)).trans (Nat.sub_le _ _))
  have jump : 29*(16*x.log2)≤32*y.log2 := by
    have s := Nat.mul_le_mul_right x.log2 (show 8*16+17≤8*k+17 by omega)
    omega
  obtain ⟨t,ht,l,h⟩ := scale_choice (le_refl 16) pu jump
  obtain ⟨A,B,p,q,ne,diag⟩ := scaled_pair hk t
  obtain ⟨i,hi,w⟩ := nonzero_value (y:=y) hk ht px large p q ne diag
  obtain ⟨left,right⟩ := pay ht large saved l h hi
  have suff : spend k t x.log2 y.log2 ≤ charge k y.log2 := by unfold charge need;omega
  have fit := dvd_trans (pow_dvd_pow (2:ℤ) suff) (Window.Shorter.value second.2)
  have close : (2:ℤ)^a ∣ (y:ℤ)-x := by exact_mod_cast Nat.modEq_iff_dvd.mp e
  have div := binary_divides diag x y i _ _ fit close right
  have bound := (absolute_floor w div).trans (value_size p q x y i px)
  exact (Nat.pow_lt_pow_right (by decide : 1<2)
    (Nat.lt_succ_self (Window.Shorter.width k t*(x.log2+3)+bits k t+(y.log2+1)))).not_ge bound

theorem ordered (hk : 16≤k) (rx : admitRow k x) (ry : admitRow k y) (lt : x<y)
    (same : x%2^(first k)=y%2^(first k)) : False := by
  obtain ⟨r,rmem,i,lo,u,xr⟩ := show_root hk rx
  obtain ⟨s,smem,j,hi,v,ys⟩ := show_root hk ry
  have eq := (trim u xr).symm.trans (same.trans (trim v ys))
  have inj := card_image_iff.mp ((distinct_iff k (first k)).mpr le_rfl)
  have id : r=s := inj rmem smem eq
  subst s
  have ex : x≠0 := by
    intro ez
    have p := rx.1
    rw [ez] at p
    change start k≤0 at p
    unfold start at p
    omega
  have xy := (Nat.le_log2 (by omega : y≠0)).mpr ((Nat.log2_self_le ex).trans lt.le)
  apply forbid hk (by omega) lt rx.1 (a:=min i j) _ _ ry
  · have m := Nat.mul_le_mul_left (8*k+17) xy
    omega
  · exact (trim (min_le_left _ _) xr).trans (trim (min_le_right _ _) ys).symm

theorem only_one (hk : 16≤k) (rx : admitRow k x) (ry : admitRow k y)
    (same : x%2^(first k)=y%2^(first k)) : x=y := by
  rcases lt_trichotomy x y with lt|e|lt
  · exact (ordered hk rx ry lt same).elim
  · exact e
  · exact (ordered hk ry rx lt same.symm).elim

theorem seats (hk : 16≤k) (s : Finset ℕ) (checked : ∀ n∈s, admitRow k n) :
    s.card≤(places k).card := by
  rw [← (distinct_iff k (first k)).mpr le_rfl]
  refine card_le_card_of_injOn (fun x => x%2^(first k)) ?_ ?_
  · intro x m
    obtain ⟨r,mem,_,_,u,eq⟩ := show_root hk (checked x m)
    exact mem_image.mpr ⟨r,mem,(trim u eq).symm⟩
  · exact fun _ mx _ my e => only_one hk (checked _ mx) (checked _ my) e

end Ticket
