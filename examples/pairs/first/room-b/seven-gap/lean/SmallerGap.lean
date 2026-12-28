import SevenGap
open Stripes.Seven Stripes.SquareTest Stripes.Center Stripes.Slide
noncomputable section
set_option maxHeartbeats 3000000

namespace SmallerGap

def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def allMap (f : (Nat → Nat) → Prop) := ∀ p, f p
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def tested (m u r : Nat) := 15*u < unitWidth m ∧ 2^r ∣ check (unitWidth m) u
def oddK (u : Nat) := Odd u
def surviving := Long
def demand (m : Nat) := m + (m - 4)
def power (d : Nat) := (2:Nat)^d

def IndividualLaw : Prop :=
allN (fun m => iffP (surviving m)
  (both (leN 28 m) (someN (fun u => both (oddK u) (tested m u (demand m))))))

def InheritedLaw : Prop :=
allN (fun m => allN (fun n => implies (surviving m) (implies (surviving n)
  (implies (ltN m n) (leN (timesN 2 m) (plusN n 22))))))

def IntervalLaw : Prop :=
allN (fun m => allN (fun n => allN (fun u => allN (fun v => allN (fun d =>
  implies (leN 28 m) (implies (leN (plusN m 6) n)
    (implies (tested m u d) (implies (tested n v d) (leN d (plusN n 13))))))))))

def TighterLaw : Prop :=
allN (fun m => allN (fun n => implies (surviving m) (implies (surviving n)
  (implies (ltN m n) (leN (timesN 2 m) (plusN n 17))))))

def SequenceLaw : Prop :=
allMap (fun f => allN (fun t =>
  implies (allN (fun i => implies (leN i t) (surviving (f i))))
    (implies (allN (fun i => implies (ltN i t) (ltN (f i) (f (nextN i)))))
      (leN (plusN 17 (timesN 11 (power t))) (f t)))))

private theorem translated {r z : Nat} (paid : 2^r ∣ 449*z^2+15*201601^2) :
    High (target*(z:ℚ)^2-(↑(1:ℕ):ℚ)) (r:ℤ) := by
  rw [← unit_mul (by decide : Odd (15*201601^2:ℕ))]
  convert (power_div paid).neg using 1
  unfold target
  push_cast
  ring

theorem individual_law : IndividualLaw := by
  intro m
  constructor
  · rintro ⟨lo,u,a,b,h⟩
    exact ⟨lo,u,a,b,(Stripes.Seven.criterion lo a (by omega : m-4+4≤m)).mp h⟩
  · rintro ⟨lo,u,a,b,h⟩
    change 28≤m at lo
    exact ⟨lo,u,a,b,(Stripes.Seven.criterion lo a (by omega : m-4+4≤m)).mpr h⟩

theorem inherited_law : InheritedLaw := by
  intro m n A B L
  exact Stripes.Seven.near_double A B L

theorem interval_law : IntervalLaw := by
  rintro m n u v d lo sep ⟨uFit,du⟩ ⟨vFit,dv⟩
  change 28≤m at lo
  change m+6≤n at sep
  change d≤n+13
  by_contra! bad
  let h := n+13
  let x := shifted (unitWidth m) u
  let y := shifted (unitWidth n) v
  let z := y-10*2^h
  have growth : 64*unitWidth m ≤ unitWidth n := by
    rw [unitWidth,unitWidth,show (64:ℕ)=2^6 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have width : 2^h = 32768*unitWidth n := by
    rw [unitWidth,show (32768:Nat)=2^15 by decide,←pow_add]
    congr 1
    omega
  have positive : 0<x := by unfold x shifted; omega
  have gap : x<z := by unfold z x y shifted; omega
  have cap : x+z < 2^h := by unfold z x y shifted; omega
  have offset : y=z+10*2^h := by unfold z;omega
  have room : 2^(h+1) ∣ (2:Nat)^d := pow_dvd_pow 2 (by omega)
  have uRead : 2^(h+1) ∣ 449*x^2+15*201601^2 := dvd_trans room du
  have vRead : 2^(h+1) ∣ 449*y^2+15*201601^2 := dvd_trans room dv
  have reduced : 2^(h+1) ∣ 449*z^2+15*201601^2 := by
    have step : y ≡ z [MOD 2^(h+1)] := by
      rw [offset,pow_succ]
      exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega)).mpr
        (by rw [Nat.add_sub_cancel_left]; exact ⟨5, by ring⟩))
    exact (((step.pow 2).mul_left 449).add_right (15*201601^2)).dvd_iff
      (dvd_refl _) |>.mp vRead
  have unit : Stripes.OrderTwo 0 (↑(1:ℕ):ℤ) := Stripes.OrderTwo.unit (by decide)
  exact gap.ne (Stripes.SquareTest.same_target (translated uRead) (translated reduced)
    positive unit cap (by omega))

theorem tighter_law : TighterLaw := by
  intro m n A B L
  have prior : 2*m≤n+22 := inherited_law m n A B L
  obtain ⟨lo,u,_,U⟩ := (individual_law m).mp A
  obtain ⟨_,v,_,small,V⟩ := (individual_law n).mp B
  change 28≤m at lo
  change m<n at L
  have D : 2^(demand m) ∣ (2:Nat)^demand n := pow_dvd_pow _ (by unfold demand;omega)
  have pay : demand m≤n+13 :=
    interval_law m n u v (demand m) lo (by change m+6≤n;omega) U ⟨small,dvd_trans D V⟩
  unfold demand at pay
  change 2*m ≤ n+17
  omega

theorem sequence_law : SequenceLaw := by
  intro f t A B
  change 17 + 11 * 2^t ≤ f t
  induction t with
  | zero => exact ((individual_law _).mp (A 0 (Nat.zero_le 0))).1
  | succ i ih =>
    have H := ih (fun j h => A j (Nat.le_trans h (Nat.le_succ i)))
      (fun j h => B j (Nat.lt_succ_of_lt h))
    have J : 2*f i ≤ f (i+1)+17 := tighter_law _ _ (A i (Nat.le_succ i))
      (A (i+1) le_rfl) (B i (Nat.lt_succ_self i))
    rw [pow_succ]
    omega

end SmallerGap
