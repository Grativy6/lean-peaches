import Hundredths

/- Exact local inputs used on the Rocq side. Each is discharged here
   without a uniqueness or list-length conclusion among its hypotheses. -/
set_option exponentiation.threshold 1100000
noncomputable section
namespace Engine
open Polynomial Window.K Window.Warning Window.Roots Window.Settling Window.Rung
open Window.Witness Window.FiniteHits Window.Slots Window.Samples Window.Census ShortRate

def Evaluation (k x y m d H r : ℕ) :=
  ∃ (j : ℕ) (w : ℤ), j ≤ r ∧ w ≠ 0 ∧ w.natAbs < 2^(Bill x.log2 y.log2 d H) ∧
    ∀ D : ℤ, D ∣ (ways y k:ℤ) → D ∣ ((x:ℤ)-y)^(m-j) → D ∣ w

theorem from_value {k x y m d H r j : ℕ} {A B : ℤ[X]}
    (p : Box A d (2^H)) (q : Box B d (2^H)) (diag : Diagonal (cleared k) m A B)
    (pos : 0<x) (le : j≤r) (win : (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ) ≠ 0) :
    Evaluation k x y m d H r := by
  refine ⟨j,_,le,win,(value_size p q x y j pos).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),?_⟩
  intro D paid near
  apply value_divides diag x y j _ near
  rw [cleared_at]
  exact dvd_mul_of_dvd_right paid _

theorem early16 (x d : ℕ) (pos : 16<x) (lo : x.log2<ShortRate.base) (paid : 2^d∣ways x 16) :
    d ≤ x.log2+27 ∧ (x≠33 → d ≤ x.log2+18) := by
  have nz : x≠0 := by omega
  have hi : early x := (Nat.log2_lt nz).mp lo
  exact ⟨tight_all _ _ hi paid, fun ne => tight_depth _ _ hi ne paid⟩

theorem at16 {x : ℕ} (y : ℕ) (pos : 16<x) (hx0 : ShortRate.base≤x.log2)
    {m d H r : ℕ} (choice : method m d H r) : Evaluation 16 x y m d H r := by
  rcases choice with ⟨rfl,room,sm,bound,positive⟩ | ⟨t,six,rfl,rfl,rfl,rfl⟩
  · have fit : (d+1+(H-1)+(perStep 16+1)*(d+1)+2)*16*m < 2*((H-1)*(d+1)) := by
      rw [show perStep 16=11 by decide,
          show d+1+(H-1)+(11+1)*(d+1)+2=H-1+13*(d+1)+2 by ring]
      exact room
    obtain ⟨A,B,p,q,ne,diag⟩ := tight_pair (by decide) rfl fit
    rw [Nat.sub_add_cancel positive] at p q
    obtain ⟨j,le,win⟩ := first_order (y:=y) (bound.trans hx0) p q diag ne sm
    exact from_value p q diag (by omega) le win
  · obtain ⟨A,B,p,q,ne,diag⟩ := stretched (by omega : 0<t)
    obtain ⟨R,sz,zeros⟩ := binary_roots 4
    have sm : 513*t<(R.card-1)*(64*t) := by rw [sz];omega
    have room : 2*(513*t)<R.card*(64*t-1)+(2*t+17) := by rw [sz];omega
    obtain ⟨j,le,win⟩ := witness zeros (by omega) diag ne p.deg q.deg sm room
      x y (nonzero_row _ _)
    exact from_value p q diag (by omega) le win

def Options (k F A m d H r : ℕ) :=
  (m=20 ∧ d=13*k ∧ H=F ∧ r=1) ∨
  (∃ t, 3≤t ∧ m=32*t ∧ d=(16*k+1)*t ∧ H=A*t ∧ r=2*t+k+1)

def Offers (k F A : ℕ) := ∀ x y : ℕ, k<x → 262146≤x.log2 →
  ∀ m d H r, Options k F A m d H r → Evaluation k x y m d H r

theorem from_table {k b : ℕ} {S : Finset Seed} (hk : 16≤k)
    (table : Table k b S) (low : budget k≤262146) : Offers k (sizeBits k) (allowance k) := by
  intro x y pos large m d H r offer
  have pk : 0<k := by omega
  obtain ⟨R,card,zeros⟩ := roots_of_seeds pk S (fun a ha => (table.good a ha).1) table.apart
  have full := card.trans table.size
  rcases offer with ⟨rfl,rfl,rfl,rfl⟩ | ⟨t,three,rfl,rfl,rfl,rfl⟩
  · obtain ⟨A,B,p,q,ne,diag⟩ := fixed_pair pk
    obtain ⟨j,le,win⟩ := one_of_two (y:=y) hk zeros full diag ne p q (low.trans large)
    exact from_value p q diag (by omega) le win
  · have pt : 0<t := by omega
    obtain ⟨A,B,p,q,ne,diag⟩ := make k t pk pt
    have small : (16*k+1)*t < (R.card-1)*(32*t) := by
      rw [full,←Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pt
    have room : 2*((16*k+1)*t) < R.card*(32*t-1)+(2*t+k+1) := by
      rw [full]
      exact (scale_room (by omega : 3≤k) pt).2
    obtain ⟨j,le,win⟩ := witness zeros (by omega) diag ne p.deg q.deg small room
      x y (nonzero_row k x)
    exact from_value p q diag (by omega) le win

theorem at18 : Offers 18 90483 9219679 :=
  from_table (by decide) table18 (by decide +kernel)

theorem at20 : Offers 20 111455 12610807 :=
  from_table (by decide) table20 (by decide +kernel)

theorem front18 (n : ℕ) (hi : n.log2<262146) (h : Extra n 18) : n=37 := by
  have live := (power_iff _ _).mp h
  have nz : n≠0 := by omega
  have lt : n.log2<1048578 := by omega
  exact (eighteen_million n ((Nat.log2_lt nz).mp lt)).mp h

theorem front20 (n : ℕ) (hi : n.log2<262146) (h : Extra n 20) : n=41 := by
  have live := (power_iff _ _).mp h
  have nz : n≠0 := by omega
  exact (twenty_prefix n ((Nat.log2_lt nz).mp hi)).mp h

end Engine
