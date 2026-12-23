import Return138
import RunCensus

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

theorem left_alive (b : Live k a n p d (m+1) 1) (pos : 1 ≤ m)
    (r : Reach d p (m+1) N) :
    Live k a n p d m 1 ∧ pairAt k a d m 1=(3,1) := by
  have lt : 1 < 2^m := (show 1 < (2:ℕ)^1 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) pos)
  have old := before b.root r (by decide : Odd 1) lt (Or.inl b.here)
  have right := (old.decision r).2.1
  have more := old.balance
  have := b.here
  exact ⟨old,Prod.ext b.here (show indexAt k a d (m+1) (1+2^m)=1 by omega)⟩

theorem along_left (b : Live k a n p d m 1) (r : Reach d p m N) (t : ℕ) :
    watch k a d 1 1 (m-1+t)=watch k a d m 1 t := by
  induction m generalizing t with
  | zero => have := b.pos;omega
  | succ m ih =>
    by_cases z : m=0
    · subst m;simp
    obtain ⟨old,left⟩ := left_alive b (by omega) r
    rw [show m+1-1+t=m-1+(t+1) by omega,ih old (r.earlier (Nat.le_succ _)),watch]
    simp only [left,ite_true]

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem stops_early (low : k%2^19=518222) :
    Live k 10 4 3 7 6 1 ∧ pairAt k 10 7 6 1=(2,2) := by
  have root : Transfer k 10 4 3 7 := ten.mpr (by omega)
  have top : symbol k 138 13=3 := by
    have dv : 2^19 ∣ 2^19*(k/2^19) := dvd_mul_right _ _
    have reduction := Run.mixed_layer (b:=518222) (a:=138) (d:=13) (c:=28) (h:=46)
      (by decide +kernel)
    obtain ⟨ready,deg⟩ := transfer dv reduction (by decide +kernel)
    rw [show 2^19*(k/2^19)+518222=k by rw [← low,Nat.div_add_mod]] at ready deg
    have flow := same_symbol (by decide : 138 < 2^13) ready (by omega)
    rw [deg,show samples 28 138 13=0 by decide] at flow
    have := symbol_eq (k:=k) (by decide : 138 < 2^13)
    omega
  have left := Run.observed_index (a:=138) (d:=14) (h:=49) (c:=30) (m:=1)
    (b:=518222) (by decide) (by decide) (by decide) (by decide +kernel) low
  have right := Run.observed_index (a:=8330) (d:=14) (h:=49) (c:=30) (m:=1)
    (b:=518222) (by decide) (by decide) (by decide) (by decide +kernel) low
  exact ⟨⟨root,by decide,by decide,top⟩,Prod.ext left right⟩

theorem separated_then_lost (rem : k%2^75=witness) :
    (∀ t, watch k 10 7 1 1 (6+t)=.divided) ∧
      loss (Window.Settling.cleared k) 138 70=2 ∧ (Window.Roots.places k).card+2 ≤ k := by
  obtain ⟨b,eq⟩ := stops_early (k:=k) (by
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (by decide : 19 ≤ 75)),rem];decide)
  have later := return_loss rem
  refine ⟨?_,later,Run.local_cost (by decide : 138 < 2^70) later⟩
  intro t
  have r := reach_of_lt b.root (by decide : baseOrder 7 3+3*6 < 2^7)
  rw [show 6+t=6-1+(t+1) by omega,along_left b r,watch]
  simp [eq]

end Stripes.Deep
