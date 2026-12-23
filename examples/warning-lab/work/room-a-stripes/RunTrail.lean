import RunExamples

noncomputable section
namespace Stripes.Run
open Density Frequency Flow Window.Settling Polynomial
open scoped Classical

variable {k b a d c h m v : ℕ}

theorem mixed_layer (test : small b a d c h 0 1 1 0) :
    Layer (onDisk a d (segment b c)) h 2 := by
  have e := recognized test (R:=X+X^2) (by norm_num [first,coeff_X,coeff_X_pow])
    (by apply (natDegree_add_le _ _).trans_lt; simp)
  have deg : (((X+X^2:ℤ[X]).map red).natDegree)=2 := by
    simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X]
    rw [natDegree_add_eq_right_of_natDegree_lt (by simp),natDegree_X_pow]
  exact deg ▸ from_digit e (fun bad => by rw [bad,natDegree_zero] at deg; contradiction)

structure Note where
  cut : ℕ
  ord : ℕ
  deg : ℕ

def Note.valid (z : Note) (b a d : ℕ) : Bool :=
  let c := z.cut
  let h := z.ord
  decide (c < a ∧ c ≤ b) &&
    (observe b 13 a d c h z.deg ||
    (decide (z.deg=2) && preserves 13 a d c h && small b a d c h 0 1 1 0))

theorem Note.sound {z : Note} (test : z.valid b a d) (lo : a < 2^d)
    (rem : k%2^13=b) : symbol k a d=z.deg+1 := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨far,le⟩,normal|⟨⟨eq,ok⟩,jet⟩⟩ := test
  · exact observed_index lo far le normal rem
  have dv : 2^13 ∣ 2^13*(k/2^13) := dvd_mul_right _ _
  obtain ⟨ready,degree⟩ := transfer dv (mixed_layer jet) ok
  rw [show 2^13*(k/2^13)+b=k by rw [← rem,Nat.div_add_mod]] at ready degree
  have bound : z.cut ≤ k := le.trans (rem ▸ Nat.mod_le _ _)
  have flow := same_symbol lo ready bound
  rw [degree,show samples z.cut a d=0 by rw [samples,ite_eq_right far.not_ge]] at flow
  have := symbol_eq (k:=k) lo
  omega

/-- Follow the sole continuing index three. Both terminal cases carry
    the actual local loss. A zero here is not a global root count. -/
inductive Trail (k : ℕ) : ℕ → ℕ → ℕ → Prop
  | gone {a d : ℕ} (here : symbol k a d=3) (l : symbol k a (d+1)=1)
      (r : symbol k (a+2^d) (d+1)=1) (cost : loss (cleared k) a d=2) : Trail k a d 2
  | divided {a d : ℕ} (here : symbol k a d=3) (l : symbol k a (d+1)=2)
      (r : symbol k (a+2^d) (d+1)=2) (cost : loss (cleared k) a d=0) : Trail k a d 0
  | left {a d u : ℕ} (here : symbol k a d=3) (r : symbol k (a+2^d) (d+1)=1)
      (cost : loss (cleared k) a d=0) (next : Trail k a (d+1) u) : Trail k a d u
  | right {a d u : ℕ} (here : symbol k a d=3) (l : symbol k a (d+1)=1)
      (cost : loss (cleared k) a d=0) (next : Trail k (a+2^d) (d+1) u) : Trail k a d u

def track (b a d v : ℕ) : List (Note × Note) → Bool
  | [] => false
  | (l,r)::xs =>
    (l.valid b a (d+1) && r.valid b (a+2^d) (d+1)) &&
    match l.deg,r.deg with
    | 0,0 => xs.isEmpty && v==2
    | 1,1 => xs.isEmpty && v==0
    | 2,0 => track b a (d+1) v xs
    | 0,2 => track b (a+2^d) (d+1) v xs
    | _,_ => false

theorem track_sound {xs : List (Note × Note)} (rem : k%2^13=b)
    (lo : a < 2^d) (here : symbol k a d=3) (test : track b a d v xs) :
    Trail k a d v := by
  induction xs generalizing a d with
  | nil => contradiction
  | cons entry xs ih =>
    obtain ⟨x,y⟩ := entry
    rw [track,Bool.and_eq_true,Bool.and_eq_true] at test
    obtain ⟨⟨hx,hy⟩,eq⟩ := test
    have low : a < 2^(d+1) := by rw [pow_succ];omega
    have high : a+2^d < 2^(d+1) := by rw [pow_succ];omega
    have l := Note.sound hx low rem
    have r := Note.sound hy high rem
    have f := balance k lo
    split at eq
    · simp only [Bool.and_eq_true,beq_iff_eq] at eq
      rw [eq.2]
      exact .gone here (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true,beq_iff_eq] at eq
      rw [eq.2]
      exact .divided here (by omega) (by omega) (by omega)
    · exact .left here (by omega) (by omega) (ih low (by omega) eq)
    · exact .right here (by omega) (by omega) (ih high (by omega) eq)
    · contradiction

end Stripes.Run
