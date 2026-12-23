import Repeated
import Mathlib.NumberTheory.Padics.Hensel

/- The negative side has a finite witness too. It is enough to supply
   a square factor and one point that satisfies Hensel's inequality. -/
noncomputable section
namespace Window.Settling
open Polynomial Window.Census

def Liftable (a d : ℤ) (e : ℕ) : Prop :=
  (2:ℤ)^(2*e+1) ∣ a ∧ (2:ℤ)^e ∣ d ∧ ¬ (2:ℤ)^(e+1) ∣ d

instance (a d : ℤ) (e : ℕ) : Decidable (Liftable a d e) := by
  unfold Liftable
  infer_instance

def Strong (g : ℤ[X]) (x : D) := ‖aeval x g‖ < ‖aeval x g.derivative‖^2

def Counter (k y : ℕ) : Prop :=
  ∃ (g u : ℤ[X]) (n e : ℕ), level k y = g^2*u ∧
    Liftable (g.eval (n:ℤ)) (g.derivative.eval (n:ℤ)) e

theorem exact_norm (x : ℤ) (e : ℕ) :
    ((2:ℤ)^e ∣ x ∧ ¬(2:ℤ)^(e+1) ∣ x) ↔ ‖(x:D)‖ = ((2:ℕ):ℝ)^(-(e:ℤ)) := by
  have step := PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (p:=2) (x:D) (-(e:ℤ))
  rw [show -(e:ℤ)-1= -((e+1:ℕ):ℤ) by omega] at step
  have le := PadicInt.norm_int_le_pow_iff_dvd (p:=2) (k:=x) (n:=e)
  have low := PadicInt.norm_int_le_pow_iff_dvd (p:=2) (k:=x) (n:=e+1)
  rw [Nat.cast_ofNat (R:=ℤ)] at le low
  rw [←le,←low,←step,not_lt,le_antisymm_iff]

theorem norm_test (x d : ℤ) :
    ‖(x:D)‖ < ‖(d:D)‖^2 ↔ ∃ e, Liftable x d e := by
  have below (e : ℕ) : ‖(x:D)‖ < (((2:ℕ):ℝ)^(-(e:ℤ)))^2 ↔ (2:ℤ)^(2*e+1) ∣ x := by
    have h := PadicInt.norm_int_le_pow_iff_dvd (p:=2) (k:=x) (n:=2*e+1)
    rw [Nat.cast_ofNat (R:=ℤ)] at h
    rw [←h,←zpow_natCast,←zpow_mul,PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one,
      show -(e:ℤ)*(2:ℕ)-1= -((2*e+1:ℕ):ℤ) by omega]
  constructor
  · intro h
    have ne : (d:D) ≠ 0 := by
      intro eq
      rw [eq,norm_zero,zero_pow (by decide : 2≠0)] at h
      exact not_lt_of_ge (norm_nonneg _) h
    have r := PadicInt.norm_eq_zpow_neg_valuation ne
    rw [r] at h
    exact ⟨_,(below _).mp h,(exact_norm d _).mpr r⟩
  · rintro ⟨e,pass,exact'⟩
    rw [(exact_norm _ _).mp exact']
    exact (below _).mpr pass

theorem nat_test (g : ℤ[X]) (n : ℕ) :
    Strong g n ↔ ∃ e, Liftable (g.eval (n:ℤ)) (g.derivative.eval (n:ℤ)) e := by
  rw [←norm_test,Strong,aeval_def,aeval_def,←eval_map,←eval_map]
  simp

theorem finite_neighbour (g : ℤ[X]) (x : D) (root : aeval x g=0)
    (simple : aeval x g.derivative ≠ 0) :
    ∃ n : ℕ, ∃ e, Liftable (g.eval (n:ℤ)) (g.derivative.eval (n:ℤ)) e := by
  have good : IsOpen {z : D | Strong g z} :=
    isOpen_lt g.continuous_aeval.norm (g.derivative.continuous_aeval.norm.pow 2)
  have hx : Strong g x := by
    rw [Strong,root,norm_zero]
    exact pow_pos (norm_pos_iff.mpr simple) _
  obtain ⟨n,hn⟩ := PadicInt.denseRange_natCast.exists_mem_open good ⟨x,hx⟩
  exact ⟨n,(nat_test _ _).mp hn⟩

theorem evaluated (k y : ℕ) (x : D) :
    aeval x (level k y) = 0 ∧ aeval x (level k y).derivative = 0 ↔
      (binaryPolynomial k).eval x = (k.factorial:D)*y ∧
      (binaryPolynomial k).derivative.eval x = 0 := by
  rw [level,derivative_sub,derivative_C,sub_zero,map_sub,aeval_C,sub_eq_zero,
      binaryPolynomial,derivative_map]
  simp only [aeval_def,eval_map,map_mul,map_natCast]
  rfl

theorem countercheck (k y : ℕ) (hk : 0<k) :
    Counter k y ↔ ¬Fixed k (fun _ => y) := by
  have r : Reports (y:D) (fun _ => y) := fun _ => map_natCast _ _
  rw [←exceptional_iff hk r]
  constructor
  · rintro ⟨g,u,n,e,eq,pass⟩
    have h := (nat_test g n).mpr ⟨e,pass⟩
    obtain ⟨x,hx,_⟩ := hensels_lemma h
    refine ⟨x,(evaluated _ _ _).mp ?_⟩
    rw [eq,pow_two,derivative_mul,derivative_mul]
    simp [hx]
  · rintro ⟨x,hx⟩
    obtain ⟨a,b⟩ := (evaluated _ _ _).mpr hx
    obtain ⟨g,_,_,⟨u,h⟩,z,s⟩ := simple_witness x (level_degree _ _ hk).1 a b
    obtain ⟨n,e,pass⟩ := finite_neighbour g x z s
    exact ⟨g,u,n,e,h,pass⟩

end Window.Settling
