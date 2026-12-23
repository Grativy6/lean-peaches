import PublicMeter
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {F : R[X]} {i w d n : ℕ} {f : ℕ → ℕ}

def Base (F : R[X]) (w : ℕ) := ∀ n : ℕ, Passes F w n

theorem Record.floor (h : Record F s f) (basic : Base F w) (hi : i∈s) :
    w≤rent s i+f i := by
  by_contra! gt
  have e := dvd_sub (basic i) (basic (i+2^(f i)))
  have next := first_new i (f i)
  have alone := h.precision hi (Nat.ModEq.refl i) next.1.symm (f i+1)
  rw [←add_assoc] at alone
  exact next.2 (alone.mp (dvd_trans (pow_dvd_pow _ gt) e))

theorem inside_product (hi : i∈s) (reach : radius s i≤d)
    (hx : n≡i [MOD 2^d]) :
    (2:R)^(rent s i+d)∣(rootsAt s).eval (n:R) := by
  rw [remove_one hi,pow_add,mul_comm]
  have v : differences s i ∣ (withoutNode s i).eval (n:R) := by
    simpa only [withoutNode,differences,distProd,eval_prod,eval_sub,eval_X,eval_C] using
      (inside reach hx).div
  exact mul_dvd_mul ((cast_same ..).mpr hx) (dvd_trans (rent_exact s i).1 v)

theorem outside_product (hi : i∈s) (x : R) (no : ¬ n≡i [MOD 2^d]) (paid : (2:R)^d ∣ x) :
    2*(rootsAt s).eval (n:R)∣x*(withoutNode s i).eval (n:R) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by
    rintro rfl;exact no (by simp [Nat.ModEq,Nat.mod_one]))
  rw [remove_one hi,←mul_assoc]
  rw [pow_succ'] at paid
  exact mul_dvd_mul_right (dvd_trans (mul_dvd_mul_left _ (mismatch no)) paid) _

theorem Record.beyond (h : Record F s f) (pos : s.Nonempty) (miss : ¬Observed s f n) :
    ∃ a : R, Block.One a ∧ F.eval (n:R)=(rootsAt s).eval (n:R)*a := by
  obtain ⟨c,C,E⟩ := formula h.mono h.deg pos h.pay
  have small : 2*(rootsAt s).eval (n:R) ∣ (adjust s c).eval (n:R) := by
    rw [adjust,eval_finsetSum]
    apply Finset.dvd_sum
    intro j hj
    rw [eval_mul,eval_C]
    exact outside_product hj _ (fun e => miss ⟨j,hj,e⟩) (C j hj)
  obtain ⟨a,A⟩ := small
  refine ⟨1+2*a,⟨a,by ring⟩,?_⟩
  rw [E,eval_add,A];ring

theorem Record.base_product (h : Record F s f) (basic : Base F w) (pos : s.Nonempty) :
    Base (rootsAt s) w := by
  intro x
  by_cases a : Observed s f x
  · obtain ⟨i,hi,hx⟩ := a
    exact dvd_trans (pow_dvd_pow _ (h.floor basic hi)) (inside_product hi (h.sep i hi) hx)
  obtain ⟨z,oz,E⟩ := h.beyond pos a
  exact (oz.cancel w _).mp (by rw [←E]; exact basic x)

theorem move_safe (basic : Base (rootsAt s) w) (hi : i∈s)
    (d : ℕ) (sep : radius s i≤d+1) (enough : w≤rent s i+d) (x : ℕ) :
    (2:R)^w ∣ 2^d*(withoutNode s i).eval (x:R) := by
  by_cases near : x≡i [MOD 2^(d+1)]
  · have v : differences s i ∣ (withoutNode s i).eval (x:R) := by
      simpa only [withoutNode,differences,distProd,eval_prod,eval_sub,eval_X,eval_C] using
        (inside sep near).div
    apply dvd_trans (pow_dvd_pow _ enough)
    rw [pow_add,mul_comm]
    exact mul_dvd_mul_left _ (dvd_trans (rent_exact s i).1 v)
  have a := basic x
  rw [Passes,remove_one hi] at a
  exact dvd_trans a (mul_dvd_mul_right (mismatch near) _)

theorem scaled_all (k : ℕ) (fact : HasDepth k.factorial w) : Base (reports k) w := by
  intro n
  rw [Passes,reports_at,cast_dvd]
  exact dvd_mul_of_dvd_left fact.1 _

theorem Meter.product {k a : ℕ} (H : Meter k a w s) :
    Base (rootsAt s) w := by
  have proof := H.valid (y:=0) (dvd_zero _)
  apply proof.base_product _ H.present
  simpa [shiftedCount] using scaled_all k H.factorial

end Window.Addresses
