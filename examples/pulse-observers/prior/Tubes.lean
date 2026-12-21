import Limit

/- Outward integer enclosures. The scale is a proof device. The two
   real recurrences are not rounded. A certified block must stay on
   the same side of every payout boundary in both histories. -/
noncomputable section
namespace Tubes
open Leaky Power

def S : ℕ := 1000000000000
def A : ℕ := 514350902183
def B : ℕ := 514350922841
def rate (k : ℕ) : ℝ := (k:ℝ)/S

theorem scale_pos : (0:ℝ)<S := by norm_num [S]

structure Box where
  l : ℕ
  u : ℕ

def holds (z : Box) (x : ℝ) := (z.l:ℝ) ≤ S*x ∧ S*x ≤ (z.u:ℝ)
def raw (k p : ℕ) (z : Box) : Box := ⟨k*z.l/S+p, k*z.u/S+p+2⟩
def cut (z : Box) : Box := ⟨z.l-S,z.u-S⟩
def below (z : Box) : Bool := decide (z.u < S)
def above (z : Box) : Bool := decide (S ≤ z.l)

theorem rounding (k x : ℕ) :
    ((↑(k*x/S:ℕ):ℝ) ≤ rate k*x) ∧ rate k*x ≤ (↑(k*x/S:ℕ):ℝ)+1 := by
  have hp : 0<S := by decide
  have left := Nat.div_mul_le_self (k*x) S
  have right : k*x ≤ (k*x/S+1)*S := by
    have d := Nat.mod_add_div (k*x) S
    have r := Nat.mod_lt (k*x) hp
    rw [add_mul,one_mul,mul_comm (k*x/S)]
    omega
  unfold rate
  rw [div_mul_eq_mul_div, le_div_iff₀ scale_pos, div_le_iff₀ scale_pos]
  constructor
  · exact_mod_cast left
  · exact_mod_cast right

theorem raw_ok {k p : ℕ} {f x : ℝ} {z : Box}
    (e : (p:ℝ) ≤ S*f ∧ S*f ≤ (p:ℝ)+1) (hx : holds z x) :
    holds (raw k p z) (rate k*x+f) := by
  have hp : 0≤rate k := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  have t := mul_le_mul_of_nonneg_left hx.1 hp
  have u := mul_le_mul_of_nonneg_left hx.2 hp
  have l := (rounding k z.l).1
  have r := (rounding k z.u).2
  unfold holds raw
  dsimp
  push_cast
  constructor <;> linarith [e.1,e.2]

theorem no_bonus {k : ℕ} {f x : ℝ} {z : Box} (ok : holds z (rate k*x+f)) (h : below z) :
    bonus (rate k) f x = 0 ∧ holds z (step (rate k) f x) := by
  have b : (z.u:ℝ)<S := by exact_mod_cast (show z.u < S by simpa [below] using h)
  have l : rate k*x+f < 1 := by
    apply lt_of_mul_lt_mul_left _ scale_pos.le
    rw [mul_one]
    exact ok.2.trans_lt b
  have e : bonus (rate k) f x = 0 := ite_eq_right (not_le.mpr l)
  exact ⟨e, by rw [step,e,sub_zero];exact ok⟩

theorem yes_bonus {k : ℕ} {f x : ℝ} {z : Box} (ok : holds z (rate k*x+f)) (h : above z) :
    bonus (rate k) f x = 1 ∧ holds (cut z) (step (rate k) f x) := by
  have b : S ≤ z.l := by simpa [above] using h
  have l : (S:ℝ) ≤ z.l := by exact_mod_cast b
  have u : S ≤ z.u := by
    have t := (l.trans ok.1).trans ok.2
    exact_mod_cast t
  have g : 1 ≤ rate k*x+f := by
    apply le_of_mul_le_mul_left _ scale_pos
    rw [mul_one]
    exact l.trans ok.1
  have e : bonus (rate k) f x = 1 := ite_eq_left g
  refine ⟨e,?_⟩
  rw [step,e]
  unfold holds cut
  dsimp
  rw [Nat.cast_sub b,Nat.cast_sub u]
  constructor <;> linarith [ok.1,ok.2]

theorem price_a : (A:ℝ) ≤ S*a ∧ S*a ≤ (A:ℝ)+1 := by
  norm_num [A,S]
  constructor <;> linarith [params.1,params.2.1]

theorem price_b : (B:ℝ) ≤ S*b ∧ S*b ≤ (B:ℝ)+1 := by
  norm_num [B,S]
  constructor <;> linarith [params.2.2.1,params.2.2.2]

def certify (k : ℕ) (finish : Box → Box → Bool) : ℕ → Box → Box → Bool
  | 0, x, y => finish x y
  | n+1, x, y =>
    let u := raw k A x
    let v := raw k B y
    if below u && below v then certify k finish n u v
    else if above u && above v then certify k finish n (cut u) (cut v)
    else false

def atTime (k : ℕ) (x y : Box) (j : ℕ) : Prop :=
  holds x (bal (rate k) a j) ∧ holds y (bal (rate k) b j)

theorem sound {k : ℕ} {finish : Box → Box → Bool} {n : ℕ} {x y : Box} {j : ℕ}
    (h : certify k finish n x y) (now : atTime k x y j) :
    (∀ i, j ≤ i → i < j+n → extra (rate k) a i = extra (rate k) b i) ∧
    ∃ u v, finish u v = true ∧ atTime k u v (j+n) := by
  induction n generalizing x y j with
  | zero =>
    exact ⟨fun i lo hi => by omega, x, y, h, now⟩
  | succ n ih =>
    have L := raw_ok (k:=k) price_a now.1
    have R := raw_ok (k:=k) price_b now.2
    have proceed {u v} (next : certify k finish n u v)
        (eq : extra (rate k) a j = extra (rate k) b j) (after : atTime k u v (j+1)) :
        (∀ i, j ≤ i → i < j+n.succ → extra (rate k) a i = extra (rate k) b i) ∧
        ∃ l r, finish l r = true ∧ atTime k l r (j+n.succ) := by
      obtain ⟨ok,endp⟩ := ih next after
      rw [show j+n.succ=j+1+n by omega]
      refine ⟨?_,endp⟩
      intro i a₁ a₂
      rcases a₁.eq_or_lt with e|e
      · rwa [← e]
      · exact ok i e a₂
    simp only [certify] at h
    split at h
    · rename_i test
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨el,hl⟩ := no_bonus L l
      obtain ⟨er,hr⟩ := no_bonus R r
      exact proceed h (el.trans er.symm) ⟨hl,hr⟩
    · split at h
      · rename_i test
        obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp test
        obtain ⟨el,hl⟩ := yes_bonus L l
        obtain ⟨er,hr⟩ := yes_bonus R r
        exact proceed h (el.trans er.symm) ⟨hl,hr⟩
      · exact Bool.noConfusion h

end Tubes
