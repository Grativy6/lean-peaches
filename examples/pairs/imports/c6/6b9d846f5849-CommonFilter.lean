import AtHundred
import QuestionOrder
import OfferSheet

/- Use the original neighbor theorems to get past 16, then bring the
   exponent screen back in. The independent proof goes in the other
   order and uses the modulus-25 restriction to shorten the tables. -/
noncomputable section
namespace Filtered
open Window.Hundred Window.Exponents Window.K Window.Warning Finset
open Window.Cofactor
set_option maxRecDepth 65536

variable {n a p e b : ℕ}

def Inputs :=
  (∀ x d : ℕ, 16<x → x.log2<ShortRate.base → 2^d∣ways x 16 →
    d≤x.log2+27 ∧ (x≠33 → d≤x.log2+18)) ∧
  (∀ x y : ℕ, 16<x → x<y → ShortRate.base≤x.log2 → ∀ m d H r : ℕ,
    ShortRate.method m d H r → Engine.Evaluation 16 x y m d H r)

theorem supply : Inputs :=
  ⟨Engine.early16,fun _ y pos _ lo _ _ _ _ offered => Engine.at16 y pos lo offered⟩

theorem in_period (lo : 0<a) (hi : a≤100) : a∣Nat.lcmUpto 100 :=
  Finset.dvd_lcm (f:=id) (s:=Icc 1 100) (b:=a) (mem_Icc.mpr ⟨lo,hi⟩)

theorem prime_and_label (late : 33<n) (lo : 1≤a) (hi : a≤3) (pr : Nat.Prime p)
    (pos : 0<e) (eq : ways n 16=2^(a*p^e)) :
    100<p ∧ (a*p^e)%ceiling=a := by
  have size : 16<p := by
    rcases (by omega : a=1 ∨ a=2 ∨ a=3) with h|h
    · subst a
      rw [one_mul] at eq
      have u := (Window.Signs.first_only pr (by omega : 16<n) (by omega) eq).2.2.1.1
      omega
    exact (regular h pr (by omega) (by omega) eq).1
  have no : ¬ Nat.lcmUpto 100 ∣ a*p^e := by
    intro d
    have bound := leftover pr (by decide : 100≠0) lo d
    rw [is_lcm] at bound
    unfold ceiling at bound
    omega
  have excludes : ¬p∣32 := by
    intro v
    have it : p∣2 := pr.dvd_of_dvd_pow (show p∣2^5 from v)
    have := Nat.le_of_dvd (by decide : 0<2) it
    omega
  have free : ¬p∣Nat.lcmUpto 100 := fun d => no (forces at_hundred d size excludes eq
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : e≠0)) _))
  have large : 100<p := lt_of_not_ge (fun h => free (in_period pr.pos h))
  refine ⟨large,?_⟩
  rw [←is_lcm]
  let m := Nat.lcmUpto 100
  let r := a*p^e%m
  have rn : r≠0 := fun h => no (Nat.dvd_of_mod_eq_zero h)
  have small : r≤16 ∨ r=32 := actual at_hundred eq
  have rd : r∣m := in_period (by omega) (by omega)
  have unit := (pr.coprime_iff_not_dvd.mpr free).pow_left e
  have congr : r ≡ a*p^e [MOD m] := Nat.mod_mod _ _
  change r=a
  calc
    r = Nat.gcd r m := (Nat.gcd_eq_left rd).symm
    _ = Nat.gcd (a*p^e) m := congr.gcd_eq
    _ = a := by
      rw [Nat.gcd_comm,mul_comm,unit.gcd_mul_left_cancel_right,Nat.gcd_comm]
      exact Nat.gcd_eq_left (in_period lo (by omega))

theorem steps (n : ℕ) : ways n 16 ≡ ways (n%125) 16 [MOD 25] := by
  have l := Window.Signs.all_rows 16 (n%125) (n-n%125)
  rw [Nat.add_sub_of_le (Nat.mod_le ..),Window.Inside.constants.1] at l
  have h : 125∣n-n%125 := by
    exact (Nat.modEq_iff_dvd' (Nat.mod_le n 125)).mp (Nat.mod_mod _ _)
  exact (l.of_dvd h).cancel_left_div_gcd (by decide)

set_option maxHeartbeats 3600000 in
theorem short_table : ∀ j : Fin 125, (along j.val 16).2%25=4 →
    j.val%25=2 ∨ j.val%25=6 ∨ j.val%25=10 := by decide +kernel

theorem three_residues (eq : ways n 16=2^b) (label : b%ceiling=2) :
    n%25=2 ∨ n%25=6 ∨ n%25=10 := by
  have e : b ≡ 2 [MOD ceiling] := label
  have t : b%20=2 := e.of_dvd (by decide : 20∣ceiling)
  have h : 2^b ≡ 4 [MOD 25] := by
    rw [←Nat.mod_add_div b 20,t,pow_add,pow_mul]
    exact (Nat.ModEq.refl _).mul ((show 2^20 ≡ 1 [MOD 25] by decide).pow (b/20)) |>.trans
      (by rw [one_pow];exact Nat.ModEq.refl _)
  have f := steps n
  rw [eq] at f
  have tiny := short_table ⟨n%125, Nat.mod_lt _ (by decide)⟩
  simp only [along_exact,Nat.mod_mod_of_dvd n (by decide : 25∣125)] at tiny
  exact tiny (f.symm.trans h)

end Filtered

namespace Filtered
open Window.Cofactor Window.K Window.Warning Finset

theorem four (xs : List ℕ) (unique : xs.Nodup)
    (ok : ∀ n∈xs, continuation n) : xs.length≤4 := by
  have enough := Finset.card_le_card_of_injOn (s:=xs.toFinset) (t:=univ) pick
    (fun _ _ => mem_univ _) (by
      intro x hx y hy eq
      exact collision (ok x (List.mem_toFinset.mp hx)) (ok y (List.mem_toFinset.mp hy)) eq)
  rw [List.toFinset_card_of_nodup unique,card_univ,Fintype.card_fin] at enough
  exact enough

theorem landing (n : ℕ) (late : 33<n) (a p e : ℕ) (pa : 1≤a) (qa : a≤3)
    (pr : Nat.Prime p) (positive : 0<e) (hit : ways n 16=2^(a*p^e)) : Located n a :=
  locate pa qa (by omega) ⟨by omega,p,e,pr,positive,hit⟩

theorem plain (n : ℕ) (h : Window.Inside.PrimeHit n) :
    16<n ∧ ∃ b, Nat.Prime b ∧ (∑ i ∈ range 17, n.choose i)=2^b := by
  rw [←Window.Center.standard_count]
  exact h

end Filtered
