import Boxes14
import Force14
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Fourteen

def odd (x : D) : Dˣ :=
  if h : x ≠ 0 then PadicInt.unitCoeff h else 1

theorem odd_val (x : D) (hx : x ≠ 0) :
    x = (odd x:D) * 2^x.valuation := by
  simpa [odd,hx] using PadicInt.unitCoeff_spec hx


def valSum (w : H → J → ℕ) (x : V) (i : H) := ∑ j, x j * w i j
def oddProd (u : H → J → Dˣ) (x : V) (i : H) : Dˣ := ∏ j, u i j ^ x j

theorem ev_word (g : J → Poly) (r : H → D) (hr : ∀ i, f (r i)=0)
    (w : H → J → ℕ) (u : H → J → Dˣ)
    (cert : ∀ i j, see (r i) (g j) = (u i j:D)*2^(w i j)) (x : V) (i : H) :
    see (r i) (word g x) = (oddProd u x i:D) * 2^(valSum w x i) := by
  rw [word_at _ (hr i)]
  simp only [cert,mul_pow,prod_mul_distrib,oddProd,valSum]
  congr 1
  rw [←prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [← pow_mul,Nat.mul_comm]

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Only the twelve ordinary roots have to agree in the conclusion.
theorem dependent (g : J → Poly) (hg : ∀ j, Pure (g j))
    {r : H → D} {a₀ b₀ : D} (hr : LocalFrame r a₀ b₀) :
    ∃ a b : V, a ≠ b ∧ ∀ i, see (r i) (word g a) = see (r i) (word g b) := by
  obtain ⟨z,q,t,b,l,k0,k1,hc⟩ := complex_split
  choose d hd using hg
  let w : H → J → ℕ := fun i j => (see (r i) (g j)).valuation
  let u : H → J → Dˣ := fun i j => odd (see (r i) (g j))
  let cut : Fin 6 → J → ℝ := fun k j => Real.logb 2 ‖see (![z,q,t,b,l,k0] k) (g j)‖
  have cert (i : H) (j : J) : see (r i) (g j) = (u i j:D)*2^(w i j) := by
    apply odd_val
    have ne : (N (g j):D) ≠ 0 := by rw [hd];push_cast;exact pow_ne_zero _ irr2.ne_zero
    rw [pair_norm hr] at ne
    exact prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ne).2 i (mem_univ i)
  let tag : V → (H → Tag) × Tag × Tag := fun x =>
    (fun i => rz 96 (oddProd u x i:D), pair_tag (see (tip a₀ b₀) (word g x)))
  let count : Fin 13 → J → ℕ := Fin.cons d w
  obtain ⟨x,y,diff,e1,e2,e3⟩ := collision tag count cut
  have vals : valSum w x = valSum w y := by
    funext i
    exact e2 i.succ
  have poweq : (∑ j, x j * d j) = ∑ j, y j * d j := e2 0
  have eu := ev_word g r hr.roots w u cert x
  have ev := ev_word g r hr.roots w u cert y
  rw [← vals] at ev
  have dx := word_mass g d hd x
  have dy := word_mass g d hd y
  rw [←poweq] at dy
  have h : ⌊Real.logb 2 ‖see z (word g x)‖⌋ = ⌊Real.logb 2 ‖see z (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) ⟨_,hd j⟩ z q t b l k0 k1 hc).1
    rw [log_word g x z (root_at _ hc 0) ok,log_word g y z (root_at _ hc 0) ok]
    exact e3 0
  have h' : ⌊Real.logb 2 ‖see q (word g x)‖⌋ = ⌊Real.logb 2 ‖see q (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) ⟨_,hd j⟩ z q t b l k0 k1 hc).2.1
    rw [log_word g x q (root_at _ hc 2) ok,log_word g y q (root_at _ hc 2) ok]
    exact e3 1
  have h'' : ⌊Real.logb 2 ‖see t (word g x)‖⌋ = ⌊Real.logb 2 ‖see t (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) ⟨_,hd j⟩ z q t b l k0 k1 hc).2.2.1
    rw [log_word g x t (root_at _ hc 4) ok,log_word g y t (root_at _ hc 4) ok]
    exact e3 2
  have h3 : ⌊Real.logb 2 ‖see b (word g x)‖⌋ = ⌊Real.logb 2 ‖see b (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) ⟨_,hd j⟩ z q t b l k0 k1 hc).2.2.2.1
    rw [log_word g x b (root_at _ hc 6) ok,log_word g y b (root_at _ hc 6) ok]
    exact e3 3
  have h4 : ⌊Real.logb 2 ‖see l (word g x)‖⌋ = ⌊Real.logb 2 ‖see l (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) ⟨_,hd j⟩ z q t b l k0 k1 hc).2.2.2.2.1
    rw [log_word g x l (root_at _ hc 8) ok,log_word g y l (root_at _ hc 8) ok]
    exact e3 4
  have h5 : ⌊Real.logb 2 ‖see k0 (word g x)‖⌋ = ⌊Real.logb 2 ‖see k0 (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) ⟨_,hd j⟩ z q t b l k0 k1 hc).2.2.2.2.2.1
    rw [log_word g x k0 (root_at _ hc 10) ok, log_word g y k0 (root_at _ hc 10) ok]
    exact e3 5
  have same := force_norm hr z q t b l k0 k1 hc _ _ _ _ _ eu ev
    (congrFun (congrArg Prod.fst e1)) (congrArg Prod.snd e1) _ dx dy h h' h'' h3 h4 h5
  exact ⟨x,y,diff,fun i => by rw [eu,ev,same]⟩

#print axioms dependent
end Fourteen
