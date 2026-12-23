import Force12

noncomputable section
open Polynomial Finset
open scoped Classical
namespace Twelve

def odd (x : D) : Dˣ :=
  if h : x ≠ 0 then PadicInt.unitCoeff h else 1

theorem odd_val (x : D) (hx : x ≠ 0) :
    x = (odd x:D) * 2^x.valuation := by
  simpa [odd,hx] using PadicInt.unitCoeff_spec hx

set_option maxHeartbeats 8500000 in
theorem dependent (g : J → Poly) (hg : ∀ j, Pure (g j)) (r : I → D) (hr : Split r) :
    ∃ a b : V, a ≠ b ∧ ∀ i, see (r i) (word g a) = see (r i) (word g b) := by
  obtain ⟨z,q,t,b,l,k0,hc⟩ := complex_split
  let w : I → J → ℕ := fun i j => (see (r i) (g j)).valuation
  let u : I → J → Dˣ := fun i j => odd (see (r i) (g j))
  let cut : Fin 5 → J → ℝ := fun k j => Real.logb 2 ‖see (![z,q,t,b,l] k) (g j)‖
  have cert (i : I) (j : J) : see (r i) (g j) = (u i j:D)*2^(w i j) := by
    apply odd_val
    obtain ⟨d,e⟩ := hg j
    have a := prod_at _ hr (g j)
    rw [e] at a
    exact prod_ne_zero_iff.mp (a ▸ (show ((2^d:ℤ):D) ≠ 0 by push_cast; exact pow_ne_zero _ irr2.ne_zero)) i (mem_univ i)
  let tag : V → I → Tag := fun x i => rz 68 (oddProd u x i:D)
  obtain ⟨x,y,diff,e1,e2,e3⟩ := collision tag w cut
  have eq : valSum w x = valSum w y := funext e2
  have eu := ev_word g r hr w u cert x
  have ev := ev_word g r hr w u cert y
  rw [← eq] at ev
  have h : ⌊Real.logb 2 ‖see z (word g x)‖⌋ = ⌊Real.logb 2 ‖see z (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) (hg j) z q t b l k0 hc).1
    rw [log_word g x z (root_at _ hc 0) ok,log_word g y z (root_at _ hc 0) ok]
    exact e3 0
  have h' : ⌊Real.logb 2 ‖see q (word g x)‖⌋ = ⌊Real.logb 2 ‖see q (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) (hg j) z q t b l k0 hc).2.1
    rw [log_word g x q (root_at _ hc 2) ok,log_word g y q (root_at _ hc 2) ok]
    exact e3 1
  have h'' : ⌊Real.logb 2 ‖see t (word g x)‖⌋ = ⌊Real.logb 2 ‖see t (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) (hg j) z q t b l k0 hc).2.2.1
    rw [log_word g x t (root_at _ hc 4) ok,log_word g y t (root_at _ hc 4) ok]
    exact e3 2
  have h3 : ⌊Real.logb 2 ‖see b (word g x)‖⌋ = ⌊Real.logb 2 ‖see b (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) (hg j) z q t b l k0 hc).2.2.2.1
    rw [log_word g x b (root_at _ hc 6) ok,log_word g y b (root_at _ hc 6) ok]
    exact e3 3
  have h4 : ⌊Real.logb 2 ‖see l (word g x)‖⌋ = ⌊Real.logb 2 ‖see l (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) (hg j) z q t b l k0 hc).2.2.2.2.1
    rw [log_word g x l (root_at _ hc 8) ok,log_word g y l (root_at _ hc 8) ok]
    exact e3 4
  have same := force_norm r hr z q t b l k0 hc _ _ _ _ _ eu ev (congrFun e1) (pure_word g hg x)
    (pure_word g hg y) h h' h'' h3 h4
  exact ⟨x,y,diff,fun i => by rw [eu,ev,same]⟩

end Twelve
