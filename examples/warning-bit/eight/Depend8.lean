import Force8

noncomputable section
open Polynomial Finset
open scoped Classical
namespace Eight

def odd (x : D) : Dˣ :=
  if h : x ≠ 0 then PadicInt.unitCoeff h else 1

theorem odd_val (x : D) (hx : x ≠ 0) :
    x = (odd x:D) * 2^x.valuation := by
  simpa [odd,hx] using PadicInt.unitCoeff_spec hx

theorem dependent (g : J → Poly) (hg : ∀ j, Pure (g j)) (r : I → D) (hr : Split r) :
    ∃ a b : V, a ≠ b ∧ ∀ i, aeval (r i) (word g a) = aeval (r i) (word g b) := by
  obtain ⟨z,q,t,b,hc⟩ := complex_split
  let w : I → J → ℕ := fun i j => (aeval (r i) (g j)).valuation
  let u : I → J → Dˣ := fun i j => odd (aeval (r i) (g j))
  let cut : Fin 3 → J → ℝ := fun k j => Real.logb 2 ‖aeval (![z,q,t] k) (g j)‖
  have cert (i : I) (j : J) : aeval (r i) (g j) = (u i j:D)*2^(w i j) := by
    apply odd_val
    obtain ⟨d,e⟩ := hg j
    have a := prod_at _ hr (g j)
    rw [e] at a
    exact prod_ne_zero_iff.mp (a ▸ (show ((2^d:ℤ):D) ≠ 0 by push_cast; exact pow_ne_zero _ irr2.ne_zero)) i (mem_univ i)
  let tag : V → I → Tag := fun x i => rz 33 (oddProd u x i:D)
  obtain ⟨x,y,diff,e1,e2,e3⟩ := collision tag w cut
  have eq : valSum w x = valSum w y := funext e2
  have eu := ev_word g r w u cert x
  have ev := ev_word g r w u cert y
  rw [← eq] at ev
  have h : ⌊Real.logb 2 ‖aeval z (word g x)‖⌋ = ⌊Real.logb 2 ‖aeval z (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) (hg j) z q t b hc).1
    rw [log_word g x z ok,log_word g y z ok]
    exact e3 0
  have h' : ⌊Real.logb 2 ‖aeval q (word g x)‖⌋ = ⌊Real.logb 2 ‖aeval q (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) (hg j) z q t b hc).2.1
    rw [log_word g x q ok,log_word g y q ok]
    exact e3 1
  have h'' : ⌊Real.logb 2 ‖aeval t (word g x)‖⌋ = ⌊Real.logb 2 ‖aeval t (word g y)‖⌋ := by
    have ok (j : J) := (pos_norm (g j) (hg j) z q t b hc).2.2.1
    rw [log_word g x t ok,log_word g y t ok]
    exact e3 2
  have same := force_norm r hr z q t b hc _ _ _ _ _ eu ev (congrFun e1) (pure_word g hg x)
    (pure_word g hg y) h h' h''
  exact ⟨x,y,diff,fun i => by rw [eu,ev,same]⟩

end Eight
