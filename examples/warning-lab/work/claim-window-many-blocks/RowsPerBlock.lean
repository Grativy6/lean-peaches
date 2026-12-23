import SafeRange
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t r d g x y : ℕ}

def groups (d : ℕ) := (d+1)/2
def index (g x : ℕ) := tag g x / 2

theorem possible_count (h : Regular u t r) (b : Band u t d g)
    (s : Finset ℕ) (ok : ∀ x ∈ s, Possible u d r x) : s.card≤groups d := by
  rw [←Finset.card_range (groups d)]
  apply Finset.card_le_card_of_injOn (index g)
  · intro x hx
    have a := ok x hx
    have := a.inside h b
    have := Nat.odd_iff.mp (tag_odd g a.1)
    rw [Finset.mem_coe,mem_range,index,groups]
    omega
  · intro x hx y hy eq
    have a := ok x hx
    have c := ok y hy
    apply same_tag h b a c
    have := Nat.odd_iff.mp (tag_odd g a.1)
    have := Nat.odd_iff.mp (tag_odd g c.1)
    unfold index at eq
    omega

def span (u t : ℕ) := 2^(2*u-2-2*t)
def budget (u t : ℕ) := 2*u-3-2*t

theorem span_eq (hi : t+3≤u) : span u t=window (budget u t) := by
  rw [span,window,budget,show 2*u-2-2*t=2*u-3-2*t+1 by omega]

theorem safe_band (h : Regular u t r) (pd : 0 < d) (lim : d≤span u t) :
    Band u t d (budget u t) := by
  rw [span_eq h.high] at lim
  exact ⟨pd,lim,by have := h.high;unfold budget;omega⟩

theorem hit_count (h : Regular u t r) (pd : 0 < d) (lim : d≤span u t)
    (s : Finset ℕ) (ok : ∀ x ∈ s, Odd x ∧ Extra (High.row u x) (size u d r)) :
    s.card≤(d+1)/2 :=
  possible_count h (safe_band h pd lim) s
    (fun x a => possible_of_hit h pd (ok x a).1 (ok x a).2)

theorem rows_count (h : Regular u t r) (pd : 0 < d) (lim : d≤span u t)
    (s : Finset ℕ) (ok : ∀ n ∈ s, HasDepth (n+1) u ∧ Extra n (size u d r)) :
    s.card≤(d+1)/2 := by
  let mult := fun n : ℕ => (n+1)/2^u
  have lift (n) (a : n ∈ s) : Odd (mult n) ∧ High.row u (mult n)=n := by
    obtain ⟨x,ox,eq⟩ := depth_form (ok n a).1
    rw [show mult n=x by unfold mult;rw [eq,Nat.mul_div_cancel_left x (Nat.two_pow_pos _)]]
    exact ⟨ox,by rw [High.row,←eq,Nat.add_sub_cancel]⟩
  have inj : Set.InjOn mult s := by
    intro n hn m hm e
    exact (lift n hn).2.symm.trans ((congrArg (High.row u) e).trans (lift m hm).2)
  rw [←Finset.card_image_of_injOn inj]
  apply hit_count h pd lim
  intro x hx
  obtain ⟨n,a,rfl⟩ := mem_image.mp hx
  exact ⟨(lift n a).1,by rw [(lift n a).2];exact (ok n a).2⟩

end Window.Many
