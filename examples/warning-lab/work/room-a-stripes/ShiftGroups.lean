import ShiftLaw

noncomputable section
namespace Stripes.Slide
open Center Moments Finset Polynomial Phase Window.Settling

variable {b m l R J H e z n i u h d p v : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}

theorem rational_line {A : ℤ} {B D : ℚ}
    (ord : OrderTwo v A)
    (law : ∀ x ∈ s, High (D+(A:ℚ)*(f x:ℚ)+(x:ℚ)*B) u) :
    ∃ X Y : ℤ, ∃ j : ℕ, OrderTwo (v+j) X ∧ Pencil s f X Y (u+j) := by
  obtain ⟨j,price⟩ := OrderTwo.exists_of_ne (show (B.den:ℤ) ≠ 0 by exact_mod_cast B.den_nz)
  refine ⟨_, -B.num,j,ord.mul price,?_⟩
  intro x hx y hy
  have eq := (div_eq_iff (by exact_mod_cast B.den_nz : (B.den:ℚ)≠0)).mp B.num_div_den
  rw [← high_int,Nat.cast_add]
  convert ((law x hx).sub (law y hy)).mul (Run.of_order price).high using 1
  push_cast
  rw [eq]
  ring

/-- Precision budget for all the well-separated addresses.
    p bounds the order at the original allowance. d measures the
    agreement of addresses with the same horizon bits. -/
structure Depth (b m l R H e z p d u : ℕ) : Prop where
  takes : p ≤ H
  costs : p+e ≤ m
  classes : 1+(b+1)*horizon b ≤ p
  brings : d+horizon b ≤ p
  near : e+z+l ≤ d
  first : u ≤ H
  second : u+2*e ≤ 2*d
  width : horizon b+(R+l+2) ≤ u

theorem one_group (pos : 0 < b) (budget : Budget b m l R J H e z n)
    (cut : Depth b m l R H e z p d u) (small : ∀ t ∈ s, t ≤ 2^l)
    (data : ∀ t ∈ s, Reading b m R J H (f t) t)
    (safe : ∀ t ∈ s, Clear (f t) J e)
    (group : ∀ t ∈ s, ∀ w ∈ s, f t%2^horizon b=f w%2^horizon b) : s.card < n := by
  by_cases many : 1 < s.card
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<s.card by omega)
    have oldHit (x : ℕ) (hx : x ∈ s) :=
      old_root budget.start (data _ hx) (safe _ hx) cut.takes cut.costs
    have close (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) :=
      approach pos (oldHit x hx) (oldHit y hy) (group x hx y hy) cut.brings
    have large : d ≤ m := by have := cut.brings;have := cut.costs;omega
    have one (t : ℕ) (ht : t ∈ s) := tangent budget.start (data _ ht) (safe _ ht)
      (safe i hi) (close t ht i hi) large cut.first cut.second
    obtain ⟨v,vt,ord⟩ := derivative_cap pos
      (old_of_le (oldHit i hi) (by have := cut.brings;omega))
    let D : ℚ := ((cleared b).eval (f i:ℤ):ℤ) -
      (((cleared b).derivative.eval (f i:ℤ):ℤ):ℚ)*(f i:ℚ)
    obtain ⟨A,B,j,price,law⟩ :=
      rational_line (s:=s) (f:=f) (B:=velocity b m (f i) J) (D:=D) (u:=u) ord
        (fun t ht => by convert one t ht using 1;unfold D;ring)
    exact limit budget small data safe
      (fun x hx y hy => dvd_trans (pow_dvd_pow _ cut.near) (close x hx y hy))
      law price (by have := cut.width;omega)
  have := budget.tests
  omega

/-- All multipliers with a high reading away from every small
    sample. No affine or collinearity hypothesis remains. -/
theorem clear_count (pos : 0 < b) (budget : Budget b m l R J H e z n)
    (cut : Depth b m l R H e z p d u) (small : ∀ t ∈ s, t ≤ 2^l)
    (data : ∀ t ∈ s, Reading b m R J H (f t) t)
    (safe : ∀ t ∈ s, Clear (f t) J e) : s.card ≤ (n-1)*b := by
  let key (x : ℕ) := x%2^horizon b
  have few : ((s.image f).image key).card ≤ b := by
    apply count_classes _ cut.classes
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact old_root budget.start (data _ hx) (safe _ hx) cut.takes cut.costs
  rw [image_image] at few
  refine le_trans (card_le_mul_card_image s (n-1) ?_) (Nat.mul_le_mul_left _ few)
  intro a _
  let T := s.filter fun x => (key ∘ f) x=a
  have sub : T ⊆ s := filter_subset _ _
  have fewer := one_group pos budget cut (s:=T) (fun x hx => small x (sub hx))
    (fun x hx => data x (sub hx)) (fun x hx => safe x (sub hx))
    (fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  change T.card ≤ n-1
  omega

end Stripes.Slide
