import ShortRate

noncomputable section
namespace ShortRate
open Polynomial Window.K Window.Warning Window.Roots Window.Settling
open Window.Witness Window.FiniteHits Window.Slots

variable {x y u v j d m L H t lo hi : ℕ}

def fixed (m d H : ℕ) :=
  (H-1+13*(d+1)+2)*16*m < 2*((H-1)*(d+1)) ∧ d<15*m ∧
  wrBits d H+2 ≤ base ∧ 0<H

def method (m d H r : ℕ) :=
  (r=1 ∧ fixed m d H) ∨
  ∃ t ≥ 6, m=64*t ∧ d=513*t ∧ H=3428893*t ∧ r=2*t+17

def quote (u v a b : ℕ) :=
  ∃ m d H r, method m d H r ∧
    Bill u v d H ≤ b ∧ Bill u v d H ≤ a*(m-r)

theorem bid (ok : Band lo hi m d L) (large : base≤u)
    (lower : lo*u ≤ 10*v) (upper : 10*v < hi*u) :
    quote u v (need u) (need v) := by
  have first := price ok large lower upper (le_refl 1)
  obtain ⟨a,b,c,_⟩ := ok
  exact ⟨m,d,L+1,1,Or.inl ⟨rfl,by simpa [fixed] using And.intro a (And.intro b c)⟩,first⟩

theorem range_quote (large : base ≤ u) (lo : 99*u ≤ 10*v) (hi : v < 354*u) :
    quote u v (need u) (need v) := by
  by_cases edge109 : 10*v < 109*u
  · exact bid (by decide +kernel : Band 99 109 11 88 101993) large (by omega) edge109
  by_cases edge127 : 10*v < 127*u
  · exact bid (by decide +kernel : Band 109 127 12 96 121249) large (by omega) edge127
  by_cases edge165 : 10*v < 165*u
  · exact bid (by decide +kernel : Band 127 165 14 112 164753) large (by omega) edge165
  by_cases edge240 : 10*v < 240*u
  · exact bid (by decide +kernel : Band 165 240 18 144 271729) large (by omega) edge240
  by_cases edge382 : 10*v < 382*u
  · exact bid (by decide +kernel : Band 240 382 26 209 284129) large (by omega) edge382
  by_cases edge674 : 10*v < 674*u
  · exact bid (by decide +kernel : Band 382 674 42 338 493809) large (by omega) edge674
  by_cases edge1203 : 10*v < 1203*u
  · exact bid (by decide +kernel : Band 674 1203 73 592 500359) large (by omega) edge1203
  by_cases edge2086 : 10*v < 2086*u
  · exact bid (by decide +kernel : Band 1203 2086 130 1068 498447) large (by omega) edge2086
  by_cases edge3245 : 10*v < 3245*u
  · exact bid (by decide +kernel : Band 2086 3245 221 1853 495534) large (by omega) edge3245
  by_cases edge4173 : 10*v < 4173*u
  · exact bid (by decide +kernel : Band 3245 4173 333 2869 482521) large (by omega) edge4173
  omega

theorem wide (large : base ≤ u) (six : 6 ≤ t) (lower : 59*t*u ≤ v)
    (upper : v < (t+1)*(59*u)) :
    Bill u v (513*t) (3428893*t) ≤ need v ∧
    Bill u v (513*t) (3428893*t) ≤ need u * (64*t-(2*t+17)) := by
  unfold base at large
  have h := Nat.mul_le_mul_right t large
  have c := Nat.mul_le_mul_right u six
  have deb : 99*u ≤ 10*need u := by unfold need;omega
  have later : 99*v ≤ 10*need v := by unfold need;omega
  have top := Nat.mul_le_mul_right (64*t-(2*t+17)) deb
  have clean : 64*t-(2*t+17)+(2*t+17) = 64*t := by omega
  have eq := congrArg (fun a => a*u) clean
  unfold Bill
  constructor
  · nlinarith only [lower,h,six,later,large]
  · nlinarith only [upper,h,c,six,eq,top,large]

theorem full_quote (large : base ≤ u) (lo : 99*u ≤ 10*v) :
    quote u v (need u) (need v) := by
  rcases lt_or_ge v (354*u) with small|big
  · exact range_quote large lo small
  let t := v/(59*u)
  have pos : 0<59*u := by unfold base at large;omega
  have six : 6≤t := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have first : 59*t*u ≤ v := by
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have last : v<(t+1)*(59*u) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self t)
  exact ⟨_,_,_,_,Or.inr ⟨t,six,rfl,rfl,rfl,rfl⟩,wide large six first last⟩

theorem unique (hx : qualifies x) (hy : qualifies y) (same : x%16=y%16) : x=y := by
  have reject {x y : ℕ} (hx : qualifies x) (hy : qualifies y)
      (same : x%16=y%16) (lt : x<y) : False := by
    obtain ⟨near,lo⟩ := common hx hy lt same
    have hx0 := beyond hx
    obtain ⟨m,d,H,r,choice,first,last⟩ :=
      full_quote (v:=y.log2) hx0 (by unfold need at lo;omega)
    rcases choice with ⟨rfl,room,sm,bound,positive⟩ | ⟨t,six,rfl,rfl,rfl,rfl⟩
    · have fit : (d+1+(H-1)+(perStep 16+1)*(d+1)+2)*16*m < 2*((H-1)*(d+1)) := by
        rw [show perStep 16=11 by decide,
            show d+1+(H-1)+(11+1)*(d+1)+2=H-1+13*(d+1)+2 by ring]
        exact room
      obtain ⟨A,B,p,q,ne,diag⟩ := tight_pair (by decide) rfl fit
      rw [Nat.sub_add_cancel positive] at p q
      obtain ⟨j,le,win⟩ := first_order (y:=y) (bound.trans hx0) p q diag ne sm
      exact contradiction_of_bill hx hy near p q diag win first
        (last.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left le _)))
    · obtain ⟨A,B,p,q,ne,diag⟩ := stretched (by omega : 0<t)
      obtain ⟨R,sz,zeros⟩ := binary_roots 4
      have sm : 513*t<(R.card-1)*(64*t) := by rw [sz];omega
      have room : 2*(513*t)<R.card*(64*t-1)+(2*t+17) := by rw [sz];omega
      obtain ⟨j,le,win⟩ := witness zeros (by omega) diag ne p.deg q.deg sm room
        x y (nonzero_row _ _)
      exact contradiction_of_bill hx hy near p q diag win first
        (last.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left le _)))
  exact le_antisymm (le_of_not_gt (reject hy hx same.symm)) (le_of_not_gt (reject hx hy same))

end ShortRate
