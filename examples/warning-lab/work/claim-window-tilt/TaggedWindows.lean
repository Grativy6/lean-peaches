import BinaryLength
namespace Window.Turn
open Window.K Window.Warning Finset

def InRange (u w n : ℕ) := 2^u≤n ∧ n<2^(u+w)
def Later (n : ℕ) := Extra n 16 ∧ n≠33

def space (p s u : ℕ) := (p*(u-s)-1)/16

theorem room_iff {p s u w : ℕ} (hp : 0<p) (hs : s<u) :
    w≤space p s u ↔ 16*w < p*(u-s) := by
  have := Nat.mul_pos hp (show 0<u-s by omega)
  rw [space,Nat.le_div_iff_mul_le (by decide : 0<16)]
  omega

theorem equal_tag {p s u w n m : ℕ} (rule : Limit p s) (paid : 16*w<p*(u-s))
    (a : Later n) (b : Later m) (left : InRange u w n) (right : InRange u w m)
    (same : exponent 16 n%p=exponent 16 m%p) : n=m := by
  have clash {x y : ℕ} (low : InRange u w x) (high : InRange u w y)
      (l : Later x) (r : Later y) (agree : exponent 16 x%p=exponent 16 y%p) (lt : x<y) : False := by
    have bottom := (Nat.le_log2 (show x≠0 from fun e =>
      (Nat.two_pow_pos u).not_ge (e ▸ low.1))).mpr low.1
    have far := rule x y lt l.1 l.2 r.1 agree
    have top := length_gap l.1 r.1 l.2 r.2 low.1 high.2
    have bill := Nat.mul_le_mul_left p (Nat.sub_le_sub_right bottom s)
    omega
  exact le_antisymm (le_of_not_gt (clash right left b a same.symm))
    (le_of_not_gt (clash left right a b same))

theorem window_bound {p s u w : ℕ} (hp : 0<p) (rule : Limit p s) (paid : 16*w<p*(u-s))
    (hits : Finset ℕ) (ok : ∀ n∈hits, Later n ∧ InRange u w n) : hits.card≤p := by
  rw [←card_range p]
  apply card_le_card_of_injOn (fun n => exponent 16 n%p)
  · exact fun n _ => mem_range.mpr (Nat.mod_lt _ hp)
  · intro n hn m hm eq
    exact equal_tag rule paid (ok _ hn).1 (ok _ hm).1 (ok _ hn).2 (ok _ hm).2 eq

-- Even if the input list originally needed more labels, the low
-- exponent digits distinguish possible hits in this window.
theorem parity_window {u w : ℕ} (lo : 8192≤u) (wide : w≤space 2 22 u)
    (hits : Finset ℕ) (ok : ∀ n∈hits, Extra n 16 ∧ InRange u w n) :
    hits.card≤2 := by
  apply window_bound (by decide : 0<2) all_four.1
    ((room_iff (by decide : 0<2) (show 22<u by omega)).mp wide)
  intro n h
  have d := ok _ h
  have le := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤u)).trans d.2.1
  exact ⟨⟨d.1,by omega⟩,d.2⟩

theorem lengths :
    space 2 22 8192=1021 ∧ space 4 15 8192=2044 ∧
    space 8 8 8192=4091 ∧ space 16 3 8192=8188 ∧
    space 2 22 1048576=131069 := by decide +kernel

theorem large_windows {n m u : ℕ} (lo : 8192≤u) (a : Later n) (b : Later m)
    (l : InRange u (space 2 22 u) n) (r : InRange u (space 2 22 u) m) :
    (exponent 16 n%2=exponent 16 m%2) ↔ n=m := by
  have h := (room_iff (by decide : 0<2) (show 22<u by omega)).mp
    (le_refl (space 2 22 u))
  exact ⟨equal_tag all_four.1 h a b l r,by rintro rfl;rfl⟩

set_option exponentiation.threshold 10000 in
theorem close_8192 (s : Finset ℕ)
    (hits : ∀ n∈s, Extra n 16 ∧ 2^8192≤n ∧ n<2^9213) : s.card≤2 :=
  parity_window (u:=8192) (w:=1021) le_rfl (by decide) s hits

end Window.Turn
