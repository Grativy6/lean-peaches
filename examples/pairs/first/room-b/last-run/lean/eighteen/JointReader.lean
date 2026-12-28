import Copies
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- Complete access to both remainders. The input already passed the prime readings. -/
def Enough (m d L : ℕ) := ∀ x y b c : ℕ, L<x → L<y → L<b → L<c →
    Matches m x b → Matches m y c →
    x ≡ y [MOD d] → ways x 16 ≡ ways y 16 [MOD d] → b%m=c%m

def CountOnly (m d : ℕ) := ∀ x y b c : ℕ, Matches m x b → Matches m y c →
    ways x 16 ≡ ways y 16 [MOD d] → b%m=c%m

def RowOnly (m d : ℕ) := ∀ x y b c : ℕ, Matches m x b → Matches m y c →
    x ≡ y [MOD d] → b%m=c%m

theorem round_trip (pass : Matches m n r) (e : b%m=r) : Matches m n b := by
  intro q hp high loop
  exact (pass q hp high loop).trans (by rw [←e];exact (shift loop b).symm)

theorem lifted (big : 32<m) (pos : 0<d) (L : ℕ) (u : original r) (v : original t)
    (seedX : ways x 16=2^r) (same : Related m d (2^r) (2^t)) :
    ∃ n b, L<n ∧ L<b ∧ b%m=t ∧ ¬Extra n 16 ∧ Matches m n b ∧
      n ≡ x [MOD d] ∧ ways n 16 ≡ 2^r [MOD d] := by
  let b := t+m*(L+1)
  have paid : L+1≤m*(L+1) := Nat.le_mul_of_pos_left _ (by omega)
  have low : t<m := by unfold original at v;omega
  have eb : b%m=t := by unfold b; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]
  obtain ⟨y,py⟩ := original_power v
  obtain ⟨n,nx,large,g,z⟩ := join_late pos m x y (L+33)
  obtain ⟨a,p,w⟩ := restore nx g
  rw [seedX] at w p
  have first : Related m d (ways x 16) (2^t) := by rw [seedX];exact same
  exact ⟨n,b,by omega,by unfold b;omega,eb,fake (by omega) u w,
    round_trip (masked (by omega : 0<m) first py a z) eb,a,p⟩

theorem collide (big : 32<m) (pos : 0<d) (L : ℕ)
    (u : original r) (v : original t) (same : Related m d (2^r) (2^t)) :
    ∃ x y b c, L<x ∧ L<y ∧ L<b ∧ L<c ∧ b%m=r ∧ c%m=t ∧
       ¬Extra x 16 ∧ ¬Extra y 16 ∧ Matches m x b ∧ Matches m y c ∧
       x ≡ y [MOD d] ∧ ways x 16 ≡ ways y 16 [MOD d] := by
  obtain ⟨j,h⟩ := original_power u
  obtain ⟨x,b,lx,lb,eb,nx,sx,rx,vx⟩ := lifted big pos L u u h (fun _ _ _ _ _ => Nat.ModEq.refl _)
  obtain ⟨y,c,ly,lc,ec,ny,sy,ry,vy⟩ := lifted big pos L u v h same
  exact ⟨x,y,b,c,lx,ly,lb,lc,eb,ec,nx,ny,sx,sy,rx.trans ry.symm,vx.trans vy.symm⟩

def tags : List ℕ := List.range 17 ++ [32]

theorem in_tags : i∈tags ↔ original i := by
  simp only [tags,List.mem_append,List.mem_range,List.mem_singleton,original]
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem short_pair : ∀ u : Fin 37, 0<u.val → ∃ i∈tags, ∃ j∈tags,
    i≠j ∧ 2^i%u.val = 2^j%u.val := by decide +kernel

theorem short_exponent : ∀ u : Fin 33, 0<u.val → ∃ i∈tags, ∃ j∈tags,
    i≠j ∧ i%u.val=j%u.val := by decide +kernel

theorem distinction : ∀ i∈tags, ∀ j∈tags, 2^i%37 = 2^j%37 → i=j := by decide +kernel

theorem too_short (big : 32<m) (pos : 0<d) (small : d<37) (L : ℕ) :
    ¬Enough m d L := by
  obtain ⟨r,ur,t,ut,ne,h⟩ := short_pair ⟨d,small⟩ pos
  obtain ⟨x,y,b,c,lx,ly,lb,lc,eb,ec,_,_,px,py,a,e⟩ :=
    collide big pos L (in_tags.mp ur) (in_tags.mp ut) (fun _ _ _ _ dv =>
      (show 2^r ≡ 2^t [MOD d] from h).of_dvd dv)
  intro ok
  exact ne (eb.symm.trans ((ok x y b c lx ly lb lc px py a e).trans ec))

theorem read37 (good : Tight m) (period : 36∣m) : CountOnly m 37 := by
  intro x y b c px py agree
  have cycle : 2^m ≡ 1 [MOD 37] := enlarge period (by decide)
  have left := (px _ (by decide) (by decide) cycle).trans (shift cycle b)
  have right := (py _ (by decide) (by decide) cycle).trans (shift cycle c)
  exact distinction _ (in_tags.mpr (good b ⟨x,px⟩)) _ (in_tags.mpr (good c ⟨y,py⟩))
    (left.symm.trans (agree.trans right))

theorem position37 (good : Tight m) (period : 36∣m) : RowOnly m 37 :=
  fun _ _ _ _ x y e => read37 good period _ _ _ _ x y (row_digit (by decide) e (by decide))

theorem pair37 (good : Tight m) (period : 36∣m) (L : ℕ) : Enough m 37 L :=
  fun _ _ _ _ _ _ _ _ x y _ => read37 good period _ _ _ _ x y

theorem read33 (period : 33∣m) (u : original (b%m)) : b%33=b%m := by
  rw [←Nat.mod_mod_of_dvd b period,Nat.mod_eq_of_lt (by unfold original at u;omega : b%m<33)]

end Window.Exponents
