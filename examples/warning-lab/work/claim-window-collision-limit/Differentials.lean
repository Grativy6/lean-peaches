import ReadingLimit
namespace Window.FixedPair

-- Linear variation modulo q*p, for two readings in a common class mod q.
structure Apart (p q u v a a' c r s : ℤ) : Prop where
  first : a ≡ c [ZMOD p]
  second : a' ≡ c [ZMOD p]
  change : a'-a ≡ u*r+v*s [ZMOD q*p]

variable {p q u v a b c r s a' b' e i j : ℤ}

theorem unchanged {w : ℤ} (d : q ∣ u) (h : a ≡ b [ZMOD p]) :
    u*a*w ≡ u*b*w [ZMOD q*p] := by
  apply Int.ModEq.mul_right
  rw [Int.modEq_iff_dvd,←mul_sub]
  exact mul_dvd_mul d (Int.modEq_iff_dvd.mp h)

theorem const (p q u v c : ℤ) : Apart p q u v c c c 0 0 := by
  exact ⟨Int.ModEq.refl _,Int.ModEq.refl _,by simp [Int.ModEq]⟩

theorem Apart.plus (h : Apart p q u v a a' c r s) (g : Apart p q u v b b' e i j) :
    Apart p q u v (a+b) (a'+b') (c+e) (r+i) (s+j) := by
  refine ⟨h.first.add g.first,h.second.add g.second,?_⟩
  convert h.change.add g.change using 1 <;> ring

theorem Apart.times (h : Apart p q u v a a' c r s) (g : Apart p q u v b b' e i j)
    (du : q∣u) (dv : q∣v) :
    Apart p q u v (a*b) (a'*b') (c*e) (r*e+c*i) (s*e+c*j) := by
  refine ⟨h.first.mul g.first,h.second.mul g.second,?_⟩
  have step {f f' g' x y : ℤ} (cost : f ≡ u*x+v*y [ZMOD q*p]) (near : g' ≡ f' [ZMOD p]) :
      f*g' ≡ u*f'*x+v*f'*y [ZMOD q*p] := by
    apply (cost.mul_right g').trans
    rw [show (u*x+v*y)*g'=u*g'*x+v*g'*y by ring]
    exact (unchanged du near).add (unchanged dv near)
  convert (step h.change g.second).add (step g.change h.first) using 1 <;> ring

theorem Apart.power (h : Apart p q u v a a' c r s) (du : q∣u) (dv : q∣v) (n : ℕ) :
    Apart p q u v (a^n) (a'^n) (c^n) (n*c^(n-1)*r) (n*c^(n-1)*s) := by
  induction n with
  | zero => simpa using const p q u v 1
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,Nat.add_sub_cancel]
    convert ih.times h du dv using 1
    · cases n with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one,pow_succ];push_cast;ring
    · cases n with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one,pow_succ];push_cast;ring

def firstD (x y : ℤ) : Terms → ℤ
  | [] => 0
  | (m,n,z)::ts => z*m*x^(m-1)*y^n+firstD x y ts

def secondD (x y : ℤ) : Terms → ℤ
  | [] => 0
  | (m,n,z)::ts => z*x^m*n*y^(n-1)+secondD x y ts

theorem increment (h : Apart p q u v a a' c 1 0)
    (g : Apart p q u v b b' e 0 1)
    (du : q∣u) (dv : q∣v) (t : Terms) :
    Apart p q u v (atPair a b t) (atPair a' b' t) (atPair c e t)
      (firstD c e t) (secondD c e t) := by
  induction t with
  | nil => exact const p q u v 0
  | cons el t ih =>
    obtain ⟨m,n,z⟩ := el
    rw [atPair,atPair,atPair,firstD,secondD]
    have lm := (const _ _ _ _ z).times (h.power du dv m) du dv
    have term := lm.times (g.power du dv n) du dv
    convert term.plus ih using 1 <;> ring

end Window.FixedPair
