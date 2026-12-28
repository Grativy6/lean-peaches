import AnyJump

/- A binary lamp can retain the whole period. Every pair separated
   only by the top bit is visible somewhere on the zero column. -/
namespace OneLamp
open Window.K Window.Warning Window.Binary

abbrev Lamp := Nat → Bool
def sensitive (f : Lamp) (b : Nat) := ∃ x, x<2^b ∧ f x ≠ f (x+2^b)
def signal (f : Lamp) (k b n : Nat) := f (ways n k % 2^b)
def cycle (g : Lamp) (q : Nat) := ∀ n, g (n+q)=g n
def same (g : Lamp) (u v : Nat) := ∀ t, g (u+t)=g (v+t)
def window (g : Lamp) (t u v : Nat) := ∀ i, i<t → g (u+i)=g (v+i)
def faithful (g : Lamp) (q : Nat) := ∀ u v, same g u v ↔ u%q=v%q
def recovers (g : Lamp) (q t : Nat) := ∀ u v, window g t u v ↔ u%q=v%q
def zeroLamp : Lamp := fun y => y==0

theorem repeats (f : Lamp) (k b : Nat) (p : 0<k) : cycle (signal f k b) (span k b) :=
  fun n => congrArg f (Lift.period_upper k.log2 k b (top k p).2 n (Nat.zero_le _))

theorem detects (f : Lamp) (k b : Nat) (p : 0<k) (h : sensitive f b) :
    ∃ n, signal f k (b+1) n ≠ signal f k (b+1) (n+span k b) := by
  obtain ⟨x,lo,ne⟩ := h
  obtain ⟨a,c⟩ := top k p
  let m := k.log2
  have odd : Lift.response (2^m) 0 k % 2=1 := by
    unfold Lift.response
    rw [ite_eq_left a,ways]
  let t := Lift.inverse m k 0 x (b+1)
  have high : x+2^b < 2^(b+1) := by rw [Nat.pow_succ];omega
  have E : Lift.column m k 0 t % 2^(b+1) = x :=
    (Lift.reaches m k 0 (b+1) x c odd).trans (Nat.mod_eq_of_lt (by omega))
  have S := Lift.step m k 0 t b c
  rw [odd,Nat.mul_one,← Nat.mod_add_mod,E,Nat.mod_eq_of_lt high] at S
  refine ⟨0+2^m*t,?_⟩
  unfold signal
  change f (Lift.column m k 0 t % 2^(b+1)) ≠ _
  rw [E,show 0+2^m*t+span k b=0+2^m*(t+2^b) by
    unfold span m;rw [Nat.mul_add,Nat.pow_add,Nat.add_assoc]]
  change f x ≠ f (Lift.column m k 0 (t+2^b) % 2^(b+1))
  rwa [S]

theorem many {g : Lamp} {q : Nat} (h : cycle g q) (n r : Nat) : g (n+q*r)=g n := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc,h _,ih]

theorem normalize {g : Lamp} {q : Nat} (h : cycle g q) (n : Nat) : g (n%q)=g n := by
  have e := many h (n%q) (n/q)
  rw [Nat.mod_add_div] at e
  exact e.symm

theorem forward {g : Lamp} {q u v : Nat} (h : cycle g q) (e : u%q=v%q) : same g u v := by
  intro t
  rw [← normalize h (u+t),← normalize h (v+t),Nat.add_mod u,Nat.add_mod v,e]

-- Once two infinite streams agree, their shift preserves the whole
-- cycle, including positions before the starting point.
theorem shift {g : Lamp} {q u d : Nat} (h : cycle g q) (pos : 0<q)
    (s : same g u (u+d)) : cycle g d := by
  intro n
  have early := Nat.le_mul_of_pos_left u pos
  have a := s (n+q*u-u)
  rw [show u+(n+q*u-u)=n+q*u by omega,show u+d+(n+q*u-u)=n+d+q*u by omega,
    many h,many h] at a
  exact a.symm

theorem precise (g : Lamp) (j : Nat) (h : cycle g (2^(j+1)))
    (D : ∃ n, g n≠g (n+2^j)) : faithful g (2^(j+1)) := by
  -- If doubling a shift produces a multiple of the cycle, the shift
  -- itself is a multiple or it would identify the two opposite sites.
  have strip (i d : Nat) (s : cycle g d) (e : 2^(j+1) ∣ d*2^i) :
      2^(j+1) ∣ d := by
    induction i generalizing d with
    | zero => simpa using e
    | succ i ih =>
      have twice : cycle g (d*2) := fun n => many s n 2
      rw [Nat.pow_succ' (n:=i),← Nat.mul_assoc] at e
      obtain ⟨r,eq⟩ := ih _ twice e
      rw [Nat.pow_succ',Nat.mul_assoc] at eq
      have dr : d = 2^j*r := by omega
      rcases Nat.mod_two_eq_zero_or_one r with even|odd
      · refine ⟨r/2,?_⟩
        rw [dr,Nat.pow_succ,Nat.mul_assoc,show 2*(r/2)=r by omega]
      · obtain ⟨n,ne⟩ := D
        have t := s n
        have a : d=2^j+2^(j+1)*(r/2) := by
          rw [Nat.pow_succ,Nat.mul_assoc]
          have E := congrArg (fun z => 2^j*z) (show 1+2*(r/2)=r by omega)
          simp only [Nat.mul_add,Nat.mul_one] at E ⊢
          exact dr.trans E.symm
        rw [a,← Nat.add_assoc,many h] at t
        exact False.elim (ne t.symm)
  have right (x y : Nat) (le : x≤y) (s : same g x y) : x%2^(j+1)=y%2^(j+1) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have q := shift h (Nat.two_pow_pos _) s
    obtain ⟨v,rfl⟩ := strip (j+1) d q (Nat.dvd_mul_left _ _)
    rw [Nat.add_mul_mod_self_left]
  intro u v
  constructor
  · intro s
    rcases Nat.le_total u v with a|a
    · exact right _ _ a s
    · exact (right _ _ a (fun t => (s t).symm)).symm
  · exact forward h

theorem no_test {f : Lamp} {b : Nat} (h : ¬ sensitive f b) (n : Nat) :
    f (n%2^(b+1)) = f (n%2^b) := by
  have a := Nat.mod_lt n (Nat.two_pow_pos (b+1))
  have eq := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (by omega : b ≤ b+1))
  by_cases low : n%2^(b+1)<2^b
  · rw [Nat.mod_eq_of_lt low] at eq
    rw [eq]
  rw [Nat.pow_succ] at a eq ⊢
  let r := n%(2^b*2)
  have e : r-2^b<2^b := by unfold r;omega
  have lt : 2^b≤r := by unfold r;rw [Nat.pow_succ] at low;omega
  have x : r-2^b=n%2^b := by
    rw [Nat.mod_eq_sub_mod lt,Nat.mod_eq_of_lt e] at eq
    exact eq
  have divided : n%2^b<2^b := Nat.mod_lt _ (Nat.two_pow_pos _)
  have sameOut : f (n%2^b) = f (n%2^b+2^b) := by
    apply Decidable.byContradiction
    exact fun ne => h ⟨_,divided,ne⟩
  rw [show n%(2^b*2)=n%2^b+2^b by change r=_;omega]
  exact sameOut.symm

theorem test_iff (k b : Nat) (f : Lamp) (p : 0<k) :
    faithful (signal f k (b+1)) (span k (b+1)) ↔ sensitive f b := by
  constructor
  · intro H
    by_cases s : sensitive f b
    · exact s
    have eq : same (signal f k (b+1)) 0 (span k b) := by
      intro i
      rw [Nat.zero_add,Nat.add_comm (span k b) i]
      unfold signal
      rw [no_test s,no_test s]
      exact (repeats f k b p i).symm
    have bad := (H _ _).mp eq
    have a : span k b < span k (b+1) := by
      unfold span
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.zero_mod,Nat.mod_eq_of_lt a] at bad
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos _) bad.symm)
  · intro h
    exact precise _ (k.log2+b) (repeats _ _ _ p) (detects _ _ _ p h)

def lit (g : Lamp) (u : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => lit g u t + (if g (u+t) then 1 else 0)

theorem rotate (g : Lamp) (u t : Nat) :
    lit g (u+1) t+(if g u then 1 else 0) = lit g u t+(if g (u+t) then 1 else 0) := by
  induction t with
  | zero => simp [lit]
  | succ t ih =>
    rw [lit,lit,show u+1+t=u+(t+1) by omega]
    omega

theorem equal_lit (g : Lamp) (q : Nat) (h : cycle g q) (u : Nat) : lit g u q = lit g 0 q := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e := rotate g u q
    rw [h u] at e
    omega

theorem counted (g : Lamp) (t u v : Nat) (h : window g t u v) : lit g u t = lit g v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prior : window g t u v := fun i l => h i (by omega)
    rw [lit,lit,ih prior,h t (by omega)]

theorem missing_last (g : Lamp) (q u v : Nat) (h : cycle g (q+1))
    (e : window g q u v) : same g u v := by
  have r := (equal_lit _ _ h u).trans (equal_lit _ _ h v).symm
  rw [lit,lit,counted g q u v e] at r
  have last : g (u+q)=g (v+q) := by
    cases a : g (u+q) <;> cases b : g (v+q) <;> simp [a,b] at r ⊢
  have back (n t : Nat) : g (n+t) = g (n+t%(q+1)) := by
    rw [← normalize h (n+t),← normalize h (n+t%(q+1)),Nat.add_mod_mod]
  intro t
  rw [back u t,back v t]
  have l := Nat.mod_lt t (by omega : 0<q+1)
  by_cases atEnd : t%(q+1)=q
  · rwa [atEnd]
  · exact e _ (by omega)

theorem one_short (k b : Nat) (f : Lamp) (p : 0<k) :
    recovers (signal f k (b+1)) (span k (b+1)) (span k (b+1)-1) ↔ sensitive f b := by
  rw [← test_iff k b f p]
  have h := repeats f k (b+1) p
  constructor
  · intro r u v
    exact ⟨fun s => (r u v).mp (fun i _ => s i),forward h⟩
  · intro r u v
    rw [← r u v]
    have pos : 0 < span k (b+1) := Nat.two_pow_pos _
    have eq : span k (b+1)-1+1=span k (b+1) := by omega
    exact ⟨missing_last _ _ u v (by rw [eq];exact h),fun s i _ => s i⟩

theorem zero_on (b : Nat) : sensitive zeroLamp b := by
  refine ⟨0,Nat.two_pow_pos _,?_⟩
  simp [zeroLamp]

theorem sharp (b : Nat) :
    ¬ recovers (signal zeroLamp 1 (b+1)) (span 1 (b+1)) (span 1 (b+1)-2) := by
  let q := 2^(b+1)
  have q2 : 2 ≤ q := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1 ≤ b+1)
  have eq : span 1 (b+1)=q := by unfold q span;rw [show Nat.log2 1=0 by decide,Nat.zero_add]
  rw [eq]
  intro h
  have e : window (signal zeroLamp 1 (b+1)) (q-2) 0 1 := by
    intro i l
    unfold signal
    rw [one_count,one_count,Nat.mod_eq_of_lt (by change 0+i+1<q;omega),
      Nat.mod_eq_of_lt (by change 1+i+1<q;omega)]
    simp [zeroLamp]
  have bad := (h 0 1).mp e
  rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<q)] at bad
  omega
end OneLamp
