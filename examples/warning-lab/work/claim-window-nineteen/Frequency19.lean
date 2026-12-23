import Windows19
namespace Window.Nineteen

theorem short (s n : ℕ) : Budget s n n := by
  have := loss_le s n
  unfold Budget
  omega

theorem nearest (k s n : ℕ) (size : 2*n≤due k) : Budget s n (2+9*k) := by
  induction k generalizing s n with
  | zero =>
    have u : n≤due 0 := by omega
    have up := loss_mono s u
    have bound := window 0 s
    rw [show due 0=18 by decide] at size up bound
    unfold Budget
    omega
  | succ k ih =>
    let p := due k
    let m := n/p
    let r := n%p
    have h : 0<p := due_pos _
    have a : n=m*p+r := by rw [mul_comm];exact (Nat.div_add_mod n p).symm
    have b : r<p := Nat.mod_lt _ h
    rw [next_due] at size
    change 2*n≤p*19 at size
    by_cases lo : 2*r≤p
    · have u : m<10 := by
        by_contra! g
        have := Nat.mul_le_mul_right p g
        omega
      have t := (many k s m).add (ih (s+m*p) r lo)
      rw [a]
      exact t.more (by omega)
    · have u : m<9 := by
        by_contra! g
        have := Nat.mul_le_mul_right p g
        omega
      have f : n+(p-r)=(m+1)*due k := by
        rw [Nat.succ_mul]
        change n+(p-r)=m*p+p
        omega
      have t : Budget s (n+(p-r)) (m+1) := by rw [f];exact many _ _ _
      exact (t.remove (ih (s+n) (p-r) (by change 2*(p-r)≤p;omega))).more (by omega)

theorem logarithmic (s n : ℕ) : Budget s n (2+9*(Nat.log 19 n+1)) := by
  apply nearest
  have h := Nat.lt_pow_succ_log_self (by decide : 1<19) n
  unfold due
  omega

theorem rough (k s n : ℕ) : Budget s n (n/due k+n%due k) := by
  have e := (many k s (n/due k)).add (short _ (n%due k))
  rwa [Nat.mul_comm (n/due k),Nat.div_add_mod] at e

theorem relative (r k n : ℕ) (big : 1440*r≤due k) (wide : 1440*r*due k≤n) :
    720*r*(n/due k+n%due k)≤n := by
  have a := Nat.mul_le_mul_right (n/due k) big
  have b := Nat.div_add_mod n (due k)
  have c := (Nat.mul_le_mul_left (1440*r) (Nat.mod_lt n (due_pos k)).le).trans wide
  rw [Nat.mul_comm (due k)] at a
  rw [Nat.mul_comm (due k)] at b
  rw [Nat.mul_add]
  rw [Nat.mul_assoc 720,Nat.mul_assoc 720]
  rw [Nat.mul_assoc 1440] at a c
  omega

/-- Scaled error at most 1/r for all sufficiently long windows, uniformly in the start. -/
theorem density :
    ∀ r : ℕ, ∃ L : ℕ, ∀ n≥L, ∀ s,
      720*r*loss s n ≤ 79*r*n+n ∧ 79*r*n ≤ 720*r*loss s n+n := by
  intro r
  let k := 1440*r
  have big : 1440*r≤due k := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1<19) k)
    have t : k < 19^k ∨ k=0 := by
      by_cases z : k=0
      · exact Or.inr z
      have y := (Nat.log_lt_self 19 z)
      exact Or.inl (h.trans_le (Nat.pow_le_pow_right (by decide) y))
    change k≤18*19^k
    omega
  refine ⟨1440*r*due k,?_⟩
  intro n wide s
  have e := relative r k n big wide
  obtain ⟨h,j⟩ := rough k s n
  have p := Nat.mul_le_mul_left r h
  have q := Nat.mul_le_mul_left r j
  rw [Nat.mul_add,Nat.mul_left_comm r 720,Nat.mul_left_comm r 79,
      Nat.mul_left_comm r 720] at p
  rw [Nat.mul_add,Nat.mul_left_comm r 79,Nat.mul_left_comm r 720,
      Nat.mul_left_comm r 720] at q
  rw [Nat.mul_assoc 720] at e
  simp only [Nat.mul_assoc] at *
  omega

end Window.Nineteen
