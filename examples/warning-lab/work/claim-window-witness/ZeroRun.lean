import BinaryClasses
namespace Window.Witness
open Window.K Window.Warning.Lift Window.Samples

-- Index zero is the least significant digit. Each flagged digit
-- must be a one followed by L zeros within the known width W.
def following (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => following r j ||| (r >>> (j+1))

def alert (r W L : ℕ) := (r ^^^ (r &&& following r L)) % 2^(W-L)

theorem following_zero (r L u : ℕ) : (following r L).testBit u=false ↔
    ∀ t, u<t → t≤u+L → r.testBit t=false := by
  induction L with
  | zero => simp [following];intros;omega
  | succ j ih =>
    rw [following,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_false_iff,ih]
    constructor
    · rintro ⟨old,add⟩ t lo hi
      by_cases same : t=j+1+u
      · rwa [same]
      exact old t lo (by omega)
    · intro h
      exact ⟨fun t lo hi => h t lo (by omega),h _ (by omega) (by omega)⟩

theorem alert_iff (r W L u : ℕ) :
    (alert r W L).testBit u = true ↔
      u+L<W ∧ r.testBit u=true ∧ ∀ t, u<t → t≤u+L → r.testBit t=false := by
  rw [alert,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_and,
    Bool.and_eq_true,decide_eq_true_eq,←following_zero]
  apply and_congr (by omega)
  cases r.testBit u <;> cases (following r L).testBit u <;> decide

theorem same_low {m j n d : ℕ} (le : d≤precision j) :
    2^d ∣ ways n (2^m) ↔
    n%2^(m+d) = climb m (n%2^m) j%2^(m+d) := by
  let i := n%2^m
  have ok := climb_ok m i j (Nat.mod_lt _ (Nat.two_pow_pos _))
  have base := (rebuild_spec m d (climb m i j) 0).mp
    (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (Nat.pow_dvd_pow _ le) ok.2.2))
  rw [ok.1] at base
  change _ ↔ _ = climb m i j%_
  rw [base]
  exact Nat.modEq_zero_iff_dvd.symm.trans (rebuild_spec m d n 0)

theorem drop_zeros (r u L : ℕ)
    (all : ∀ t, u<t → t≤u+L → r.testBit t=false) :
    r%2^(u+L+1) = r%2^(u+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases low : i<u+1
  · rw [decide_eq_true low,decide_eq_true (by omega : i<u+L+1)]
  by_cases hi : i<u+L+1
  · rw [all i (by omega) (by omega)];simp
  · simp only [decide_eq_false low,decide_eq_false hi]

theorem flag_word {r n u L W : ℕ} (nz : n≠0) (size : n.log2=u)
    (fits : u+L<W) :
    r%2^(u+L+1)=n ↔ (alert r W L).testBit u=true ∧ r%2^(u+1)=n := by
  rw [alert_iff]
  constructor
  · intro e
    have top := congrArg (fun b : ℕ => b.testBit u) e
    have high := Nat.testBit_log2 nz
    rw [size] at high
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : u<u+L+1),
      Bool.true_and,high] at top
    have all (t : ℕ) (lo : u<t) (hi : t≤u+L) : r.testBit t=false := by
      have eq := congrArg (fun b : ℕ => b.testBit t) e
      have ne := Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp (size.trans_lt lo))
      simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : t<u+L+1),
        Bool.true_and,ne] at eq
      exact eq
    exact ⟨⟨fits,top,all⟩,(drop_zeros _ _ _ all).symm.trans e⟩
  · rintro ⟨⟨_,_,all⟩,h⟩
    exact (drop_zeros _ _ _ all).trans h

-- A uniform equivalence for every dyadic allowance and every stage.
theorem run_iff {m j n d L : ℕ} (nz : n≠0) (le : d≤precision j)
    (eq : m+d=n.log2+L+1) :
    2^d ∣ ways n (2^m) ↔
      (alert (climb m (n%2^m) j) (m+precision j) L).testBit n.log2=true ∧
      climb m (n%2^m) j % 2^(n.log2+1)=n := by
  rw [same_low le,eq,Nat.mod_eq_of_lt ((Nat.log2_lt nz).mp (by omega : n.log2<n.log2+L+1)),
    eq_comm,flag_word nz rfl (by omega : n.log2+L<m+precision j)]

end Window.Witness
