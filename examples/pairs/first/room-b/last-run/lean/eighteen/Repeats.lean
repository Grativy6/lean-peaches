import RowMask
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

variable {g : Meter} {gs : List Meter}

def Safe (k : ℕ) (gs : List Meter) := ∀ g ∈ gs, Honest k g

theorem nil_safe (k : ℕ) : Safe k [] := by simp [Safe]

theorem safe_push (u : Honest k g) (v : Safe k gs) : Safe k (g::gs) := by
  intro h hh
  rcases List.mem_cons.mp hh with rfl|w
  · exact u
  exact v _ w

def aligned (M : ℕ) (gs : List Meter) := gs.all fun g => decide (g.d∣M)
def reads (gs : List Meter) (b : ℕ) := gs.all (fun g => Pass b g)

theorem keep (h : Observed k m b) (ok : Safe k gs) (div : aligned m gs=true) :
    reads gs (b%m) = true := by
  obtain ⟨n,w⟩ := h
  rw [reads,List.all_eq_true]
  intro g hg
  have cycle : g.d∣m := of_decide_eq_true (List.all_eq_true.mp div g hg)
  have u := ok g hg
  have y := u.admitRow n b (w _ u.prime u.high (enlarge cycle u.loop))
  rw [Pass,Nat.mod_mod_of_dvd _ cycle]
  exact y

/-- Duplicate a d-bit pattern until it covers the desired index. -/
def spread (z d : ℕ) : ℕ → ℕ
  | 0 => z
  | j+1 =>
    let lower := spread z d j
    lower ||| (lower <<< (d*2^j))

theorem spread_ok (row : z.testBit (i%d)=true) (bound : i < d*2^j) :
    (spread z d j).testBit i=true := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at bound
    rw [Nat.mod_eq_of_lt bound] at row
    exact row
  | succ j ih =>
    rw [spread,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true]
    by_cases low : i < d*2^j
    · exact Or.inl (ih row low)
    rw [pow_succ,←mul_assoc] at bound
    refine Or.inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),ih ?_ (by omega)⟩)
    have eq : (i-d*2^j)%d=i%d := by
      have r := Nat.add_mul_mod_self_left (i-d*2^j) d (2^j)
      rw [Nat.sub_add_cancel (by omega)] at r
      exact r.symm
    rw [eq]
    exact row

def layers (m d : ℕ) := (m/d).log2+1

theorem wide (pd : 0<d) : m<d*2^(layers m d) := by
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul pd).mp Nat.lt_log2_self

def stackBits (m : ℕ) : List Meter → ℕ
  | [] => 2^m-1
  | g::t => spread g.mask g.d (layers m g.d) &&& stackBits m t

theorem light (ok : reads gs i=true) (small : i < m)
    (pos : gs.all (fun g => decide (0<g.d))=true) : (stackBits m gs).testBit i=true := by
  induction gs with
  | nil => rw [stackBits,Nat.testBit_two_pow_sub_one,decide_eq_true small]
  | cons t rest ih =>
    rw [reads,List.all_cons,Bool.and_eq_true] at ok
    rw [List.all_cons,Bool.and_eq_true] at pos
    rw [stackBits,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨spread_ok ok.1 (small.trans (wide (of_decide_eq_true pos.1))),ih ok.2 pos.2⟩

def original (x : ℕ) := x ≤ 16 ∨ x = 32
def wanted : ℕ := (2^17-1) ||| 2^32

theorem bit_equiv (i : ℕ) : wanted.testBit i=true ↔ original i := by
  rw [wanted,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,original]
  omega

def Tight (m : ℕ) := ∀ b : ℕ, Observed 16 m b → original (b%m)

theorem tight (ok : Safe 16 gs) (hm : 0<m) (div : aligned m gs=true)
    (pos : gs.all (fun g => decide (0<g.d))=true) (proof : stackBits m gs=wanted) :
    Tight m := by
  intro b test
  rw [←bit_equiv,←proof]
  exact light (keep test ok div) (Nat.mod_lt _ hm) pos

end Window.Exponents
