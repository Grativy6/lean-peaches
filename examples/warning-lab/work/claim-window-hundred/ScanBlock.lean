import Packed
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def sweep (q B D image : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | len+1,s => image.testBit ((s/D)%q) && sweep q B D image len (advance B D s)

def block (k q B image start len : ℕ) :=
  sweep q B (B^(k+1)) image len (packed B start (k+1))

variable {image B start len : ℕ}

theorem read_block (ok : block k q B image start len = true) (room : q^k < B)
    (lo : start ≤ i) (high : i < start+len) (valid : i < q) :
    image.testBit (ways i (k+1)%q)=true := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    have space : (start+1)^k<B :=
      (Nat.pow_le_pow_left (by omega : start+1≤q) k).trans_lt room
    rw [block,sweep,Bool.and_eq_true,top space,one_step space] at ok
    by_cases h : i=start
    · exact h.symm ▸ ok.1
    exact ih (start:=start+1) ok.2 (by omega) (by omega)

/-- The exponent side of a lift is tested only at surviving offsets. -/
structure Panel where
  q : ℕ
  d : ℕ
  image : ℕ

structure Sound (k : ℕ) (v : Panel) : Prop where
  prime : v.q.Prime
  high : k<v.q
  loop : 2^v.d ≡ 1 [MOD v.q]
  direct : ∀ x : ℕ, x < v.q → v.image.testBit (ways x k%v.q)=true

def see (v : Panel) (b : ℕ) := v.image.testBit (2^(b%v.d)%v.q)

def allSee (s : List Panel) (b : ℕ) := s.all fun v => see v b
def fitsPeriod (s : List Panel) (m : ℕ) := s.all fun v => decide (v.d∣m)

theorem hit_test {v : Panel} (ok : Sound k v) (div : v.d∣m)
    (obs : Observed k m b) : see v (b%m)=true := by
  obtain ⟨n,w⟩ := obs
  have h := (Window.Inside.row_digit ok.prime (Nat.mod_modEq n v.q) ok.high).trans
    ((w v.q ok.prime ok.high (enlarge div ok.loop)).trans (shift ok.loop b))
  have reading := ok.direct _ (Nat.mod_lt n ok.prime.pos)
  rw [see,Nat.mod_mod_of_dvd _ div,←show ways (n%v.q) k%v.q=2^(b%v.d)%v.q from h]
  exact reading

end Window.Hundred
