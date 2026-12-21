import Parking

/- A finite alternative. Test only the two flags for consecutive
   changes. This is an extra hypothesis about the two-clock process. -/
noncomputable section
namespace Neighbors
open Pattern Flow Settlement Moving
variable {w : Rates}

def hit (w : Rates) (i : ℕ) := observe w (i+1) (i+1)

/-- After a change in gap i+1, either the last change is still i+1
    a turn later, or both consecutive gaps changed. -/
def both (w : Rates) (i : ℕ) := hit w i - observe w (i+2) (i+1)

theorem twice (h : Law w) (i : ℕ) : 2*both w i = hit w (i+1) := by
  unfold both hit observe
  rw [Flow.split h (i+1) (i+1) le_rfl]
  simp only [size,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,pow_succ]
  ring

def independent (w : Rates) (i : ℕ) :=
  both w i = hit w i * hit w (i+1)

theorem adjacent_iff (h : Law w) (i : ℕ) :
    independent w i ↔ hit w (i+1)=0 ∨ hit w i=1/2 := by
  have g := twice h i
  unfold independent
  constructor
  · intro e
    have v : hit w (i+1) * (hit w i-1/2) = 0 := by linarith
    exact (mul_eq_zero.mp v).imp_right sub_eq_zero.mp
  rintro (a|a) <;> rw [a] <;> linarith

theorem uniform_hit {i} (e : w (i+1) (i+1)=fair (i+1)) : hit w i=1/2 := by
  rw [hit,observe,e,size,Nat.cast_pow,Nat.cast_ofNat]
  have z := Flow.inverse i
  have g := half i
  nlinarith [congrArg (fun x => (2:ℝ)^i * x) g]

def through (w : Rates) (N : ℕ) := ∀ n, n≤N → ∀ r, r≤n → w n r=fair n

theorem by_hits (h : Law w) (N) :
    through w N ↔ ∀ i, i<N → hit w i=1/2 := by
  constructor
  · intro g i l
    exact uniform_hit (g (i+1) l _ le_rfl)
  intro g n l
  induction n with
  | zero =>
    intro r p
    rw [show r=0 by omega,h.start]
    simp [fair]
  | succ n ih =>
    have e : w (n+1) (n+1)=fair (n+1) := by
      have z := g n l
      have u := uniform_hit (w:=fun i _ => fair i) (i:=n) rfl
      rw [hit,observe] at z u
      exact mul_left_cancel₀ (size_pos _).ne' (z.trans u.symm)
    intro r p
    by_cases last : r=n+1
    · rwa [last]
    have old := ih (by omega) r (by omega)
    have v := Flow.split h n r (by omega)
    linarith [half n]

/-- One more gap is needed to probe the last rate. With positive
    witness rates, these local tests are necessary and sufficient. -/
theorem extra_turn (h : Law w) (N : ℕ) (p : ∀ i, i<N → 0<hit w (i+1)) :
    through w N ↔ ∀ i, i<N → independent w i := by
  rw [by_hits h]
  exact ⟨fun g i l => (adjacent_iff h i).mpr (Or.inr (g i l)),
    fun g i l => ((adjacent_iff h i).mp (g i l)).resolve_left (p i l).ne'⟩

/-- A fully positive alternative, indistinguishable through N.
    At gap N+1 half the mass makes a compulsory last change. -/
theorem delayed (N : ℕ) :
    ∃ v, Law v ∧ (∀ n r, r≤n → 0<v n r) ∧ through v N ∧ hit v N=3/4 := by
  let v := Parking.blend (N+1) (1/2)
  refine ⟨v,Parking.legal _ (by norm_num) (by norm_num),
    fun _ _ l => Parking.full _ (by norm_num) (by norm_num) l,?_,?_⟩
  · intro n l r _
    unfold v Parking.blend
    rw [stop,ite_eq_left (by omega)]
    ring
  · have u := uniform_hit (w:=fun i _ => fair i) (i:=N) rfl
    have vpos := size_pos (N+1)
    unfold v
    rw [hit,observe,Parking.blend,stop,ite_eq_right (by omega),ite_eq_left rfl]
    rw [hit,observe] at u
    have one := mul_inv_cancel₀ vpos.ne'
    linarith

theorem seventeen_turns (h : Law w) (p : ∀ i, i<16 → 0<hit w (i+1))
    (tests : ∀ i, i<16 → independent w i) (r f : ℕ) (l : r≤16) :
    cell w 16 r f = (ways r f:ℝ)/65536 := by
  have g := (extra_turn h 16 p).mpr tests
  rw [cell,g 16 le_rfl _ l,fair,div_pow,one_pow,mul_one_div]
  norm_num

end Neighbors
