import OneMoreChoice

namespace Window.Menu
open Window.K Window.Warning

/-- The observer can request a different finite precision in each base
    on every turn. The same infinite record can be read at later indices. -/
def clock (B : Finset ℕ) (ask : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => B.sup (ask 0)
  | t+1 => max (clock B ask t+1) (B.sup (ask (t+1)))

variable {B : Finset ℕ} {ask : ℕ → ℕ → ℕ} {k b m : ℕ}

theorem grows_clock (B : Finset ℕ) (ask : ℕ → ℕ → ℕ) : StrictMono (clock B ask) := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [clock]
  exact Nat.le_max_left _ _

theorem enough_time {i j : ℕ} (mem : m∈B) (le : i≤j) :
    ask i m≤clock B ask j := by
  have h := Finset.le_sup (f:=ask i) mem
  apply le_trans _ ((grows_clock B ask).monotone le)
  cases i with
  | zero => exact h
  | succ t => rw [clock];exact h.trans (le_max_right _ _)

def Answers (B : Finset ℕ) (k b : ℕ) (ask : ℕ → ℕ → ℕ) (rows : ℕ → ℕ) :=
  ∀ i j, i≤j → ∀ m∈B,
    rows j ≡ rows i [MOD m^(ask i m)] ∧ ways (rows j) k ≡ 2^b [MOD m^(ask i m)]

theorem play {rows : ℕ → ℕ} (h : ∀ m∈B, History m k (2^b) rows) (ask : ℕ → ℕ → ℕ) :
    Answers B k b ask (rows ∘ clock B ask) := by
  intro i j le m mem
  have same := (h m mem).keeps ((grows_clock B ask).monotone le)
  exact ⟨same.of_dvd (pow_dvd_pow _ (enough_time mem le_rfl)),
    ((h m mem).matchesCount _).of_dvd (pow_dvd_pow _ (enough_time mem le))⟩

def Ledger (B : Finset ℕ) (k b : ℕ) :=
  ∃ rows, StrictMono rows ∧ (∀ i, k<rows i ∧ ¬Extra (rows i) k) ∧
    ∀ ask, Answers B k b ask (rows ∘ clock B ask)

theorem supports (h : Copies (product B) k b) : Ledger B k b := by
  obtain ⟨rows,g,t⟩ := h (fun _ => 0)
  exact ⟨rows,g.grows,fun i => ⟨g.big i,(t i).2.2.2⟩,
    fun ask => play (fun _ mem => g.project (divides mem)) ask⟩

theorem forever (p : Panel B) (hk : 2≤k) (hit : Realizes k b)
    (stride H : ℕ) (pos : 0<stride) :
    ∃ t>0, stride∣t ∧ ∀ j>0,
      H<b+t*j ∧ ¬Realizes k (b+t*j) ∧ Ledger B k (b+t*j) := by
  obtain ⟨a,big,e⟩ := hit
  obtain ⟨t,l,d,all⟩ := beyond hk (Nat.lt_trans Nat.one_pos p.big) big.le e stride H pos
  exact ⟨t,l,d,fun j u =>
    ⟨(all j u).1,(all j u).2.1,supports (all j u).2.2⟩⟩

theorem seven_ledgers (i : Fin 7) (j : ℕ) :
    Ledger seven (allowance i) (challenge (allowance i) j) ∧
    ¬Realizes (allowance i) (challenge (allowance i) j) :=
  ⟨supports (simultaneous i j),(seven_forever i j).2.2⟩

theorem lift_row {k b : ℕ} (lower : 2*k≤b) (p : Panel B) (hk : k≤1)
    {rows : ℕ → ℕ} (h : ∀ i, k<rows i)
    (all : ∀ ask, Answers B k b ask (rows ∘ clock B ask)) : Realizes k b := by
  apply (exact_fresh p k).mpr hk b lower |>.mp
  intro d
  let ask : ℕ → ℕ → ℕ := fun _ _ => d
  exact ⟨_,h (clock B ask 0),fun _ mem => (all ask 0 0 le_rfl _ mem).2⟩

theorem limit (p : Panel B) (k : ℕ) :
    (∀ b≥2*k, Ledger B k b → Realizes k b) ↔ k≤1 := by
  constructor
  · intro ok
    by_contra! high
    have first : Realizes k (2*k) := ⟨2*k+1,by omega,(odd_half k).1⟩
    obtain ⟨t,_,_,all⟩ := forever p high first 1 0 (by decide)
    exact (all 1 (by decide)).2.1 (ok _ (Nat.le_add_right _ _) (all 1 (by decide)).2.2)
  · rintro bnd b le ⟨rows,_,hi,a⟩
    exact lift_row le p bnd (fun i => (hi i).1) a

end Window.Menu
