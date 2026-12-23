import LiftingCell
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u r x y j a b d : ℕ}

def ready (u r x j : ℕ) := 2^(2^u-1+j) ∣ ways (row u x) (allowance u r)

theorem odd_cancel (h : Odd x) (d b : ℕ) : 2^d∣x*b ↔ 2^d∣b :=
  ⟨(Nat.coprime_two_left.mpr h).pow_left d |>.dvd_of_dvd_mul_left,
    fun q => dvd_mul_of_dvd_right q _⟩

theorem Lane.track (h : Lane u r) (a : ClassOne u r x) (b : ClassOne u r y)
    (done : ready u r x j) :
    ready u r y j ↔ x≡y [MOD 2^(start u r+j)] := by
  rw [←h.bits a b j,tied,ready,←odd_cancel a.1 _ (ways (row u y) (allowance u r)),←Nat.modEq_zero_iff_dvd]
  have v : y*ways (row u x) (allowance u r) ≡ 0 [MOD 2^(2^u-1+j)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right done _)
  exact ⟨fun e => v.trans e.symm,fun e => e.symm.trans v⟩

theorem same_miss (ha : 2^d∣a) (hb : 2^d∣b)
    (na : ¬2^(d+1)∣a) (nb : ¬2^(d+1)∣b) :
    a≡b [MOD 2^(d+1)] := by
  obtain ⟨v,ov,rfl⟩ := depth_form ⟨ha,na⟩
  obtain ⟨w,ow,rfl⟩ := depth_form ⟨hb,nb⟩
  have h : v≡w [MOD 2] := (Nat.odd_iff.mp ov).trans (Nat.odd_iff.mp ow).symm
  rw [pow_succ]
  exact h.mul_left' _

theorem Lane.fork (h : Lane u r) (a : ClassOne u r x) (done : ready u r x j) :
    ready u r (x+2^(start u r+j)) (j+1) ↔ ¬ready u r x (j+1) := by
  let y := x+2^(start u r+j)
  have b : ClassOne u r y := h.next_cell a j
  have prev : ready u r y j := (h.track a b done).mpr (first_new x _).1
  have split : ¬x≡y [MOD 2^(start u r+(j+1))] := by
    rw [←add_assoc];exact (first_new x _).2
  change ready u r y _ ↔ _
  constructor
  · exact fun ey ex => split ((h.track a b ex).mp ey)
  · intro miss
    by_contra bad
    apply split
    rw [←h.bits a b (j+1),tied,←add_assoc]
    apply same_miss (dvd_mul_of_dvd_right done _) (dvd_mul_of_dvd_right prev _)
    · rw [odd_cancel b.1,add_assoc]
      exact miss
    · rw [odd_cancel a.1,add_assoc]
      exact bad

def reads (u r x j : ℕ) : Prop :=
  2^(2^u-1+j) ∣ (along (row u x) (allowance u r)).2

instance (u r x j : ℕ) : Decidable (reads u r x j) := by unfold reads;infer_instance

theorem reads_iff (u r x j : ℕ) : reads u r x j ↔ ready u r x j := by
  rw [reads,ready,along_exact]

-- Each new binary digit needs one count test on the current representative.
def climb (u r : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
      let a := climb u r j
      if reads u r a (j+1) then a else a+2^(start u r+j)

theorem Lane.valid (h : Lane u r) (j : ℕ) :
    ClassOne u r (climb u r j) ∧ ready u r (climb u r j) j ∧
    climb u r j<2^(start u r+j) := by
  induction j with
  | zero =>
    rw [climb,add_zero]
    refine ⟨origin _ _,?_,Nat.one_lt_two_pow (by have := h.prices;omega)⟩
    rw [ready,add_zero,saturated _ _ (by unfold row allowance;rw [mul_one];omega)]
    rw [row,mul_one]
  | succ j ih =>
    obtain ⟨a,v,b⟩ := ih
    rw [climb,←add_assoc,pow_succ]
    dsimp only
    split
    · next hx => exact ⟨a,(reads_iff ..).mp hx,by omega⟩
    · next hx => exact ⟨h.next_cell a _,(h.fork a v).mpr ((reads_iff ..).not.mp hx),by omega⟩

end Window.High
