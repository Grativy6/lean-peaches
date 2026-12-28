import Further
import FalseBell

namespace EarlySignal
open Window.EvenRoot

/-- Position s is the number of fractional digits to skip before
    asking for d more. The inherited c digits immediately precede them. -/
def Test (m j c s d : ℕ) :=
  c≤s ∧ s+d≤digits m 25 ∧ Run (word m j (digits m 25)) (digits m 25-(s+d)) (c+d)

def SafeEverywhere (m j c d : ℕ) := ∀ s, ¬Test m j c s d

theorem sharp {m j i h e : ℕ} (ok : Report (word m j (digits m 25)) h i e)
    (fits : i+h≤digits m 25) (c d : ℕ) :
    SafeEverywhere m j c d ↔ h<c+d := by
  constructor
  · intro safe
    by_contra! small
    apply safe (digits m 25 - (i+d))
    refine ⟨by omega,by omega,?_⟩
    rw [show digits m 25 - (digits m 25 - (i+d)+d)=i by omega]
    exact fun t ht => ok.1 t (by omega)
  · intro large s test
    exact (price ok c d).mpr large _ test.2.2

theorem min18_0 (d : ℕ) : SafeEverywhere 9 0 11 d ↔ 20≤d := by
  rw [sharp reading18_0 (by decide)]
  omega

theorem min18_1 (d : ℕ) : SafeEverywhere 9 1 11 d ↔ 16≤d := by
  rw [sharp reading18_1 (by decide)]
  omega

theorem min20_0 (d : ℕ) : SafeEverywhere 10 0 27 d ↔ 6≤d := by
  rw [sharp reading20_0 (by decide)]
  omega

theorem min20_1 (d : ℕ) : SafeEverywhere 10 1 27 d ↔ 1≤d := by
  rw [sharp reading20_1 (by decide)]
  omega

theorem old_place : Test 10 0 0 187695771 32 := by
  refine ⟨by decide,by decide,?_⟩
  exact (sole_window _).mpr (by decide)

theorem moved_place : Test 10 0 27 187695798 5 := by
  refine ⟨by decide,by decide,?_⟩
  exact (sole_window _).mpr (by decide)

/-- The original apparent candidate fails on the other side of
    the block even when we ask for no additional fractional digits. -/
theorem before : ¬Test 10 0 27 187695771 0 := by
  intro hit
  have old : Run panel bell 32 := (sole_window _).mpr rfl
  have extra : panel.testBit (bell+32)=true := hit.2.2 0 (by decide)
  apply at_most bell
  intro t small
  rcases lt_or_eq_of_le (show t≤32 by omega) with h|rfl
  · exact old _ h
  · exact extra

theorem unique_at_five (s : ℕ) : Test 10 0 27 s 5 ↔ s=187695798 := by
  constructor
  · rintro ⟨lower,upper,ok⟩
    have eq := (sole_window _).mp ok
    unfold digits bell at *
    omega
  · rintro rfl
    exact moved_place

theorem after : ¬Test 10 0 27 187695798 6 :=
  (min20_0 6).mpr le_rfl _

theorem forced {m j c s d : ℕ} (left : c≤s) (limit : d≤64)
    (fits : s+d≤digits m 25) (low : 2^(64+c) ∣ word m j (s+64)+1) :
    Test m j c s d := by
  have take := keep (i:=64-d) low (by omega)
  have down := drop m j (s+d) (64-d)
  rw [show s+d+(64-d)=s+64 by omega] at down
  rw [down,show 64+c-(64-d)=c+d by omega] at take
  have up := drop m j (s+d) (digits m 25-(s+d))
  rw [Nat.add_sub_of_le fits] at up
  rw [←up] at take
  refine ⟨left,fits,?_⟩
  intro t lt
  have bit := Window.Turn.low_bits take t lt
  rwa [Nat.testBit_div_two_pow,Nat.add_comm] at bit

end EarlySignal
