import RateLaw
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Hundred
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 32768
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}
variable {y v c : ℕ}

theorem tight101 : Tight M101 :=
  carry proved (d:=101) (by decide) (by decide) legal101 (by decide)
    (by decide +kernel) blocks101

theorem tight103 : Tight M103 :=
  carry tight101 (d:=103) (by decide) (by decide) legal103 (by decide)
    (by decide +kernel) blocks103

theorem tight107 : Tight M107 :=
  carry tight103 (d:=107) (by decide) (by decide) legal107 (by decide)
    (by decide +kernel) blocks107

theorem exact : {r | ∃ n b, ways n 16=2^b ∧ b%M107=r} =
    ↑(insert 32 (range 17) : Finset ℕ) :=
  list_of_residues tight107 (by decide)

def before (n : ℕ) := width (size n 16 false)
def laps (n : ℕ) := before n / M107

theorem hit_eq (hit : Extra n 16) : ways n 16=2^before n := by
  obtain ⟨_,b,e⟩ := (power_iff ..).mp hit
  rw [before,width_eq e];exact e

theorem hit_record (hit : Extra n 16) :
    original (before n%M107) ∧ width (size n 16 true)=before n+1 :=
  ⟨full107 (actual_fits _ (hit_eq hit)),hit⟩

theorem through107 (hit : Extra n 16) (ne : n≠33) :
    M107≤before n ∧
    4850450862254548893366439870992735415465548303≤n.log2+1 ∧
    606306357781818611670804983874091926933193538≤(n.log2+8)/8 := by
  have floor := bits_at (t:=4850450862254548893366439870992735415465548300)
    tight107 hit ne (by decide +kernel)
  exact ⟨later tight107 (by have := lower_half _ _ hit;omega) (hit_eq hit),by omega,by omega⟩

theorem only33 (small : n.log2+1<4850450862254548893366439870992735415465548303) :
    Extra n 16 ↔ n=33 := by
  constructor
  · intro hit
    exact of_not_not (fun ne => small.not_ge (through107 hit ne).2.1)
  rintro rfl
  exact halfway 16

theorem constants16 : floorAt 16 1 0=47 ∧ floorAt 16 15 0=201 ∧
    M107=1113121*ceiling ∧ Window.Growing.jump 16=1 := by decide +kernel

theorem longer (hi : 0<k) (lt : x<y) (one : ways x k=2^b) (two : ways y k=2^c) :
    b<c := by
  have z := Lift.strict_runs k y x hi lt
  rw [one,two] at z
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp z

theorem next_lap (one : Extra x 16) (two : Extra y 16) (lt : x<y)
    (same : before x%16=before y%16) (past : x≠33) :
    2*laps x ≤ laps y := by
  have order := longer (by decide) lt (hit_eq one) (hit_eq two)
  have e : before x%(16*Window.Growing.jump 16)=before y%(16*Window.Growing.jump 16) := by
    rw [constants16.2.2.2,mul_one];exact same
  have pair := track (a:=1) (h:=1) (D:=1) (c:=0) (by decide) (by decide) (by decide)
    (by decide) order e (counts_hit _ _ (by have := lower_half _ _ one;omega) (hit_eq one))
    (counts_hit _ _ (by have := lower_half _ _ two;omega) (hit_eq two))
  rw [constants16.1,one_mul] at pair
  have small := (hit_record two).1
  have high := (through107 one past).1
  unfold original at small
  unfold laps
  unfold M107 at small high ⊢
  omega

theorem same_band (pos : 0<j)
    (all : ∀ n∈S, Extra n 16 ∧ j≤laps n ∧ laps n<2*j) :
    S.card≤16 := by
  have off : ∀ n∈S, n≠33 := by
    rintro _ h rfl
    have z := (all _ h).2.1
    rw [laps,before,width_eq (odd_half 16).1,show 32/M107=0 by decide] at z
    omega
  have inj : Set.InjOn (fun n => before n%16) ↑S := by
    intro x a y b eq
    obtain ⟨h,lo,hi⟩ := all x a
    obtain ⟨v,u,w⟩ := all y b
    rcases lt_trichotomy x y with lt|e|gt
    · have := next_lap h v lt eq (off x a);omega
    · exact e
    have := next_lap v h gt eq.symm (off y b);omega
  rw [←card_range 16]
  exact card_le_card_of_injOn _ (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))) inj

end Window.Prefix
