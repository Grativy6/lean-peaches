import Tangent
import Restored

namespace Window.PrimeBand
open Window.Turn Window.EvenRoot Window.K Window.Warning

def count16 : Tape :=
  [124106489267302166625, 43012032399850348800, 7453419167811700440, 861052202555650560, 74604183430928124, 5171246555354880, 298717909653800, 14785453562880, 640283922278, 24758173440, 857765480, 25858560, 790972, 26880, 280, 0, 1]

def fit16 : Tape :=
  [3764683449368576, 370199211540480, 18649572966400, 724020756480, 25276317696, 880803840, 9175040, 0, 65536]

set_option maxHeartbeats 22000000
set_option maxRecDepth 14000

theorem count_table : Window.Turn.original 16=count16 := by decide +kernel
theorem fit_table : reversed 8 (coeffRoot 8)=fit16 := by decide +kernel

theorem count_eq (n : ℕ) : atRow count16 n = Window.Turn.norm 16 * (ways n 16:ℤ) := by
  rw [atRow,←count_table,original_value,at_center]

theorem fit_eq (n : ℕ) : atRow fit16 n = H 8 (shift 16 n) := by
  rw [atRow,←fit_table,reversed_value]
  rfl

def left (b : ℕ) := Window.Turn.norm 16 * (2:ℤ)^b
def rightWord (b : ℕ) := (word 8 b 0:ℤ)+1

theorem sign16 : signBit 8=true := by decide +kernel

theorem supplied {n b : ℕ} (late : Window.Address.Late n 16 b) :
    atRow count16 n=left b ∧ atRow fit16 n=rightWord b := by
  have big := Window.Address.budget (m:=8) late (by decide +kernel) (by decide +kernel)
  have tag := floor_rule (by decide : 0<8) late.2.2 big
  rw [pow_zero,one_mul,sign16] at tag
  rw [count_eq,late.2.2,Nat.cast_pow,Nat.cast_ofNat,fit_eq]
  exact ⟨rfl,tag.symm⟩

-- The two coordinates are always defined, including on ordinary non-hit rows.
def Same (q x y : ℕ) :=
  atRow count16 x ≡ atRow count16 y [ZMOD (q:ℤ)] ∧
  atRow fit16 x ≡ atRow fit16 y [ZMOD (q:ℤ)]

def Seen (q b x : ℕ) :=
  atRow count16 x ≡ left b [ZMOD (q:ℤ)] ∧
  atRow fit16 x ≡ rightWord b [ZMOD (q:ℤ)]

theorem seen_hit {n b : ℕ} (late : Window.Address.Late n 16 b) (q : ℕ) :
    Seen q b n := by
  obtain ⟨a,c⟩ := supplied late
  rw [Seen,a,c]
  exact ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩

end Window.PrimeBand
