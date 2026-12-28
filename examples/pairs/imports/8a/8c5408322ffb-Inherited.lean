import Early
import NextInteger
import KeepFactorial

/- Measure the actual square fits. The public stream scale includes
   the factor 4^m used to clear coefficients. -/
noncomputable section
namespace EarlySignal
open Window.K Window.Turn Window.EvenRoot
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 24000000

def Depth (m c : ℕ) :=
  ∀ n : ℕ, ∃ z : ℤ, H m (shift (2*m) n)=(2:ℤ)^c*(2*z+1)

theorem actual18 (n : ℕ) :
    H 9 (shift 18 n) =
      (262144)*shift 18 n^9 +
      (0)*shift 18 n^8 +
      (33423360)*shift 18 n^7 +
      (5133828096)*shift 18 n^6 +
      (169077080064)*shift 18 n^5 +
      (5634376335360)*shift 18 n^4 +
      (178346121740288)*shift 18 n^3 +
      (4663199165054976)*shift 18 n^2 +
      (86539855859472384)*shift 18 n^1 +
      (191398558625169408)*shift 18 n^0 := by
  unfold H form
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [show coeffRoot 9 0 = 262144 by decide +kernel]
  rw [show coeffRoot 9 1 = 0 by decide +kernel]
  rw [show coeffRoot 9 2 = 33423360 by decide +kernel]
  rw [show coeffRoot 9 3 = 5133828096 by decide +kernel]
  rw [show coeffRoot 9 4 = 169077080064 by decide +kernel]
  rw [show coeffRoot 9 5 = 5634376335360 by decide +kernel]
  rw [show coeffRoot 9 6 = 178346121740288 by decide +kernel]
  rw [show coeffRoot 9 7 = 4663199165054976 by decide +kernel]
  rw [show coeffRoot 9 8 = 86539855859472384 by decide +kernel]
  rw [show coeffRoot 9 9 = 191398558625169408 by decide +kernel]
  ring

def change18 (x : ℤ) :=
  (-112270779649175)*x^0 +
    (9317222902323)*x^1 +
    (283937005584)*x^2 +
    (359801264224)*x^3 +
    (-73242714240)*x^4 +
    (12008663808)*x^5 +
    (-1135835136)*x^6 +
    (67399680)*x^7 +
    (-2211840)*x^8 +
    (32768)*x^9

theorem depth18 : Depth 9 11 := by
  intro n
  refine ⟨change18 n,?_⟩
  change H 9 (shift 18 n) = _
  rw [actual18]
  unfold change18 shift
  push_cast
  ring

theorem actual20 (n : ℕ) :
    H 10 (shift 20 n) =
      (1048576)*shift 20 n^10 +
      (0)*shift 20 n^9 +
      (99614720)*shift 20 n^8 +
      (28689039360)*shift 20 n^7 +
      (1066714267648)*shift 20 n^6 +
      (40193344143360)*shift 20 n^5 +
      (1509473208238080)*shift 20 n^4 +
      (48618138752778240)*shift 20 n^3 +
      (1247567136320126976)*shift 20 n^2 +
      (18225456418431959040)*shift 20 n^1 +
      (-418087965763436544000)*shift 20 n^0 := by
  unfold H form
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [show coeffRoot 10 0 = 1048576 by decide +kernel]
  rw [show coeffRoot 10 1 = 0 by decide +kernel]
  rw [show coeffRoot 10 2 = 99614720 by decide +kernel]
  rw [show coeffRoot 10 3 = 28689039360 by decide +kernel]
  rw [show coeffRoot 10 4 = 1066714267648 by decide +kernel]
  rw [show coeffRoot 10 5 = 40193344143360 by decide +kernel]
  rw [show coeffRoot 10 6 = 1509473208238080 by decide +kernel]
  rw [show coeffRoot 10 7 = 48618138752778240 by decide +kernel]
  rw [show coeffRoot 10 8 = 1247567136320126976 by decide +kernel]
  rw [show coeffRoot 10 9 = 18225456418431959040 by decide +kernel]
  rw [show coeffRoot 10 10 = -418087965763436544000 by decide +kernel]
  ring

def change20 (x : ℤ) :=
  (-1938813736813)*x^0 +
    (-5436843358)*x^1 +
    (4294910631)*x^2 +
    (-547496490)*x^3 +
    (219436400)*x^4 +
    (-35415790)*x^5 +
    (4017402)*x^6 +
    (-287560)*x^7 +
    (13100)*x^8 +
    (-340)*x^9 +
    (4)*x^10

theorem depth20 : Depth 10 27 := by
  intro n
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (n:ℤ)*((n:ℤ)+1)=2*z := by
    rcases Int.even_or_odd (n:ℤ) with ⟨s,hs⟩|⟨s,hs⟩
    · exact ⟨s*((n:ℤ)+1),by rw [hs];ring⟩
    · exact ⟨(n:ℤ)*(s+1),by rw [hs];ring⟩
  refine ⟨change20 n + z,?_⟩
  change H 10 (shift 20 n) = _
  rw [actual20]
  unfold change20 shift
  push_cast
  linear_combination (2:ℤ)^27*hz

end EarlySignal
