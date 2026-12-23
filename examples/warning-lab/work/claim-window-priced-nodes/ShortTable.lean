import PublicMeter
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option Elab.async false

/-- Each address is cut immediately after its last shared low bit. -/
def short137 : Finset ℕ :=
  [0,1,2,3,6,8,9,10,11,12,13,14,15,16,17,18,
   19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,
   35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,
   51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,
   67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,
   83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,
   99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,
   115,116,117,118,119,120,121,122,123,124,125,126,127,132,133,134,
   135,136,137,255,275,389,391,1156,2146].toFinset

def billBits (s : Finset ℕ) (w : ℕ) := ∑ i∈s, (rent s i+radius s i-w)
def rowBits (s : Finset ℕ) := ∑ i∈s, radius s i

def localTest (k w : ℕ) (s : Finset ℕ) (i : ℕ) :=
  clears i k (2^(rent s i+radius s i-w))

instance (k w : ℕ) (s : Finset ℕ) (i : ℕ) : Decidable (localTest k w s i) := by
  unfold localTest;infer_instance

theorem short_numbers :
    short137.card=137 ∧ threshold short137=147 ∧ volume short137 127=2816 ∧
    billBits short137 134=351 ∧ rowBits short137=997 := by
  decide +kernel

theorem short_footing : ∀ i∈short137, 127≤rent short137 i ∧ rent short137 i≤135 ∧
    7≤radius short137 i ∧ radius short137 i≤12 ∧
    localTest 137 134 short137 i := by
  decide +kernel

theorem short_complete : Meter 137 127 134 short137 := by
  refine ⟨by decide,factorial_bits,by decide,short_numbers.1,fun i hi =>
      (short_footing i hi).1,?_⟩
  exact fun i hi => (clears_iff ..).mp (short_footing i hi).2.2.2.2

end Window.Addresses
