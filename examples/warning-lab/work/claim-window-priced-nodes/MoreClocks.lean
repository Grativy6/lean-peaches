import FreeFamily
import LocalBudget
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
set_option Elab.async false

def Sheet (k a w limit entries bits : ℕ) (s : Finset ℕ) :=
  0<k ∧ HasDepth k.factorial w ∧ a+k.log2=w ∧ s.card=k ∧
  (∀ i∈s, a≤rent s i ∧ localTest k w s i) ∧
  stopAt s w=limit ∧ volume s a=entries ∧ billBits s w=bits

instance (k a w limit entries bits : ℕ) (s : Finset ℕ) :
    Decidable (Sheet k a w limit entries bits s) := by unfold Sheet HasDepth;infer_instance

variable {k a w limit entries bits : ℕ} {s : Finset ℕ}

theorem Sheet.meter (H : Sheet k a w limit entries bits s) : Meter k a w s :=
  ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,fun _ hi => (H.2.2.2.2.1 _ hi).1,
    fun _ hi => (clears_iff ..).mp (H.2.2.2.2.1 _ hi).2⟩

theorem Sheet.answer (H : Sheet k a w limit entries bits s)
    (b y : ℕ) (low : 2^limit∣y) :
    (states k b y).card=entries ↔ limit≤b := by
  obtain ⟨e,f,_⟩ := H.2.2.2.2.2
  rw [←e] at low
  rw [←e,←f,H.meter.exact_start low]

theorem Sheet.price (H : Sheet k a w limit entries bits s)
    (m B : ℕ) (h : limit≤B) :
    (∃ f, (∑ i∈s, f i)≤m ∧ Supported k s f B) ↔ bits≤m := by
  obtain ⟨e,_,b⟩ := H.2.2.2.2.2
  rw [sum_price H.meter (e.trans_le h),b]

def nodes3 : Finset ℕ := [0,7,15].toFinset
theorem sheet3 : Sheet 3 0 1 6 17 12 nodes3 := by decide +kernel
theorem public3 (b y : ℕ) (prefixZero : 2^6∣y) :
    (states 3 b y).card=17 ↔ 6≤b := sheet3.answer b y prefixZero

def nodes16 : Finset ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].toFinset
theorem sheet16 : Sheet 16 11 15 0 16 0 nodes16 := by decide +kernel
theorem public16 (b y : ℕ) (prefixZero : 2^0∣y) :
    (states 16 b y).card=16 ↔ 0≤b := sheet16.answer b y prefixZero

def nodes17 : Finset ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,31].toFinset
theorem sheet17 : Sheet 17 11 15 5 64 21 nodes17 := by decide +kernel
theorem public17 (b y : ℕ) (prefixZero : 2^5∣y) :
    (states 17 b y).card=64 ↔ 5≤b := sheet17.answer b y prefixZero

def nodes18 : Finset ℕ := [0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,26,37,165].toFinset
theorem sheet18 : Sheet 18 12 16 10 168 36 nodes18 := by decide +kernel
theorem public18 (b y : ℕ) (prefixZero : 2^10∣y) :
    (states 18 b y).card=168 ↔ 10≤b := sheet18.answer b y prefixZero

def nodes20 : Finset ℕ := [0,1,3,4,5,6,7,8,9,10,11,12,13,14,15,18,19,20,41,146].toFinset
theorem sheet20 : Sheet 20 14 18 9 112 44 nodes20 := by decide +kernel
theorem public20 (b y : ℕ) (prefixZero : 2^9∣y) :
    (states 20 b y).card=112 ↔ 9≤b := sheet20.answer b y prefixZero

def nodes22 : Finset ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,42,45].toFinset
theorem sheet22 : Sheet 22 15 19 7 180 64 nodes22 := by decide +kernel
theorem public22 (b y : ℕ) (prefixZero : 2^7∣y) :
    (states 22 b y).card=180 ↔ 7≤b := sheet22.answer b y prefixZero

def nodes42 : Finset ℕ := [0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,35,36,37,38,39,40,41,42,58,85,165].toFinset
theorem sheet42 : Sheet 42 34 39 10 624 120 nodes42 := by decide +kernel
theorem public42 (b y : ℕ) (prefixZero : 2^10∣y) :
    (states 42 b y).card=624 ↔ 10≤b := sheet42.answer b y prefixZero

end Window.Addresses
