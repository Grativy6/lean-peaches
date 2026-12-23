import FreeFamily
import ShortAndLong
import ThirteenZeros
import ForkFlow
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

open Window.Cover Window.Census
variable {s : Finset ℕ} {k b y bits a w n : ℕ}

theorem positions (k b y : ℕ) : states k b y = rows k b y := by
  rw [states,rows]
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

theorem response_names (H : Meter k a w s) (n : ℕ) :
    Lift.response (2^k.log2) n k%2=1 ↔
      ∃ i∈freeSet s w, n≡i [MOD 2^k.log2] := by
  constructor
  · intro act
    obtain ⟨i,hi,z,same⟩ := active_free H (r:=n) act
    exact ⟨i,mem_filter.mpr ⟨hi,z⟩,same.symm⟩
  rintro ⟨i,hi,same⟩
  obtain ⟨p,z⟩ := mem_filter.mp hi
  rw [response_read k.log2 _ _ (upper H),show n%2^k.log2=i%2^k.log2 from same]
  exact free_active H p z

theorem response_number (H : Meter k a w s) (pos : 0<b) (y : ℕ) :
    mixed k b y=(freeSet s w).card := by
  rw [mixed_formula k b y H.positive pos,←live_card k H.positive,
    free_count H,←live_count k H.positive]
  rfl

theorem next_one : (states 137 13 4096).card=2304 := by
  have h := fork 137 12 0 (by decide)
  rw [←positions,←positions,←positions,twelve_count,
      show (states 137 (12+1) 0).card=2816 from (future_zero 13).mpr (by decide),
      show 0+2^12=4096 by decide, show (12:ℕ)+1=13 by decide] at h
  have solve (x : ℕ) (e : 2*2560=2816+x) : x=2304 := by omega
  exact solve _ h

theorem allocation_137 :
    mixed 137 12 0=32 ∧ locked 137 12 0=1392 ∧ locked 137 12 4096=1136 := by
  have c (z : ℕ) : mixed 137 12 z=32 :=
    (response_number short_complete (by decide) _).trans free137
  refine ⟨c _,?_,?_⟩
  · have t := account 137 12 0
    rw [←positions,c,(future_zero _).mpr (by decide)] at t
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      (Nat.add_left_cancel (show 32+2*locked 137 12 0=32+2*1392 from t.symm.trans (by decide)))
  · have t := account 137 12 4096
    rw [←positions,c,next_one] at t
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      (Nat.add_left_cancel (show 32+2*locked 137 12 4096=32+2*1136 from t.symm.trans (by decide)))

theorem receiver_137 (b y bits : ℕ) (positive : 13≤b) (low : 2^13∣y) :
    Given 137 b y bits ↔ 12≤bits := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  rw [given_iff _ _ _ _ (by decide),←positions,(future_count low _).mpr positive,
    ←at_274,at_274_width]

theorem receiver_odd137 (b y bits : ℕ) (pos : 0<b) (odd : y%2=1) :
    Given 137 b y bits ↔ 5≤bits := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [odd_price _ _ _ _ (by decide) odd]
  rfl

end Window.Addresses
