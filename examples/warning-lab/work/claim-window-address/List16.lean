import Alphabet
namespace Window.Address
open Window.K Window.Warning
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def entries16 : List (ℕ × ℕ × ℕ) := [
  (19,15,0),
  (20,8,0),
  (26,517,0),
  (34,12,0),
  (53,14,0),
  (65,33,0),
  (69,13,0),
  (133,1155,0),
  (142,11,0),
  (143,16,0),
  (148,10,0),
  (152,7,0),
  (158,9,0),
  (174,1030,0),
  (217,260,0),
  (231,1090,0)]
def words16 := entries16.map Prod.fst

theorem covered16 : entries16.all (Valid 8 30 8 7)=true := by decide +kernel

theorem distinct16 : words16.Nodup ∧ words16.length=16 := by decide +kernel

theorem list16 : (table 8 3 30 4 7 8).all
    (fun p => decide (p.1∈words16))=true := by
  decide +kernel

theorem possible16 {d : ℕ} (lo : 7≤d) (N : ℕ) :
    Words 8 30 8 words16 d N := by
  intro w
  constructor
  · exact realizes resolves16 (by decide) (by decide) covered16 N d
  · rintro ⟨n,_,h,rfl⟩
    have p := dvd_trans (Nat.pow_dvd_pow 2 lo) h
    have u := in_table resolves16 (q:=4) (L:=8) (by decide) (by decide) p
    exact of_decide_eq_true (List.all_eq_true.mp list16 _ u)

theorem price16 {d : ℕ} (lo : 7≤d) (N bits : ℕ) :
    Packs 8 30 8 d N bits ↔ 4≤bits := by
  rw [pack_iff (possible16 lo N) distinct16.1,distinct16.2,←Window.K.width_iff]
  rfl

end Window.Address
