import Alphabet
namespace Window.Address
open Window.K Window.Warning
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def entries20 : List (ℕ × ℕ × ℕ) := [
  (7,8,0),
  (10,10,1),
  (27,17,1),
  (46,146,5),
  (59,16,0),
  (61,13,0),
  (64,6,0),
  (66,7,0),
  (68,14,0),
  (79,9,3),
  (81,5,0),
  (84,19,2),
  (88,11,1),
  (94,15,0),
  (105,12,1),
  (108,99,2),
  (110,18,5),
  (117,196,2),
  (125,20,2),
  (127,41,3)]
def words20 := entries20.map Prod.fst

theorem covered20 : entries20.all (Valid 10 27 7 5)=true := by decide +kernel

theorem distinct20 : words20.Nodup ∧ words20.length=20 := by decide +kernel

theorem list20 : (table 10 1 27 4 7 7).all
    (fun p => decide (p.1∈words20))=true := by
  decide +kernel

theorem possible20 {d : ℕ} (lo : 7≤d) (N : ℕ) :
    Words 10 27 7 words20 d N := by
  intro w
  constructor
  · exact realizes resolves20 (by decide) (by decide) covered20 N d
  · rintro ⟨n,_,h,rfl⟩
    have p := dvd_trans (Nat.pow_dvd_pow 2 lo) h
    have u := in_table resolves20 (q:=4) (L:=7) (by decide) (by decide) p
    exact of_decide_eq_true (List.all_eq_true.mp list20 _ u)

theorem price20 {d : ℕ} (lo : 7≤d) (N bits : ℕ) :
    Packs 10 27 7 d N bits ↔ 5≤bits := by
  rw [pack_iff (possible20 lo N) distinct20.1,distinct20.2,←Window.K.width_iff]
  rfl

end Window.Address
