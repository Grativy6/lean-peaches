import Alphabet
namespace Window.Address
open Window.K Window.Warning
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def entries18 : List (ℕ × ℕ × ℕ) := [
  (1,8,0),
  (36,9,1),
  (53,772,0),
  (56,933,6),
  (63,18,2),
  (87,922,3),
  (115,14,1),
  (150,15,0),
  (153,16,0),
  (167,10,3),
  (178,899,0),
  (184,37,6),
  (188,17,1),
  (202,11,0),
  (205,12,0),
  (219,518,1),
  (240,13,2),
  (254,7,0)]
def words18 := entries18.map Prod.fst

theorem covered18 : entries18.all (Valid 9 11 8 6)=true := by decide +kernel

theorem distinct18 : words18.Nodup ∧ words18.length=18 := by decide +kernel

theorem list18 : (rowTable).all
    (fun p => decide (p.1∈words18))=true := by
  rw [rowTable,eighteen_entries]
  decide +kernel

theorem possible18 {d : ℕ} (lo : 11≤d) (N : ℕ) :
    Words 9 11 8 words18 d N := by
  intro w
  constructor
  · exact realizes resolves18 (by decide) (by decide) covered18 N d
  · rintro ⟨n,_,h,rfl⟩
    have p := dvd_trans (Nat.pow_dvd_pow 2 lo) h
    have e : seen 9 11 8 (n%512)=seen 9 11 8 n :=
      digit_address resolves18 (Nat.mod_mod_of_dvd _ (by decide))
    have u : (seen 9 11 8 n,n%512) ∈ rowTable :=
      List.mem_map.mpr ⟨_,survives p,Prod.ext e rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp list18 _ u)

theorem price18 {d : ℕ} (lo : 11≤d) (N bits : ℕ) :
    Packs 9 11 8 d N bits ↔ 5≤bits := by
  rw [pack_iff (possible18 lo N) distinct18.1,distinct18.2,←Window.K.width_iff]
  rfl

end Window.Address
