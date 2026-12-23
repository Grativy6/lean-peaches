import Bands
namespace Window.Turn

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem ticket16 : check 16 16 1 line 17 18 3389=true := by decide +kernel

theorem ticket23 : check 23 23 2 line 3696 3697 161436=true := by decide +kernel

theorem ticket8 : check 16 8 1 second 3360 3361 94610=true := by decide +kernel

theorem ticket4 : check 16 4 1 fourth 5053440 5053441 106378252=true := by decide +kernel

theorem ticket2 :
    check 16 2 1 eighth (-1483659018241) (-1483659018240) 105383279984672=true :=
  by decide +kernel

theorem from16 {n : ℕ} (h : 1701≤n) :
    Inside 16 16 1 line 17 18 (shift 16 n) :=
  checked ticket16 (by decide) (by unfold shift;omega)

theorem from23 {n : ℕ} (h : 80728≤n) :
    Inside 23 23 2 line 3696 3697 (shift 23 n) :=
  checked ticket23 (by decide) (by unfold shift;omega)

theorem from8 {n : ℕ} (h : 47312≤n) :
    Inside 16 8 1 second 3360 3361 (shift 16 n) :=
  checked ticket8 (by decide) (by unfold shift;omega)

theorem from4 {n : ℕ} (h : 53189133≤n) :
    Inside 16 4 1 fourth 5053440 5053441 (shift 16 n) :=
  checked ticket4 (by decide) (by unfold shift;omega)

theorem from2 {n : ℕ} (h : 52691639992343≤n) :
    Inside 16 2 1 eighth (-1483659018241) (-1483659018240) (shift 16 n) :=
  checked ticket2 (by decide) (by unfold shift;omega)

end Window.Turn
