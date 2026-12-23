import FromExponent
namespace Window.Missing
open Window.K Window.Address
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem displayed :
    word9 93=101 ∧ testBit90 93=true ∧
    seen 23 (Scale.free 23) 90 93=531115763433445331238137445 ∧
    seen 23 (Scale.free 23) 91 93=1769055802718825606137261669 ∧
    seen 7 (Scale.free 7) 5 29=6 ∧ seen 7 (Scale.free 7) 27 29=33243526 :=
  by decide +kernel

theorem ghosts :
    seen 7 (Scale.free 7) 4 10=13 ∧ seen 7 (Scale.free 7) 5 10=29 ∧
    seen 23 (Scale.free 23) 7 10=118 ∧ seen 23 (Scale.free 23) 9 10=246 :=
  by decide +kernel

def ask (w : ℕ) (more : Unit → Bool) :=
  if w=101 then
    if more () then none else some w
  else some w

theorem run (n : ℕ) : ask (word9 n) (fun _ => testBit90 n)=label n := by
  rw [ask,label,select,displayed.1,displayed.2.1]

theorem recognition (n : ℕ) (h : Window.Warning.Extra n 46) :
    n=93 ↔ word9 n=101 ∧ testBit90 n=true := by
  refine ⟨fun e => e.symm ▸ ⟨displayed.1,displayed.2.1⟩,?_⟩
  rintro ⟨a,b⟩
  apply identifies h Window.Roots.row93
  rw [←run,special,ask,a,ite_eq_left rfl,b]
  rfl

end Window.Missing
