import Gate
namespace Window.Address
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

theorem t16 : consistent (table 8 3 30 4 7 8)=true := by decide +kernel
theorem t20 : consistent (table 10 1 27 4 6 7)=true := by decide +kernel
theorem size16 : (slots 8 4 7).length = 16 ∧
    ((table 8 3 30 4 7 8).map Prod.fst).eraseDups.length=16 := by decide +kernel
theorem size20 : (slots 10 4 6).length=64 ∧
    ((table 10 1 27 4 6 7).map Prod.fst).eraseDups.length=24 := by decide +kernel

theorem reduce16 : Reads 8 3 30 7 8 read16 :=
  fun _ p => branch_read resolves16 (by decide) (by decide) t16 p

theorem reduce20 : Reads 10 1 27 6 7 read20 :=
  fun _ p => branch_read resolves20 (by decide) (by decide) t20 p

end Window.Address
