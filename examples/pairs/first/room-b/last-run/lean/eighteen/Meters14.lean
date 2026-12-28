import Meters13
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate2531 : Meter := ⟨2531,2530,0x16fffe63c75fb5d78d3feebeeff7bb868fd68fba691de2fa2f77bb7a49bdcd5b7afed3f7b5b6ffc033a974cfcd393f7bffbb47d6ccd21d20e7fdf21fbf8b4bc355e2fc556a9fa12baa2cb43ce4f375d9af3a55dfb52b72f6f72bef9e9e15ffbe52ebf9ed1faff77dc8c3fffd6fb1bdb4e7f22bfc5a1bc04e663e5e0b7bb7927f573fb6c9ff811ea5eefafc1dcfed725c70b0fdffce8169faebb4a4aefefbe3bd6ff916d0fd47bfe94c4f51a3ff5fde60ee9388d4e6f9ffe7d45433b109f8f7adfbefb11f87bff83a4ef4d2eb3dff7ddb325e9757e36d75be3e5ff7eaba393db9ca86a3b72fbeafe5655b2ba8dbe047fddf89fcd1525febfeea5e3dac66c73bdbe5dfac3deecdc78e5773fdebfccf967ebd7d7f756f99970af7befd7f9ccb7b3f5eff50b1bcbbeddef3bbb33cbca05ef75dde9439d5b7c5c5bbfd7ffff⟩
def support2531 : ℕ := 0x6affe17c3fa3c763bfb67ef6a69df7649fa67bf97eaac3b396e1db8d40ed0cebb7c2fe127bd9bd19f43a13d3deef606a3dfd7ddcf57be787cf7fad8db7fa3e73ff0dff4e66bc0578ff15f3f3ec7fbaaff7afb69978ccf37f2fdaf64eaee977c2dfb55fcf9a22f96de97e96f0fb13742a50be6471d76be96ffad40cf69f643d23afeffc3bcde4dae3f1569fb7bbfc3f8f4feba2f5895aafa60d9cadffbc1f94fe9b9887ed6c34b6e6cbd11f6d01fccf755fffec7f7ad5bdb7ef1cb5ab3bfcfa58ef85c2afe128ca59e4bc9da5f7ec5cfdbdddfcfdfdfafede76caaff672fb77a5c5dea6ecaf3932d3d6edcacffd7cfe1fa3ef6f67c3bdfbc91333d762b25efe9773b77efc42dfddc78f2c7b92abdd72e5edafd759ff3183ec7ed7fecdf5f47f9badbcb9d6fb4f4b7a8f6bd6eaff7aefb82cce27be38a7fbdfb9fd9ffde

theorem row2531_0 : rowOK 16 2531 support2531 0 1024=true := by decide +kernel
theorem row2531_1024 : rowOK 16 2531 support2531 1024 1024=true := by decide +kernel
theorem row2531_2048 : rowOK 16 2531 support2531 2048 483=true := by decide +kernel
theorem column2531_0 : columnOK 2531 support2531 gate2531.mask 0 1024=true := by decide +kernel
theorem column2531_1024 : columnOK 2531 support2531 gate2531.mask 1024 1024=true := by decide +kernel
theorem column2531_2048 : columnOK 2531 support2531 gate2531.mask 2048 482=true := by decide +kernel

theorem safe2531 : Honest 16 gate2531 := by
  refine make (q:=2531) (d:=2530) (image:=support2531) (mask:=gate2531.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2531_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2531_1024 (by omega) cut1024
    exact row_part row2531_2048 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column2531_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact column_part column2531_1024 (by omega) cut1024
    exact column_part column2531_2048 (by omega) hi

def set6 : List Meter := [gate47,gate139,gate277,gate599,gate691,gate967,gate829,gate1289,gate1013,gate1151,gate2531]

theorem safeSet6 : Safe 16 set6 :=
  (safe_push safe47 (safe_push safe139 (safe_push safe277 (safe_push safe599 (safe_push safe691 (safe_push safe967 (safe_push safe829 (safe_push safe1289 (safe_push safe1013 (safe_push safe1151 (safe_push safe2531 (nil_safe _))))))))))))


end Window.Exponents
