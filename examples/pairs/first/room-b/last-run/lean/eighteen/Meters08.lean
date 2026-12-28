import Meters07
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate4801 : Meter := ⟨4801,1200,0x555ffc52f5faaec47dfefb41848b6c6ef77bb68ffc71e1ae72fa56f7b74d9ddf6b5cfd1bb3e3a7fdc6fb285e63bb4bb59737fe1257adb3f7d766dfbcd5b1eaa77da77fb896ed7ff99599fe7dc8e8118c4bb9b2cc72a57028c8e9461f9c6a3db16ff757d5960795fbbdf70d94f7cffc681b24ef7d17fe7fb15b79ccedeedfbe0a73c96727bd7de13f58494fe7fbece6cab3d3bbbdffff⟩
def support4801 : ℕ := 0xf333bfff7bbfd4ffd6fea58c59cbfdf7fa8ef328fccbfffa9ef713357fe38f6bf7ce6c15d9fdeff2940f5fdbc119a7da65ebeb6caa4cabafb7d5aad606dc778c793de52356363f72af99e5bffd5202bcadfbe87ddb53307f9bf2fe832d89ae4fb45d43d5fdfb1d2aae3cea9c0377d2b3de1fd4bd2e6df6ff8abf3f8fb8bb19e8f6ffddfea2f75ff62969d25d73f5e21df62eef3f3dbbfbdfc7aa30f0ff75eaabab23d4e25ef7f2fe2fa17bef0aaed7bdc70fb2f1c97f7d4a517db92fd7bbd6b3da5b2e66dc2ef68b17f5fbee8b01708977dfd75fd2af8c91ae1e7eb54f3f5ce7ab505e8d679fc73ee19d77ee11d766e94dff270e4decebeffab5cbd5f6f4077676e8dc7bad2c55f77fe76bb6aff68fdfdfaff7ffebf74d65856447ebc4e279db4fc63c2d95da56be7effc9a8c4f5acc7b7e9d9dfffec465defbed7fa739fcbbb792f738bc781627d7aff958e5b1ff94760c5e9a74bb2a29db642d7210f2f4d68fda1ddeffd4fd47cdfeee916dbafffdbdb75cc7dbbc9d3df77bfbae8fa19f7fb35e5bb341d7fe1923fbe577ed33b297f8bb4bc5edb262aca7ff926d6ff23efa48901eaddde54ff899caea73dd54bb578a25b6d9e7fed1b3badab3ef4ee7dff7cba575e7de7f5cf83f8b64be61bc545fafc3bd74aef7fbce5eb9b3df22e3c96f95bb7fb796bd27961f55d8d2ceb6cb9af7df997e4b3ff3cf535d645fdd66f3d935eef3c535c392dd3cbeaed6fcb93afbadfff8dcd7156fd45dfeff39cee3b72dde8a9774d577f174dbd37b9ecfaeffdf96f7fdd7557c2fb5b1bbee5ff5653fd76d3936c27705fe757c77dabe56ad60a5d2127f4f59dbdef77

theorem row4801_0 : rowOK 16 4801 support4801 0 1024=true := by decide +kernel
theorem row4801_1024 : rowOK 16 4801 support4801 1024 1024=true := by decide +kernel
theorem row4801_2048 : rowOK 16 4801 support4801 2048 1024=true := by decide +kernel
theorem row4801_3072 : rowOK 16 4801 support4801 3072 1024=true := by decide +kernel
theorem row4801_4096 : rowOK 16 4801 support4801 4096 705=true := by decide +kernel
theorem column4801_0 : columnOK 4801 support4801 gate4801.mask 0 1024=true := by decide +kernel
theorem column4801_1024 : columnOK 4801 support4801 gate4801.mask 1024 176=true := by decide +kernel

theorem safe4801 : Honest 16 gate4801 := by
  refine make (q:=4801) (d:=1200) (image:=support4801) (mask:=gate4801.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row4801_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row4801_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact row_part row4801_2048 (by omega) cut2048
    by_cases cut3072 : i < 4096
    · exact row_part row4801_3072 (by omega) cut3072
    exact row_part row4801_4096 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column4801_0 (by omega) cut0
    exact column_part column4801_1024 (by omega) hi

def set3 : List Meter := [gate101,gate251,gate401,gate701,gate1051,gate2801,gate4801]

theorem safeSet3 : Safe 16 set3 :=
  (safe_push safe101 (safe_push safe251 (safe_push safe401 (safe_push safe701 (safe_push safe1051 (safe_push safe2801 (safe_push safe4801 (nil_safe _))))))))


end Window.Exponents
