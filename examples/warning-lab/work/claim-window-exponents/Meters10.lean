import Meters09
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate2857 : Meter := ⟨2857,102,0xfeb17d35e32bdf7b5ab9bffff⟩
def support2857 : ℕ := 0x1b55f4ffd65b3ea7e71d35edff3ddf45ddc6df9d4e4fd74ff5fb896542ad2fb8176f07df7f57750fff7bf331dbdbb6cdfae89efb934235aa56946b5be77bdea3f1715c5986c9957d6b1b42371cef7bde27faee9078afe6b57f136530f858de98b6c3541ed9fef7e3cfe6ff7195a2dfefd449cf1b2f3234efb7bf32e3f88d8f56f3d99ff4de57ebc4f7efe01ff2ff77df76bdfeeeab5361bfdbeebf15ddaafbdff95fdffa5e9f25bf9ce30f7647ab6eaf6ebe1d8983bc3f7d0d72fbeff9fafedb6e554da7f3e1957bb9dc3c3a764f69eb7926509ff4f75cdaffddfa3c2aa79e5de5bb9fd4be75218bdc790fcfec99c3215d7a04fbede9ce18fcd56e8ffbb9fc54161976fa52ef2fef503d75fd3e4a44747f43fddef996ffe96fdae3bb45dce3fc6f5db592edb577c772275153736d59ff73e39ff737b355dd73775ffed6de7f77aaddf0d67e7760f334ecdb71bbdbfedbb4effe4ee7b37330f2ae732f69f537f47ed8bd3d71f

theorem row2857_0 : rowOK 16 2857 support2857 0 1024=true := by decide +kernel
theorem row2857_1024 : rowOK 16 2857 support2857 1024 1024=true := by decide +kernel
theorem row2857_2048 : rowOK 16 2857 support2857 2048 809=true := by decide +kernel
theorem column2857_0 : columnOK 2857 support2857 gate2857.mask 0 102=true := by decide +kernel

theorem safe2857 : Honest 16 gate2857 := by
  refine make (q:=2857) (d:=102) (image:=support2857) (mask:=gate2857.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2857_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2857_1024 (by omega) cut1024
    exact row_part row2857_2048 (by omega) hi
  · intro i hi
    exact column_part column2857_0 (by omega) hi

def set4 : List Meter := [gate103,gate137,gate239,gate307,gate443,gate613,gate919,gate953,gate1021,gate1123,gate2857]

theorem safeSet4 : Safe 16 set4 :=
  (safe_push safe103 (safe_push safe137 (safe_push safe239 (safe_push safe307 (safe_push safe443 (safe_push safe613 (safe_push safe919 (safe_push safe953 (safe_push safe1021 (safe_push safe1123 (safe_push safe2857 (nil_safe _))))))))))))


end Window.Exponents
