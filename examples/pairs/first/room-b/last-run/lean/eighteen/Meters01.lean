import Meters00
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate577 : Meter := ⟨577,144,0x431ef54fe9ca7df4bff77cdddbdf1319ffff⟩
def support577 : ℕ := 0x1ea3b0edadef831b9302563e27ecfa9eeb6eac6f6b4bf74ff6a35fb5f68ffa36c3ebda5bdd7f7b6abbfed7f5d3454eca7cbaef5fb6ddffd353677c71955ee2f19bb77a1dd30a9ff36

theorem row577_0 : rowOK 16 577 support577 0 577=true := by decide +kernel
theorem column577_0 : columnOK 577 support577 gate577.mask 0 144=true := by decide +kernel

theorem safe577 : Honest 16 gate577 := by
  refine make (q:=577) (d:=144) (image:=support577) (mask:=gate577.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row577_0 (by omega) hi
  · intro i hi
    exact column_part column577_0 (by omega) hi

def gate1093 : Meter := ⟨1093,364,0x7d346a76bb6fbfe331eb9333eeeff67b28176e34a4f6fe8edf29b9aef2dcf97c5ec15aeebfe4e40f1dd1755ffff⟩
def support1093 : ℕ := 0x1ffda4eba0ee353d957f75defdce2faafabedf57afbb7dd9cff02dbdf3e546d9747f97d3fe9a78f3e92fa7cadfb74a7660957f2b4bee4db7bd3f19c96d47adfa867dd49ff66ebc7e95bb3dbdcdadb5e472ed7c8b7f3df5e875f37501fbdfaafc0ffff7fe9d8e55badbfdb9de6f1eb7f97de666e35763c8e78b2f5cbffbae7befab679aff4b87bbf757

theorem row1093_0 : rowOK 16 1093 support1093 0 1024=true := by decide +kernel
theorem row1093_1024 : rowOK 16 1093 support1093 1024 69=true := by decide +kernel
theorem column1093_0 : columnOK 1093 support1093 gate1093.mask 0 364=true := by decide +kernel

theorem safe1093 : Honest 16 gate1093 := by
  refine make (q:=1093) (d:=364) (image:=support1093) (mask:=gate1093.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1093_0 (by omega) cut0
    exact row_part row1093_1024 (by omega) hi
  · intro i hi
    exact column_part column1093_0 (by omega) hi

def gate937 : Meter := ⟨937,117,0x1497f777fb1db5ba30bfe7ff0fffff⟩
def support937 : ℕ := 0xffdd63f7fef97ee2cdfbfcd47ebfb6dffbcb78a7edf95ac42fb2de77b64fdff8879f1bdcffe1dffc8c9857a0eb685af8f3eae427ff8777f99cfaff6f89d2ba5a3d1b5179ebbd24c3d1bbef929f74c69a0579bee97fee79ad99f30cdb323c9fc77fff73fd7d29cb33dde0fff0ebffbfdd75e03f071f

theorem row937_0 : rowOK 16 937 support937 0 937=true := by decide +kernel
theorem column937_0 : columnOK 937 support937 gate937.mask 0 117=true := by decide +kernel

theorem safe937 : Honest 16 gate937 := by
  refine make (q:=937) (d:=117) (image:=support937) (mask:=gate937.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row937_0 (by omega) hi
  · intro i hi
    exact column_part column937_0 (by omega) hi

def gate2311 : Meter := ⟨2311,1155,0x555ffc1bd9ff7e1dabb748f0ef0f407fe6ebd37feff3a5eff4ddafdb3e47ea3fcf7ef15cb6f5df8d2fcd77ca631bcfeb3ebfc3fdf0dbcdefa7fecd3afaa78de79d6a773b3ce615eba6ee49fabf4e5f5f49d3933fc6de11aa1e2aedc73a4edcf7ef5ecfd8d6c8dafdafa9f1f1f256f995f083e0c3dd7f9fd345b7aaa72c6b30f46fef41a25da7fff3a6af9352d21f7ffff⟩
def support2311 : ℕ := 0x4fc66dfbe7aeaadf3efdc9a745a5fc6c7d3bb7abf7fcbcde9efdff2effe01ed7bbbc2def70337affb7faf5f746fc92d9e7fdf663f3a7fd4c3ed63d7189d46dc7ddff0ebea3f5f5d38a3d3ffbfbf5bad36bc3e26cf7c39fb9eaf5f8babeedc23ff8ad847951b42fb9b5af67d837ffbd2248903e55dfb5daacdc9a78124cbaceb4579f3b6ea7efcde7f3c7de517c3d424afdf1aaac539dff34fc0be9efff191cb0f363f2b3a4b6ded87fce7e787e7f6fd3afaeb2f36d37772cbf77eed48c7858ff168abf6def39b5293f655b7fbbbef6f563ecfb1acf63ffd8d979b47ed79b7fea2f3b3a5fbfd72eef97775afa4ac577fadc87eaf634e37df75cdf1357ffa32737d5c19fbcd95fedb9d7f7b31f7599d3f7efbcfdfdfee733686baf32efefcefdfb96

theorem row2311_0 : rowOK 16 2311 support2311 0 1024=true := by decide +kernel
theorem row2311_1024 : rowOK 16 2311 support2311 1024 1024=true := by decide +kernel
theorem row2311_2048 : rowOK 16 2311 support2311 2048 263=true := by decide +kernel
theorem column2311_0 : columnOK 2311 support2311 gate2311.mask 0 1024=true := by decide +kernel
theorem column2311_1024 : columnOK 2311 support2311 gate2311.mask 1024 131=true := by decide +kernel

theorem safe2311 : Honest 16 gate2311 := by
  refine make (q:=2311) (d:=1155) (image:=support2311) (mask:=gate2311.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2311_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2311_1024 (by omega) cut1024
    exact row_part row2311_2048 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column2311_0 (by omega) cut0
    exact column_part column2311_1024 (by omega) hi

def gate1429 : Meter := ⟨1429,84,0xe78965eb26fb5e3c7ffff⟩
def support1429 : ℕ := 0x1935b6ad4469ff9f9c81bbde2726fad0fcdc98d136b5bfda7ba97e9dbcbd47f9dd750fa4a7d9ef4afbbdc3bbbfb36799a78b3bffb8dbfb7f3fc76fa7cde92ef85b7a36f9a6efbd18af76c28348fcfddf56df7f827bf1cf77fdfe3d7dcd6cef4ef37792b8eeaf83eeed7a46857b94c51bf5ee99e750d95eb7f9e9b825f3c56af9acbf77ddd3d5b68bef67fef4e36bb10ef24977e6fece9abff5f8ec3fb1fa0561d27f9d5747f67ff0bac21fcbc6aa37abab5bff

theorem row1429_0 : rowOK 16 1429 support1429 0 1024=true := by decide +kernel
theorem row1429_1024 : rowOK 16 1429 support1429 1024 405=true := by decide +kernel
theorem column1429_0 : columnOK 1429 support1429 gate1429.mask 0 84=true := by decide +kernel

theorem safe1429 : Honest 16 gate1429 := by
  refine make (q:=1429) (d:=84) (image:=support1429) (mask:=gate1429.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1429_0 (by omega) cut0
    exact row_part row1429_1024 (by omega) hi
  · intro i hi
    exact column_part column1429_0 (by omega) hi


end Window.Exponents
