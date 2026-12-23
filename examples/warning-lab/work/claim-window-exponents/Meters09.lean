import Meters08
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate103 : Meter := ⟨103,51,0x23c9b7ffdffff⟩
def support103 : ℕ := 0x767e779bf5a0ae32df5fed5fde

theorem row103_0 : rowOK 16 103 support103 0 103=true := by decide +kernel
theorem column103_0 : columnOK 103 support103 gate103.mask 0 51=true := by decide +kernel

theorem safe103 : Honest 16 gate103 := by
  refine make (q:=103) (d:=51) (image:=support103) (mask:=gate103.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row103_0 (by omega) hi
  · intro i hi
    exact column_part column103_0 (by omega) hi

def gate137 : Meter := ⟨137,68,0xf928b9b5f9dfbffff⟩
def support137 : ℕ := 0x1ed5f8d74bf221f0b7b7bf696f757230756

theorem row137_0 : rowOK 16 137 support137 0 137=true := by decide +kernel
theorem column137_0 : columnOK 137 support137 gate137.mask 0 68=true := by decide +kernel

theorem safe137 : Honest 16 gate137 := by
  refine make (q:=137) (d:=68) (image:=support137) (mask:=gate137.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row137_0 (by omega) hi
  · intro i hi
    exact column_part column137_0 (by omega) hi

def gate239 : Meter := ⟨239,119,0x36d4bb2e56dbf1fde4f92d88f7ffff⟩
def support239 : ℕ := 0x7fdf6267f7fd4cf6d779e5c77357aac8db99756fdd371daee58fd2df5716

theorem row239_0 : rowOK 16 239 support239 0 239=true := by decide +kernel
theorem column239_0 : columnOK 239 support239 gate239.mask 0 119=true := by decide +kernel

theorem safe239 : Honest 16 gate239 := by
  refine make (q:=239) (d:=119) (image:=support239) (mask:=gate239.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row239_0 (by omega) hi
  · intro i hi
    exact column_part column239_0 (by omega) hi

def gate307 : Meter := ⟨307,102,0x273e7f6e3f97c3d4657fdbffff⟩
def support307 : ℕ := 0x118ff719c23bfed7eb0ed5fdc6f8ebbff6caddc6eb4af54de9edfdba386ebb2b7efb73f2f6f1f

theorem row307_0 : rowOK 16 307 support307 0 307=true := by decide +kernel
theorem column307_0 : columnOK 307 support307 gate307.mask 0 102=true := by decide +kernel

theorem safe307 : Honest 16 gate307 := by
  refine make (q:=307) (d:=102) (image:=support307) (mask:=gate307.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row307_0 (by omega) hi
  · intro i hi
    exact column_part column307_0 (by omega) hi

def gate443 : Meter := ⟨443,442,0x336be740ffc71be3d5858bfb329a765fad1733e7a4fd6f4f311665def329adf863abebf6e8f56fadedf2798b9eadbddf5fd9db32b6fffff⟩
def support443 : ℕ := 0x69aa5bfed07a6ff09cf1e51b5fffbaaf96d24b7cd5f1cfdba53d6b7cdb731ea5696e14c19f735ddb4defbfe7cfef4bfdb49ddf3dacf335f

theorem row443_0 : rowOK 16 443 support443 0 443=true := by decide +kernel
theorem column443_0 : columnOK 443 support443 gate443.mask 0 442=true := by decide +kernel

theorem safe443 : Honest 16 gate443 := by
  refine make (q:=443) (d:=442) (image:=support443) (mask:=gate443.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row443_0 (by omega) hi
  · intro i hi
    exact column_part column443_0 (by omega) hi

def gate613 : Meter := ⟨613,612,0xb5d1eab335895abbbe1bf6eabeefcdf96ee38bdcfbf2ef5f0dc1c1e1af66dfe76f27a57b2ebba4d6f498debfbd6ead356559ca6ee11156e38fa949cb59fb7fd38f5f6698ff6c6df9dff2fffff⟩
def support613 : ℕ := 0xfeedfbc6e6de97cf556c0e78f74ff77edfb12c6e9f9ca00a4ff55eaed5fd4cc8fab046ed9cc7dd769f6e6e3e5b5d4f2deffb6ab7f9aeb3f49adfdfce5e41dadbd37e7f6f93f2046df4f79b39f

theorem row613_0 : rowOK 16 613 support613 0 613=true := by decide +kernel
theorem column613_0 : columnOK 613 support613 gate613.mask 0 612=true := by decide +kernel

theorem safe613 : Honest 16 gate613 := by
  refine make (q:=613) (d:=612) (image:=support613) (mask:=gate613.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row613_0 (by omega) hi
  · intro i hi
    exact column_part column613_0 (by omega) hi

def gate919 : Meter := ⟨919,153,0x1527735ec7ef6cadeef2e99cfabef9b83bfffff⟩
def support919 : ℕ := 0x73e63aa72647847b04d9ebfefa3fdf46cafcaeefe6dfe7f42ffde7e17fdce766e42d712be2aee70feb61fd6f166bcd861ffb11f881f79f12b75e0ffddd715efdacf4adb17f7d5a77d740ba6fb5aad7d7e8ff6fb96eae3effdfe5c6eff2987cde4a25ab29693ae67bd79fdffd7499bbfbfff7ff

theorem row919_0 : rowOK 16 919 support919 0 919=true := by decide +kernel
theorem column919_0 : columnOK 919 support919 gate919.mask 0 153=true := by decide +kernel

theorem safe919 : Honest 16 gate919 := by
  refine make (q:=919) (d:=153) (image:=support919) (mask:=gate919.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row919_0 (by omega) hi
  · intro i hi
    exact column_part column919_0 (by omega) hi

def gate953 : Meter := ⟨953,68,0xddd637bbbb5c5ffff⟩
def support953 : ℕ := 0xbe6d5b2ffe3d7bb7af665fef9e3fdbb39a9a7693d8cc0dfbce1f7bbcef1f5f54ebb5b6acab656b0fa42d9cdff6a92a79d1f8ee6ece67fb6adc563f7a7b0693cbf31be773d0f771f7c9ede06d57df3d3db3fe3dbfe3f00939a5cd66937ff95e9db7ba619ddff9ffe6fe7fb8e58bc6b13e9ff7e9b1bf477f

theorem row953_0 : rowOK 16 953 support953 0 953=true := by decide +kernel
theorem column953_0 : columnOK 953 support953 gate953.mask 0 68=true := by decide +kernel

theorem safe953 : Honest 16 gate953 := by
  refine make (q:=953) (d:=68) (image:=support953) (mask:=gate953.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row953_0 (by omega) hi
  · intro i hi
    exact column_part column953_0 (by omega) hi

def gate1021 : Meter := ⟨1021,340,0x7eee695bbebe6fc7c8a7b88efd9c637beb5fb3ff6b9cebf7fd8ab6553ffca729f9131c8c5fd1fc73dffff⟩
def support1021 : ℕ := 0xfabc2f7f7f7e82f44acd6dc761ff593b5dfdcf3dfea3bf76ab4f6c77619f6d36f9ff937a9fffe7fff5d73ed8ff5e94becfbcb6ce993a9fff4714b5733f7a7ff143f9aad39d695747edbcfbeca3d7dcee66725bafeed7511d2cd929b6e3ca19bf7d9d657db531243d3a76cb9eae970559daeb96b8b4bc44feef574697b5777df

theorem row1021_0 : rowOK 16 1021 support1021 0 1021=true := by decide +kernel
theorem column1021_0 : columnOK 1021 support1021 gate1021.mask 0 340=true := by decide +kernel

theorem safe1021 : Honest 16 gate1021 := by
  refine make (q:=1021) (d:=340) (image:=support1021) (mask:=gate1021.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row1021_0 (by omega) hi
  · intro i hi
    exact column_part column1021_0 (by omega) hi

def gate1123 : Meter := ⟨1123,1122,0x2d67e9b7c8c7b6fb1dfa2a4dfade9eccf7935c5efe693ed25aff3f6de5e7ec3e3dce5ff7ffe741590edbea5ef07fd15fbbcb6dd5d65efdfa5e8b8baa3eebaa33077bffbad77692e23d1bcbfc72f96437dd9b5d73ced4e67de64b92525bff353fd6fffaced395e32c66b7bfd257e3fdcbdec5f3369afe6890dfe7cab7ab671b58f4e07a6e50dec32a14e53ffff⟩
def support1123 : ℕ := 0x1e0a96debbf9bd2d7499fffa7ff9f61ef361a5b67785b02e67d6dc31abf7b79edfdd2e91ddbb270def5ef8dd99afa6035e889052b57d7aeffbacf67bff97c3bab6fbf348ffc377a09535f7b9b5ad16395d715d1b47dff56499f7effdb8267d5859a4e6b6b9ffd2afebdea73a17ea6bd9c598d8fced61f776cadd4fbf55fbfb576fc66ebe73be92ea71bf3af7f

theorem row1123_0 : rowOK 16 1123 support1123 0 1024=true := by decide +kernel
theorem row1123_1024 : rowOK 16 1123 support1123 1024 99=true := by decide +kernel
theorem column1123_0 : columnOK 1123 support1123 gate1123.mask 0 1024=true := by decide +kernel
theorem column1123_1024 : columnOK 1123 support1123 gate1123.mask 1024 98=true := by decide +kernel

theorem safe1123 : Honest 16 gate1123 := by
  refine make (q:=1123) (d:=1122) (image:=support1123) (mask:=gate1123.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1123_0 (by omega) cut0
    exact row_part row1123_1024 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column1123_0 (by omega) cut0
    exact column_part column1123_1024 (by omega) hi


end Window.Exponents
