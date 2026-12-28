import Meters11
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate2927 : Meter := ⟨2927,1463,0x1db567f77efdb7fb1fc3bc68dcdb9b957af93dbdb4cf87919b1731f99d07d5632b8f3e9f6fff9be19f9eb63fa5f999c5beff50dddd69ac78f77c3e7e5d6d7ff3d84f1ff6d8e7a2ee7dde9b6fae69d81fc7666b575fe1bfd73d73f9f6afd9affe9f7f91664b7f4f785ff365adf7f56967727639d427fdd49d997df7d6c35bb8fafe9fe056e3ffcf7da5a0e6bd64fd3cfcdb4ff360cf32be41f36abd4ff65e7456f3cedc5dd71fed77f563a5770f0b6abc59dc6d4a7dffff⟩
def support2927 : ℕ := 0x7f6b74b5b3e7deae00e36bdf177877bafa1f4b64720d3ffb6d3abaf9b2bff3aeddabf1bdff879dfa370f3997aacbbbd22dc15e718afffdbb96fb69dd73dd5c7ddea6ab8feeaf7ffe12fc9c1e7b76e7bec90a578ca894bb98b803deb09d1cdf93b336eda43e9beb3a7cbffd3bdfa7dcf2b66ffbb3f6205f0f7e9df075f79cd4e7ffc28d278be3dcddc39df59fcef67365e7d357fc59dcfafcae2fb78f0d6affd7afe65f67c9fe7058e75f6b7fc7a36375dd8f64fdb1bb6e4f6fd03d3f9f3dca7eb009a7c4e7dcffbb5bd476bb96bbdecaef5b6d7bf5e5eb6833b34af2dd71ff5517fbf638fe4f6f9c16d0adf286f79ded713fbaeb9546ea3ed97e0ef9577c7f7f022683d7bc9e16f2e292b71b96b95e49f7f8c4aee5f2dec7d93abe68e6241efef7aa13ef9631cdf6bd9dcfe8ebcb6f04ffffa6a75a4771fcb7aedf5a6ffbb6d1e2abfa9feefc7f3bd6f8af665ef5defb7af99ed4a75fb7d8fbb84c3ffcedf6bb3fdfef57ba3d5e7dac95e9bbc757

theorem row2927_0 : rowOK 16 2927 support2927 0 1024=true := by decide +kernel
theorem row2927_1024 : rowOK 16 2927 support2927 1024 1024=true := by decide +kernel
theorem row2927_2048 : rowOK 16 2927 support2927 2048 879=true := by decide +kernel
theorem column2927_0 : columnOK 2927 support2927 gate2927.mask 0 1024=true := by decide +kernel
theorem column2927_1024 : columnOK 2927 support2927 gate2927.mask 1024 439=true := by decide +kernel

theorem safe2927 : Honest 16 gate2927 := by
  refine make (q:=2927) (d:=1463) (image:=support2927) (mask:=gate2927.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2927_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2927_1024 (by omega) cut1024
    exact row_part row2927_2048 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column2927_0 (by omega) cut0
    exact column_part column2927_1024 (by omega) hi

def gate2129 : Meter := ⟨2129,532,0x9cf9c3cf2222fda5f87bee6f0eaff0c3b59fbadfca0f71bd4d405ce7659fe8d3741d7b894ff963b15f3d2faf37ddb9dd5b77d3fd4afb6f3f34fa7c5bfac3372ffffff⟩
def support2129 : ℕ := 0x1d73eac58b396a77d57f3fa426af37dfffffdc7afa774f96fbfceb7364fbee46b33f2eef75fdffa2fb2f1d3e9103c47e7edacff4b1bdd9cb5ff5bb4acff7dae9bb9599ded7686d9b85bb76426d57edba7b9ffdeff38b967abb5a9eff6e77fb7cfb78b4f3c94aac40cb1b79e79f3ed33d258b337f4a5f53abc3fde9b730b5a9f33ffcdeffde9b9ecbda738c56edfef96f57e7bf7ad4ee79ab6cfdbceac7f7fd3eef726f6d3f59edd97e6764f6cdc3aebe68267eee6c3ffc047fc7eb773e072ee91c1f48fff5b3807da93db71fefba4eadbf4b7f9ff66cf2c39e92931fffeff32ebbc7f5af27ee4bef455d7085afcb9983f5272dbdf733dd7b6beb1a44b69326ee1ef5d174ddb7bbb9d75e

theorem row2129_0 : rowOK 16 2129 support2129 0 1024=true := by decide +kernel
theorem row2129_1024 : rowOK 16 2129 support2129 1024 1024=true := by decide +kernel
theorem row2129_2048 : rowOK 16 2129 support2129 2048 81=true := by decide +kernel
theorem column2129_0 : columnOK 2129 support2129 gate2129.mask 0 532=true := by decide +kernel

theorem safe2129 : Honest 16 gate2129 := by
  refine make (q:=2129) (d:=532) (image:=support2129) (mask:=gate2129.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2129_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2129_1024 (by omega) cut1024
    exact row_part row2129_2048 (by omega) hi
  · intro i hi
    exact column_part column2129_0 (by omega) hi

def set5 : List Meter := [gate571,gate419,gate647,gate761,gate1217,gate1483,gate1901,gate2927,gate2129]

theorem safeSet5 : Safe 16 set5 :=
  (safe_push safe571 (safe_push safe419 (safe_push safe647 (safe_push safe761 (safe_push safe1217 (safe_push safe1483 (safe_push safe1901 (safe_push safe2927 (safe_push safe2129 (nil_safe _))))))))))


end Window.Exponents
