import Meters17
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate311 : Meter := ⟨311,155,0x5ed8a7ff19c2b2fdbe82fdff1a69d5e1bbffff⟩
def support311 : ℕ := 0x3cbddd928d4cf5ec9cdfbdbf75c7fc3eed7fb6215cb34572d6fd85c94eb5e340f0747bef8db7fe

theorem row311_0 : rowOK 16 311 support311 0 311=true := by decide +kernel
theorem column311_0 : columnOK 311 support311 gate311.mask 0 155=true := by decide +kernel

theorem safe311 : Honest 16 gate311 := by
  refine make (q:=311) (d:=155) (image:=support311) (mask:=gate311.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row311_0 (by omega) hi
  · intro i hi
    exact column_part column311_0 (by omega) hi

def gate373 : Meter := ⟨373,372,0x1fdc84fa83bde3c1633a7d9bf6fc3c3fa0d5b7ff9dbfd9713e8d544ea72779e3eb31c76368eec904dafdbf19fffff⟩
def support373 : ℕ := 0x1353c48bf0f0817df37f6512db7b632bd9ad5be5ff576346dbc7eb8b3b4f3b89f67de3adb77ef92bdeb2ef7155eb97

theorem row373_0 : rowOK 16 373 support373 0 373=true := by decide +kernel
theorem column373_0 : columnOK 373 support373 gate373.mask 0 372=true := by decide +kernel

theorem safe373 : Honest 16 gate373 := by
  refine make (q:=373) (d:=372) (image:=support373) (mask:=gate373.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row373_0 (by omega) hi
  · intro i hi
    exact column_part column373_0 (by omega) hi

def gate1303 : Meter := ⟨1303,651,0x2944ca1e79bc71da64b7345dbfe92d3c0352a8559a63cbfbf63eec6f76dd8d5dbe3d37bbeede7cbf9b6c6dd68bddf7bd85f14d57b9fa2edf3fef6b75227fd28dbfed1f9dffab9c3f1fd9876bf6d1d9bffff⟩
def support1303 : ℕ := 0x3bfb7367366bf0b0fae5f935ef6ed5593f77cf944b13bddb34e8eb6b13eaa9e342199dfaf7dab638eeaffacf92737adf79ee7d74774b7e7efdadebba5be1b03877eebd8eeed77bf60fdeabd4a1e74df74becb2fef1fd071bfea439e69ce76ffb7f256f4a37d54da56e8dd1e7537c7cf9fe3bde0ec504a5c57ffddbaaddbe8ef53ff6477ead17e2d64ffdaf9ef5adf57a7f6f77cb5352afba3bf78dad764c8faeff3bff

theorem row1303_0 : rowOK 16 1303 support1303 0 1024=true := by decide +kernel
theorem row1303_1024 : rowOK 16 1303 support1303 1024 279=true := by decide +kernel
theorem column1303_0 : columnOK 1303 support1303 gate1303.mask 0 651=true := by decide +kernel

theorem safe1303 : Honest 16 gate1303 := by
  refine make (q:=1303) (d:=651) (image:=support1303) (mask:=gate1303.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1303_0 (by omega) cut0
    exact row_part row1303_1024 (by omega) hi
  · intro i hi
    exact column_part column1303_0 (by omega) hi

def gate1117 : Meter := ⟨1117,1116,0xc6fb2b7e002dbbab736acaf8df9bec472602f73fa5f9c13a359ef928dd9cb67efff731bb1f1d21ee6be3f7df37f87eed6787d1f3fe6f7b7942d859ce77737d7fbdac1e74576ac39deff57d9453b9223ee230a46e9ed947d7ee7ee27de7becfff3ea2359b70c3feeef6f6feda7cfd07a366ddd5be6ee7dae8f7c3a8dfbef8abe77af6f751b3e276f7aefffff⟩
def support1117 : ℕ := 0x9fef8f658e7863eeff15c6d5effdbfc32cae050f53ff3de5040de5521c2d9f1ab7527e5b9e3c7e3d2f152e6cff3feaa8f32cf7e7ff4fb0dff5fc77fcb9f0dfb149abf462b97cdd6afabbca7f6b7c1f7f3dc2fefbff6ffb1a3635f48fbf7dffcff62d2be2769f9f7aa7e60475d739bc320bfff974ae34d69efca5cedf959efa5fcebdfff7518a1a5711fbf7f

theorem row1117_0 : rowOK 16 1117 support1117 0 1024=true := by decide +kernel
theorem row1117_1024 : rowOK 16 1117 support1117 1024 93=true := by decide +kernel
theorem column1117_0 : columnOK 1117 support1117 gate1117.mask 0 1024=true := by decide +kernel
theorem column1117_1024 : columnOK 1117 support1117 gate1117.mask 1024 92=true := by decide +kernel

theorem safe1117 : Honest 16 gate1117 := by
  refine make (q:=1117) (d:=1116) (image:=support1117) (mask:=gate1117.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1117_0 (by omega) cut0
    exact row_part row1117_1024 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column1117_0 (by omega) cut0
    exact column_part column1117_1024 (by omega) hi

def gate1489 : Meter := ⟨1489,744,0xf7c16760addf1f76eff2fcefb7ca97431b0ea4bb6ffdc5bf4b0acf7b335562b2cfcf37339ffffa9db8ebdaab9f5bebccdef744fcd5d7fb588cfdddac0f97dcfdffec2dc148d095fda7e4fe2470d6ab89897c9bcb5b31dff6e76fddffff⟩
def support1489 : ℕ := 0xbfe6b8eeb5f6c9d9233ddafc96df3fded7fb41fba7bb3eb7ce9fda4a4392e1e624d0b5b1bef5e3feb4336bb7fe3ae55f5f5357f9fdbfd7ed0f33c7f3f97bd7a17a761ce6fad1c7bdf33e25abffad77fac3edefbb55bf74bc0b6b67af2b5f9ccc7b4620bde7fbd5a1b78a68ef69ca5f617f7afb6e8eacb78f778ddf5598e4337f5f5c87ffff2f4fef73c1bbebb3dbabdbb75b2f19a801827bebdf99f379843ffc464e5c853a7bcf8f2adfe9d6c8d56f3f6837be5526af895fdff7

theorem row1489_0 : rowOK 16 1489 support1489 0 1024=true := by decide +kernel
theorem row1489_1024 : rowOK 16 1489 support1489 1024 465=true := by decide +kernel
theorem column1489_0 : columnOK 1489 support1489 gate1489.mask 0 744=true := by decide +kernel

theorem safe1489 : Honest 16 gate1489 := by
  refine make (q:=1489) (d:=744) (image:=support1489) (mask:=gate1489.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1489_0 (by omega) cut0
    exact row_part row1489_1024 (by omega) hi
  · intro i hi
    exact column_part column1489_0 (by omega) hi

def gate1861 : Meter := ⟨1861,1860,0xda3d54b8a4fe43e7aabcf37f963b93e9dea7de5d7bcfd06f9eb7f5bcdfefbbe93143dff1287bdc750ef6d2f6ffee19556dfc678ff49df1bf661f07caff35f4ea79663df33b197d6be795ff3c77961c5b47f14c7fcf5ae7789cc679efcf67785fbef8bbfdecedf58f376ff646da7feb7e6b1520ebf20f3ec09bbfdfc506b6ecdb219fefcdf7448d4d5e87c5ed6e26f4599a3b3332ebb3aa7f2eece5574b3da35a9bebdb92b34c3df4f6f7ad22cf818c7c4e6dfdbb917582801fa7b1fa709eb0928ff4f1e9cf8957bc37eadeeb1f7e9edbdbceb67ba97f9c7efdb02e95957f68b5f9f7721d76d7ffff⟩
def support1861 : ℕ := 0xd26bb06a39db17dc6b2cbb3d1eaafff99b4f73f243083fecaf6eed5eee5fdaa59dffa4b8f6eecc9cbbcd9d7aa77c138e2933be2ae7d12dc4b93ee9fd7d57ac486c1eaf5f7e8e4bcc7f637feddc49e1fb6ad77f7bff1873fb3f7edcfe5087f67f8b6eec1406c02fded6196f7576b6273de4b9f5fb5e6afd61674cb7a82b640fb96b9a37fd66fbf7f9ae6bf9d31d38043fd5b7ff76b3f29f97d7bfbc47df53bb31a59edbae6e657bb0be9d78ccbc37bfaefee3311dd4946a4dbd7d3b3e195a67e84f718c7f2735bba6fb9eddbbed03d37979bfe7fe19068ffbfc276dd9fa73f9e8f95f67fb9f633ff17

theorem row1861_0 : rowOK 16 1861 support1861 0 1024=true := by decide +kernel
theorem row1861_1024 : rowOK 16 1861 support1861 1024 837=true := by decide +kernel
theorem column1861_0 : columnOK 1861 support1861 gate1861.mask 0 1024=true := by decide +kernel
theorem column1861_1024 : columnOK 1861 support1861 gate1861.mask 1024 836=true := by decide +kernel

theorem safe1861 : Honest 16 gate1861 := by
  refine make (q:=1861) (d:=1860) (image:=support1861) (mask:=gate1861.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1861_0 (by omega) cut0
    exact row_part row1861_1024 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column1861_0 (by omega) cut0
    exact column_part column1861_1024 (by omega) hi


end Window.Exponents
