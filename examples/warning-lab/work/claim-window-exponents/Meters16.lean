import Meters15
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate2437 : Meter := ⟨2437,2436,0x31770ab2df7e5ff953f305173dff2c9c67eafbc5cd733fef03fbe5b4ee66eef6f82f6cf3fcf2bf13dff1361df6bd3dfdf769e1efff9dde662cb21e63dcaca973f6efda8ff5dac255a1f6ac7ec9f8c7b77ddbff9bb6b6ff1cff7dd1fd742be7debffc7b4da36a13a9dea9fa6fbdcc0feeabbf7b8c5762cff63ae9731beb9e5ffabce6e9ec9dc38eee3a4fb32b966ccb9a699dfff07d83dbdddb7278da7b11fb33ced5f3ae67dadbbd5bbd7b37469baf4b0a7448d3fbf3fdddfc3954ff6875ff37d3e461cea73365be6a79e37a13c21f5f8bcf275b8afb87dcefde4be29a5af7dfbd78cfb19ef4ee15fba7d0efce8dbebb9ef22c3af07ffbb995dd51dc337dfefffab4b1b52df3723e9ee49ced0f6f65e57efe4f5c6afadef5ef769b1ffdfd6f37cdd91afb611064b5df5f2d38dfff3ffff⟩
def support2437 : ℕ := 0x1f5fa7ae61eb78fb3e1225f8ebdefa87514c3b8d611abfff956b36adcbffe0c6e35e2df857e4d4fc407d638f3a2beffdd5fa7efd715ef4b4f76917ffbeb9293ee17ff52a7db5e0c3bb15dff8ed9fe09c592efd77eca755aeaf6dcfb75abff0877d1d7ed5febdfcc6ba25dbc3b91c3bf6ba6cafdd7919e0375ef2333e549341ff777d5dbdfdd4ddb739cf772b9bebf6f9ae4adaef5e6767dec32d557ca3eaff6c5dfd1bab56f2e4ebbff976775630436fe3f9e3dafad5da719a7ed101abb7ee55b53bef1fe9f9ea7a2ffd72df4e672fb9bfb8a7ffc8f5b4b65c8ef55eecffb43f7fd66bf94f5d65f9f7c69dbe8b7fed7ec7df0583e73e7efe4cf759d6ed66d043e7fbb72d6ff0b4837fbecb31c5afb77b83bfe9eafd17f777f8b9820dffff6f57b7b73efbf6e007f35fff8f5681e7fd3fdf

theorem row2437_0 : rowOK 16 2437 support2437 0 1024=true := by decide +kernel
theorem row2437_1024 : rowOK 16 2437 support2437 1024 1024=true := by decide +kernel
theorem row2437_2048 : rowOK 16 2437 support2437 2048 389=true := by decide +kernel
theorem column2437_0 : columnOK 2437 support2437 gate2437.mask 0 1024=true := by decide +kernel
theorem column2437_1024 : columnOK 2437 support2437 gate2437.mask 1024 1024=true := by decide +kernel
theorem column2437_2048 : columnOK 2437 support2437 gate2437.mask 2048 388=true := by decide +kernel

theorem safe2437 : Honest 16 gate2437 := by
  refine make (q:=2437) (d:=2436) (image:=support2437) (mask:=gate2437.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2437_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2437_1024 (by omega) cut1024
    exact row_part row2437_2048 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column2437_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact column_part column2437_1024 (by omega) cut1024
    exact column_part column2437_2048 (by omega) hi

def gate3307 : Meter := ⟨3307,3306,0x36f7f7fab4edaa9ccdcbf657feafbc5fe7f9f7ffe7a82b7cfeb0ad7d17d6939e7eb99fcf71919c7de584fff8db9a3595f95e4ef2c744ffef06ea632327cfbb6c858b3dab2bf17a38a3953bb737bf73ff34dafff8fb72faf7ffcf75f7abe1eeeee8dabed67859306dbac3f79ca4307deb69f1ffd6fbe7e0fd4eb797d9727fccbf19f3996bc1f590bfefdaaf7106e172c9bcfe4fd5978ef79f9ffab7fdfdf75e57feffb7be7146cf3c4ffb76defebfad98e5fe76fff4a8dfdaeaf9ebcdc6b6fc8df3df3b80912efbc93978b52bffbde7fb3aa79949f30feeac19cb6d2fcd5ffff7ee60554ecedde7feb17fef95d5d6cb7dd26edbb1046fdf71b7695ce766195f62f76b8779b71bdfbefd97bee95fedc8fddfbded7baa37f758aa6ef5fcbeddf967df72c9fd53feaf475773f88b4efcdaff5de7eff454d36b273bb9db51bf3bf35f8a656f7faab9ae5cff8bc1b95df3fe1e4769971396435dbecbbfcb5685642ef5afa7fbdd8ef066fa7dfc1fed5fe6abf8d75383fb63e9fb17af35bfb686f7eff6f06f514d5fe762eebef1faaa66db1862017ffa7eccb3deb619f9bf7ffff⟩
def support3307 : ℕ := 0x67048b6ffffb75dbf44ddeba8f4b3d959377d3ab8b1f5912eb77df75ee7ff4d57cb756ffe6debf5eab3fe4dbd575e7f97435546e3ab86775ef1edc2bdec525efbffda2fdf426dfdf75a3f19b55fa85fa7bdeb1ff0217b97ee7d6d77bd3f90da6ffbf3c39def7bf7d21e9bf7ff77b9cfff68ae7fffdc3777bfebae6becaabfe0daa897dfcdfe88d8d6bf7869577db7f898dd8efa82f6b7efb75cec56fff7fedd025ddbf6b6efd83d7d2ef5782559a17d5a0dffaf1f22253f7eeef75aff7def9957cffcaee75589b797a5a6aeb67f34ffe87ebed97dd11ecee7deff833ef7aeacd1fe756b77eef1a5c5ef0ac493faf5d253a89e757efef0e8f28f4f2429f869bc0e2f8f5f5beff78eef1f5d5ad3f6fdbe1ff7feb1afae27775f8b23e0d3df3f0a7be3e23713d6b5dee34d578763e98e6bbbfcf76a9ba6dd72b56398fcf2d73d772efdffeddf6dbe1ce12fcfcf21b2f24a3b2d7617b67defdb49f9bc71bf7f6d634c3d5b8b31dd58c9d65748abac83befe3df87fff771fffffed91fcfb7b7f7b7e36f8ea3f87e3bfafa7ef5db27f6bde046f6583ee7ebb55ee7d77dfd993f7

theorem row3307_0 : rowOK 16 3307 support3307 0 1024=true := by decide +kernel
theorem row3307_1024 : rowOK 16 3307 support3307 1024 1024=true := by decide +kernel
theorem row3307_2048 : rowOK 16 3307 support3307 2048 1024=true := by decide +kernel
theorem row3307_3072 : rowOK 16 3307 support3307 3072 235=true := by decide +kernel
theorem column3307_0 : columnOK 3307 support3307 gate3307.mask 0 1024=true := by decide +kernel
theorem column3307_1024 : columnOK 3307 support3307 gate3307.mask 1024 1024=true := by decide +kernel
theorem column3307_2048 : columnOK 3307 support3307 gate3307.mask 2048 1024=true := by decide +kernel
theorem column3307_3072 : columnOK 3307 support3307 gate3307.mask 3072 234=true := by decide +kernel

theorem safe3307 : Honest 16 gate3307 := by
  refine make (q:=3307) (d:=3306) (image:=support3307) (mask:=gate3307.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row3307_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row3307_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact row_part row3307_2048 (by omega) cut2048
    exact row_part row3307_3072 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column3307_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact column_part column3307_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact column_part column3307_2048 (by omega) cut2048
    exact column_part column3307_3072 (by omega) hi


end Window.Exponents
