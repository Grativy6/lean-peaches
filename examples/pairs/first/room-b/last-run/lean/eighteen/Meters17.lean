import Meters16
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate9281 : Meter := ⟨9281,1160,0xc6b7386a17fcf7b7ca66b73ade6f6833c7b34bf8b9e578c3331fa9fed3fb3fffbd38f5bf69ab16cfe58bf97b86930d2937db21c564f9d9cc83dda5b7bbbffad97ec7d5cff74d817bab6aaeddd7fedbff2c79a785f7c2b6f3cd7677ff5e957d8973e1d755de8a635ff7d72c3f71ffd9e7ee5fadbe66fad66ff70f74ad93ecfc5a760ed49cb9972dbd1785fdef65cbedffff⟩
def support9281 : ℕ := 0xd6db7e3feef3ffd4dcef5becbd13c2bfec5b99ffdbe6cfcdddfa1dfd03daf5ff7ccff7f270eabadc3fdcceffe72ceba20cffff999b657bf7e1fffef77209febe36f571cf7f64ec3d86e4f971e492efdafad7d59dd799f9fbe3dda7a32e4f2fd83f5f9ec7dff37ffd7f9e6edaf75d23ff6ecc1d2fb4a94675b15f67593e98db96e51bf7cb96e0eedf7fc67f9677362f579dac12dcc4cf31f3d9672717eceaeee6e5f9fb7f7cb7b50fb46b617ffb20ff91a7be557373fde77efbcd8e762491bb63fcd39987e69d7c9ab0bb2deb569ef89ffe44fef6f69a93b75b7c0f2b9cff08b5e56fe5b336dbee7f7cd93ee9efbf9dff7c6fe88a2cd6967faddf6db7d1b27ec857bdb7b3ecef6bf2bbed17a2c631f8c692ffe7f9f6cf1fa7af0d38c592ddd477f6fe87ca6fefcaf3fd9d6ffb99763fcc65f9bdfaa145c057af7fb4477df78f6aa9b96bd73fa3acdcfec6d16e37f73fb6b58b9394dd9b4ffeb73f63793cdbd5f6f37f7299a911dee1f464b8f0b28791efd554a0eefc14aef7ec63ee9fd5e6571f2cdd77d1e5a2cfe61b84df3e1894ff173f978bf4e9b13e67b5eb153eed61d7dc1dfeada5defb95f41aec3fbe397c67ab91ddeea2f3c57da38fa6b8c8bf3ebfd53cd7ded0e23b34e9f3feba7d7e28739f913e3fdaffce77bff7bcf6e52c52babbf5add7de6dd9f70ff79f168f386ce6b2137cf2d9febf739a9c238f1877e675ffcbbd89cc805f0e363ceefece36eb77f235a9d7673f9d77df9ff95dee2eda9e73ffc6714b56aeabbc8f9fbdd25ef7ef5bd7d9676f18843d959eef9fa7ca457f4ebbf3d613fdaa7fa5bd3ff3d4d9efed5631f57ea9e56c1add6f85d672e931d6c46bd16aee7b3247ec117d4fefe8a51173758fe3bf5d7f5ce5c7fd5c716f36841b1699fc47b5e83d37bf1c2ec1fd7333bde2ee5d757c59fc977f3df61f5ee7d7f9aa1e3d3edbf2fafab8da3919debb55e783dba84b1a25bbcdeea2759d7df5fa6bbca6dfd7f4c7fe67153bcfdfdda4ce8feff98cbe5379d16e93b76a3a1b7bae47d7edeacb39fb373db8a5f0577ddb3fecef357f39aec8b0f297d43ef5a0fb59c5bbd751a9ed3e9c3853af91b7fbe61adec317338998ffe2dc1b5e1dc7e43dfe5adff9cf11eaf637a39a7d17f70ffd77fda2f7aafd7d728f37e73d703b1babafecb794603feb9cbed6ac3bddc97864e6cb1dbdcf69dcf9dfa389331beaa73977eed4bbb7ac9ebedb8e55f0e6f6aaff58bbf1c37dbd6bd839e27a9b5bd4ad60ef9ce7f98cfffce5cabfcc3bd89e27fedffa6afbff6709d0f67ef4bde315ffbd77dd5e2f0efe3fed65b8e77ae279345d67bdeedefdb6a782d8c9e17faebd0eccdcf874fcb6bfaf3f21da4cd53fd4bbb110fbf70717db4a17db3ebddf9e53e93b6a8b7cbe3fd9d9a27694a7a7066fdef2ff37b57ebefa7e6e4df7d9fbf93ba45778c5fdfe1df38790d7f99bde974ffa1bfd7718deda774cb0dfc4747bcd819aece5685f7da5b515ccf5ecf76f5c4bd7fdf3dd392dc7fe941af4b72c2b37b74a35c19c43ffee39f5a3fc556bf1fdbfd7fdfa7e9d5c9d001317e64a7cf547712324fde9df73fd51ffdb033f1ef1b95e66ff68cf3fff9199bbcaeb7f6e7a2615abe3e26f7e39e97bb6d50797

theorem row9281_0 : rowOK 16 9281 support9281 0 1024=true := by decide +kernel
theorem row9281_1024 : rowOK 16 9281 support9281 1024 1024=true := by decide +kernel
theorem row9281_2048 : rowOK 16 9281 support9281 2048 1024=true := by decide +kernel
theorem row9281_3072 : rowOK 16 9281 support9281 3072 1024=true := by decide +kernel
theorem row9281_4096 : rowOK 16 9281 support9281 4096 1024=true := by decide +kernel
theorem row9281_5120 : rowOK 16 9281 support9281 5120 1024=true := by decide +kernel
theorem row9281_6144 : rowOK 16 9281 support9281 6144 1024=true := by decide +kernel
theorem row9281_7168 : rowOK 16 9281 support9281 7168 1024=true := by decide +kernel
theorem row9281_8192 : rowOK 16 9281 support9281 8192 1024=true := by decide +kernel
theorem row9281_9216 : rowOK 16 9281 support9281 9216 65=true := by decide +kernel
theorem column9281_0 : columnOK 9281 support9281 gate9281.mask 0 1024=true := by decide +kernel
theorem column9281_1024 : columnOK 9281 support9281 gate9281.mask 1024 136=true := by decide +kernel

theorem safe9281 : Honest 16 gate9281 := by
  refine make (q:=9281) (d:=1160) (image:=support9281) (mask:=gate9281.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row9281_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row9281_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact row_part row9281_2048 (by omega) cut2048
    by_cases cut3072 : i < 4096
    · exact row_part row9281_3072 (by omega) cut3072
    by_cases cut4096 : i < 5120
    · exact row_part row9281_4096 (by omega) cut4096
    by_cases cut5120 : i < 6144
    · exact row_part row9281_5120 (by omega) cut5120
    by_cases cut6144 : i < 7168
    · exact row_part row9281_6144 (by omega) cut6144
    by_cases cut7168 : i < 8192
    · exact row_part row9281_7168 (by omega) cut7168
    by_cases cut8192 : i < 9216
    · exact row_part row9281_8192 (by omega) cut8192
    exact row_part row9281_9216 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column9281_0 (by omega) cut0
    exact column_part column9281_1024 (by omega) hi

def set7 : List Meter := [gate59,gate233,gate349,gate523,gate929,gate1451,gate1567,gate1741,gate2437,gate3307,gate9281]

theorem safeSet7 : Safe 16 set7 :=
  (safe_push safe59 (safe_push safe233 (safe_push safe349 (safe_push safe523 (safe_push safe929 (safe_push safe1451 (safe_push safe1567 (safe_push safe1741 (safe_push safe2437 (safe_push safe3307 (safe_push safe9281 (nil_safe _))))))))))))


end Window.Exponents
