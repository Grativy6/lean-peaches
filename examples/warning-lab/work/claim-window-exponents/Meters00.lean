import Repeats
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate29 : Meter := ⟨29,28,0x1b1ffff⟩
def support29 : ℕ := 0x1b9f57df

theorem row29_0 : rowOK 16 29 support29 0 29=true := by decide +kernel
theorem column29_0 : columnOK 29 support29 gate29.mask 0 28=true := by decide +kernel

theorem safe29 : Honest 16 gate29 := by
  refine make (q:=29) (d:=28) (image:=support29) (mask:=gate29.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row29_0 (by omega) hi
  · intro i hi
    exact column_part column29_0 (by omega) hi

def gate37 : Meter := ⟨37,36,0x3a171ffff⟩
def support37 : ℕ := 0x7efe3e796

theorem row37_0 : rowOK 16 37 support37 0 37=true := by decide +kernel
theorem column37_0 : columnOK 37 support37 gate37.mask 0 36=true := by decide +kernel

theorem safe37 : Honest 16 gate37 := by
  refine make (q:=37) (d:=36) (image:=support37) (mask:=gate37.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row37_0 (by omega) hi
  · intro i hi
    exact column_part column37_0 (by omega) hi

def gate53 : Meter := ⟨53,52,0xc4b35aca5ffff⟩
def support53 : ℕ := 0x1d759f786bcbd7

theorem row53_0 : rowOK 16 53 support53 0 53=true := by decide +kernel
theorem column53_0 : columnOK 53 support53 gate53.mask 0 52=true := by decide +kernel

theorem safe53 : Honest 16 gate53 := by
  refine make (q:=53) (d:=52) (image:=support53) (mask:=gate53.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row53_0 (by omega) hi
  · intro i hi
    exact column_part column53_0 (by omega) hi

def gate67 : Meter := ⟨67,66,0xe17324b51ddbffff⟩
def support67 : ℕ := 0x37fc83e7305bde7bf

theorem row67_0 : rowOK 16 67 support67 0 67=true := by decide +kernel
theorem column67_0 : columnOK 67 support67 gate67.mask 0 66=true := by decide +kernel

theorem safe67 : Honest 16 gate67 := by
  refine make (q:=67) (d:=66) (image:=support67) (mask:=gate67.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row67_0 (by omega) hi
  · intro i hi
    exact column_part column67_0 (by omega) hi

def gate71 : Meter := ⟨71,35,0x5bf4bffff⟩
def support71 : ℕ := 0x7517de6df1596b877f

theorem row71_0 : rowOK 16 71 support71 0 71=true := by decide +kernel
theorem column71_0 : columnOK 71 support71 gate71.mask 0 35=true := by decide +kernel

theorem safe71 : Honest 16 gate71 := by
  refine make (q:=71) (d:=35) (image:=support71) (mask:=gate71.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row71_0 (by omega) hi
  · intro i hi
    exact column_part column71_0 (by omega) hi

def gate131 : Meter := ⟨131,130,0xca73b8e54aeacfd95dec0de3b4c1ffff⟩
def support131 : ℕ := 0x1fff4c8faa1bff6cb22e23619b9a79bdf

theorem row131_0 : rowOK 16 131 support131 0 131=true := by decide +kernel
theorem column131_0 : columnOK 131 support131 gate131.mask 0 130=true := by decide +kernel

theorem safe131 : Honest 16 gate131 := by
  refine make (q:=131) (d:=130) (image:=support131) (mask:=gate131.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row131_0 (by omega) hi
  · intro i hi
    exact column_part column131_0 (by omega) hi

def gate97 : Meter := ⟨97,48,0xaec1ff7bffff⟩
def support97 : ℕ := 0x1e7bea58f754a91afbb5f3fde

theorem row97_0 : rowOK 16 97 support97 0 97=true := by decide +kernel
theorem column97_0 : columnOK 97 support97 gate97.mask 0 48=true := by decide +kernel

theorem safe97 : Honest 16 gate97 := by
  refine make (q:=97) (d:=48) (image:=support97) (mask:=gate97.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row97_0 (by omega) hi
  · intro i hi
    exact column_part column97_0 (by omega) hi

def gate199 : Meter := ⟨199,99,0x611bbb9d85b9c1b57c9ffffff⟩
def support199 : ℕ := 0x5d9dfdfdc6c171c8df8c9ec33e1edb06d776c77f0bedffeb5e

theorem row199_0 : rowOK 16 199 support199 0 199=true := by decide +kernel
theorem column199_0 : columnOK 199 support199 gate199.mask 0 99=true := by decide +kernel

theorem safe199 : Honest 16 gate199 := by
  refine make (q:=199) (d:=99) (image:=support199) (mask:=gate199.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row199_0 (by omega) hi
  · intro i hi
    exact column_part column199_0 (by omega) hi

def gate181 : Meter := ⟨181,180,0xe2b68e2aa18febdc96d57e76bf4acd9b1dcd7ffcbffff⟩
def support181 : ℕ := 0x11b9f8b6fef51b8aad66d65ea22fbffaf7a32b7ff9cf9f

theorem row181_0 : rowOK 16 181 support181 0 181=true := by decide +kernel
theorem column181_0 : columnOK 181 support181 gate181.mask 0 180=true := by decide +kernel

theorem safe181 : Honest 16 gate181 := by
  refine make (q:=181) (d:=180) (image:=support181) (mask:=gate181.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row181_0 (by omega) hi
  · intro i hi
    exact column_part column181_0 (by omega) hi

def gate353 : Meter := ⟨353,88,0xe126fa2aeefbdbaee1ffff⟩
def support353 : ℕ := 0x1f29572aff7ffdf737f4326b331f03c8ef0e57ff551dfd13dfddea63fb8db96a546f393f5242c7bede1e7fbf7

theorem row353_0 : rowOK 16 353 support353 0 353=true := by decide +kernel
theorem column353_0 : columnOK 353 support353 gate353.mask 0 88=true := by decide +kernel

theorem safe353 : Honest 16 gate353 := by
  refine make (q:=353) (d:=88) (image:=support353) (mask:=gate353.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row353_0 (by omega) hi
  · intro i hi
    exact column_part column353_0 (by omega) hi

def gate211 : Meter := ⟨211,210,0x2e98cfbf3b5d18d45dcf7b1bafcd4f3cd3fdbd1afdbf597ffffff⟩
def support211 : ℕ := 0x29edd47ff717efef83ebd58f124bbdc96c7edf55fffd7c9bfe7fe

theorem row211_0 : rowOK 16 211 support211 0 211=true := by decide +kernel
theorem column211_0 : columnOK 211 support211 gate211.mask 0 210=true := by decide +kernel

theorem safe211 : Honest 16 gate211 := by
  refine make (q:=211) (d:=210) (image:=support211) (mask:=gate211.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row211_0 (by omega) hi
  · intro i hi
    exact column_part column211_0 (by omega) hi

def gate421 : Meter := ⟨421,420,0x91eca37f2eb30f33f5f433ed1774f63da54985ed73e5ed9d5923fa4cbedb2f8db786e7f9b0fafffdf7fee25a48c9df4d7654fffff⟩
def support421 : ℕ := 0x1aecc1d25f797bd995ffbb81eb2b3bfc699e1cfccfd94785d6d05ecbf7eb4afd0c884fffaf8bda6b3d7bdbdf2d6c6eaadb6be7ff97

theorem row421_0 : rowOK 16 421 support421 0 421=true := by decide +kernel
theorem column421_0 : columnOK 421 support421 gate421.mask 0 420=true := by decide +kernel

theorem safe421 : Honest 16 gate421 := by
  refine make (q:=421) (d:=420) (image:=support421) (mask:=gate421.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row421_0 (by omega) hi
  · intro i hi
    exact column_part column421_0 (by omega) hi

def gate313 : Meter := ⟨313,156,0xf6fea89dc1bfb8eb3bd56fbd4a789e7c3bfffff⟩
def support313 : ℕ := 0x13d9f7ebbcef07772cfeb98d759f6bb1fe98e1e678dfffbe4fd18e27ba37db515d50f477e5fbbb7

theorem row313_0 : rowOK 16 313 support313 0 313=true := by decide +kernel
theorem column313_0 : columnOK 313 support313 gate313.mask 0 156=true := by decide +kernel

theorem safe313 : Honest 16 gate313 := by
  refine make (q:=313) (d:=156) (image:=support313) (mask:=gate313.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row313_0 (by omega) hi
  · intro i hi
    exact column_part column313_0 (by omega) hi

def gate463 : Meter := ⟨463,231,0x6bb423f3b67d97ba0b9eff33b7ec3e9cfbdebeb35ed03fbefbee85ffff⟩
def support463 : ℕ := 0xe995ffbfeb7e6f9bbbfddfc95c67e46d2cb3c6fea3f527f3fd5f417b960e78fa5fbdcaf6e8eceef6cc5b9f8fc95a653aa7fda6ba755ff79bfdf

theorem row463_0 : rowOK 16 463 support463 0 463=true := by decide +kernel
theorem column463_0 : columnOK 463 support463 gate463.mask 0 231=true := by decide +kernel

theorem safe463 : Honest 16 gate463 := by
  refine make (q:=463) (d:=231) (image:=support463) (mask:=gate463.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row463_0 (by omega) hi
  · intro i hi
    exact column_part column463_0 (by omega) hi

def gate521 : Meter := ⟨521,260,0xc573afa97fedfe6a1c91af8db2caa1acb67bee7688b9f4f93f5cef6d519bfffff⟩
def support521 : ℕ := 0xddfebfb3f41f167cff144fa76c7ea52e9bdb8b0b9e4fffd9725b6ff574f61f21f930d5828bddfbffdf1dbf2e55c648eedfcab2b239d7ffdca9e6b5f7edfeff8f1f

theorem row521_0 : rowOK 16 521 support521 0 521=true := by decide +kernel
theorem column521_0 : columnOK 521 support521 gate521.mask 0 260=true := by decide +kernel

theorem safe521 : Honest 16 gate521 := by
  refine make (q:=521) (d:=260) (image:=support521) (mask:=gate521.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row521_0 (by omega) hi
  · intro i hi
    exact column_part column521_0 (by omega) hi

def gate281 : Meter := ⟨281,70,0x3edf3b8dfb5779ffff⟩
def support281 : ℕ := 0x1ae527deef0dfe3ddbed4afe7e7f7bf1abfa6fb3da5d18f37efc165bb33cf99ef37c37e

theorem row281_0 : rowOK 16 281 support281 0 281=true := by decide +kernel
theorem column281_0 : columnOK 281 support281 gate281.mask 0 70=true := by decide +kernel

theorem safe281 : Honest 16 gate281 := by
  refine make (q:=281) (d:=70) (image:=support281) (mask:=gate281.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row281_0 (by omega) hi
  · intro i hi
    exact column_part column281_0 (by omega) hi

def gate433 : Meter := ⟨433,72,0x1b3f0f1bbbedd3ffff⟩
def support433 : ℕ := 0x18abffbf7cc4f57e59fb9eb714a93976fbfb13ec7ed9997fcfdfbbd99c8cfa5a7ebb1eb6a5cdd1bdc2cbb9dbb83712f79be6f9aadfbb7

theorem row433_0 : rowOK 16 433 support433 0 433=true := by decide +kernel
theorem column433_0 : columnOK 433 support433 gate433.mask 0 72=true := by decide +kernel

theorem safe433 : Honest 16 gate433 := by
  refine make (q:=433) (d:=72) (image:=support433) (mask:=gate433.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row433_0 (by omega) hi
  · intro i hi
    exact column_part column433_0 (by omega) hi

def gate547 : Meter := ⟨547,546,0x3e77bc26878f7bf7209de2ec33db7f5aedfef5dd64ee7a53841b5b7fbf1bd607c2e6cbfb453674473ab7571fdc73ff8d67dfd0a9c7db44abe8bc1df95ff7af7b7eff7ffff⟩
def support547 : ℕ := 0x3a5ffb3f9db23cf64e832e7ccabd5dad5f587a49d732278ffafff5a73b3b3af9fff5d4b9f9d6bafae2bfdda125a7fba27747fa7fda0bdb49be57aaeefd4cbf60d79fb97fe

theorem row547_0 : rowOK 16 547 support547 0 547=true := by decide +kernel
theorem column547_0 : columnOK 547 support547 gate547.mask 0 546=true := by decide +kernel

theorem safe547 : Honest 16 gate547 := by
  refine make (q:=547) (d:=546) (image:=support547) (mask:=gate547.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row547_0 (by omega) hi
  · intro i hi
    exact column_part column547_0 (by omega) hi

def gate673 : Meter := ⟨673,48,0xe85d266dffff⟩
def support673 : ℕ := 0xbd1d3796c02fc3fc3cf1afbebbf50a1cdfbf3cf3bfdbfb177bfbe1f5ee7b57baf3ef3edfeafe61bdfa1663175de4cf787da462f9cbd6577f6334be7f7ff6f580fba6f46fddf25bf8325eb22f0ebb6aabff3df79e

theorem row673_0 : rowOK 16 673 support673 0 673=true := by decide +kernel
theorem column673_0 : columnOK 673 support673 gate673.mask 0 48=true := by decide +kernel

theorem safe673 : Honest 16 gate673 := by
  refine make (q:=673) (d:=48) (image:=support673) (mask:=gate673.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row673_0 (by omega) hi
  · intro i hi
    exact column_part column673_0 (by omega) hi

def gate661 : Meter := ⟨661,660,0xcbefde346b76fe5c9f63c0eda76afc13340be37cbdbbf675d8eca27663a6fef1c9afbb4f5bedf9394eccaf35b573fcdba5ad1f0313c7d677f79afcfaeb87dc6f7da75b23785639db77f2fcbd7d39f5d75ffff⟩
def support661 : ℕ := 0x1d342e0bbd5ef7570d67be93228b62ca94bf3bfdf778fb1ad27d3e27b07ff3ae7767185bd75a57fffe59fbabf5ac5b4fd6cffffafe8cef6b5d7e0aa3ad3b88bf45b9df6110eebabd4e6d6f77eec3fb7a7def5f

theorem row661_0 : rowOK 16 661 support661 0 661=true := by decide +kernel
theorem column661_0 : columnOK 661 support661 gate661.mask 0 660=true := by decide +kernel

theorem safe661 : Honest 16 gate661 := by
  refine make (q:=661) (d:=660) (image:=support661) (mask:=gate661.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row661_0 (by omega) hi
  · intro i hi
    exact column_part column661_0 (by omega) hi

def gate859 : Meter := ⟨859,858,0x10af71fb8dcad837cfac2c1fb9b8ea75cf8f16fae1ecde593eff663b993fff3f3972cac2ac7ffbeaf6bfa659eaf7dac9fb7658df7b7753dab3bde7fe75c6ed6f45ceff817ea9effea268de9ff92fd6ff1de7d8fdaeaf9a8a677dee3045ef8ef029b6beffe1eebf152edffff⟩
def support859 : ℕ := 0x7787e5c4f6bf9e22344ffaedaffdc63795fbaff88ffdbf8ff9fd3ce5ce5e2b2cf2f71675febdcea6daa6f77e6dbf964ffef6dfbcd0dbdfbdf0a6f7add75b4de456effae9efedc806688ae3554478b595ae83daefb6e7d38f96e98f7de18bd7cef1fb3eddf5c79ef73ef4f37

theorem row859_0 : rowOK 16 859 support859 0 859=true := by decide +kernel
theorem column859_0 : columnOK 859 support859 gate859.mask 0 858=true := by decide +kernel

theorem safe859 : Honest 16 gate859 := by
  refine make (q:=859) (d:=858) (image:=support859) (mask:=gate859.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row859_0 (by omega) hi
  · intro i hi
    exact column_part column859_0 (by omega) hi

def gate1009 : Meter := ⟨1009,504,0x2aeff4eceeede7f6e296f9ecd2bfcb5d5be7b3a633eddf7affdb1cfefd4e3f2ff3afbd9a28c89df682ed7e34d8e5e3f5c76ff276d6488ffb53effdb78bffff⟩
def support1009 : ℕ := 0xc9ebe0d7b0ab758bae08f9b8c5abdacb7f68823d235fe7afd3ffa69f875f27defdd6d81fe273bf7fa317bda3b326edaf9b5e71e5dea56ae66e6bfb3bbfdf7dbf797f96a5ef707e5f452fbcdd0eabbffce855e17b1fef461ebd5bf766d8459bcb85bc778b8d3fad25d7df7fb75edb557fb5e982c3fe8d98a5fcad7ff3ff9e

theorem row1009_0 : rowOK 16 1009 support1009 0 1009=true := by decide +kernel
theorem column1009_0 : columnOK 1009 support1009 gate1009.mask 0 504=true := by decide +kernel

theorem safe1009 : Honest 16 gate1009 := by
  refine make (q:=1009) (d:=504) (image:=support1009) (mask:=gate1009.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row1009_0 (by omega) hi
  · intro i hi
    exact column_part column1009_0 (by omega) hi

def gate881 : Meter := ⟨881,55,0x3cdfaff8e1ffff⟩
def support881 : ℕ := 0x1fdf70bf7cdf56c64500b3595bf4f0fddfd0817d6fd7ffaf32fa5fafb21345979d6ddbdfe9ebaf95effcae8b477f9d75cbd55e698c1b7ad0fb26d77d9a7c65c7f5d38bbe714d29d6c3a7fedf179c3f767bf9d6b1f9ed8daefbbec89f3b2efedea6f675dfbb5f9dacff577a6312b3f

theorem row881_0 : rowOK 16 881 support881 0 881=true := by decide +kernel
theorem column881_0 : columnOK 881 support881 gate881.mask 0 55=true := by decide +kernel

theorem safe881 : Honest 16 gate881 := by
  refine make (q:=881) (d:=55) (image:=support881) (mask:=gate881.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row881_0 (by omega) hi
  · intro i hi
    exact column_part column881_0 (by omega) hi


end Window.Exponents
