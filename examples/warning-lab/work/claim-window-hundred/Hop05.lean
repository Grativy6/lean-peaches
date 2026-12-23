import Hop04

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink491 : ℕ := 0x28ed93b6cb5dafb7bef3d35bbfeb6348d77ff35edbbaf968d787feff48965f3a3e1b9fa9f6373a6651aa15fb387ab776073beb2fedba115df771d3baf77
def card491 : Panel := ⟨491,490,ink491⟩
theorem slab491_0 : block 15 491 (2^210) ink491 0 491=true := by decide +kernel

theorem safe491 : Sound 16 card491 := by
  have room : (491:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 491 by norm_num, show 16<491 by decide,
    show 2^490 ≡ 1 [MOD 491] by decide +kernel, ?_⟩
  intro x hx
  change x < 491 at hx
  exact read_block slab491_0 room (by omega) hx hx

def ink883 : ℕ := 0x7eac36f3bfa746fccc77ebfab4d3ba9e4e4fae73c314b6f97676566d2e73b5ef9481566a5ff5f3b1b3a71c81bed7f2276fd2e44b6f5f4caae0c797a65ff7f79b80f33bce9fb53d529ccbc176d9dbdefff2fcebb8562ff25cfdf0747eda3d779ef64bf7ad3fefd562dfffdc9819bd7
def card883 : Panel := ⟨883,882,ink883⟩
theorem slab883_0 : block 15 883 (2^210) ink883 0 883=true := by decide +kernel

theorem safe883 : Sound 16 card883 := by
  have room : (883:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 883 by norm_num, show 16<883 by decide,
    show 2^882 ≡ 1 [MOD 883] by decide +kernel, ?_⟩
  intro x hx
  change x < 883 at hx
  exact read_block slab883_0 room (by omega) hx hx

def ink1471 : ℕ := 0x7e47b9279e373ead3f9d3b4db259abc55cc70efb26dd5bcff45f7c331fefcb7d5d73db7f0ff20d54bcd26457b7adddfef7bdc9bf75e73f9dffda0ffcfebe8c95ed62f7367ddea7ef5e56e4acc77e47f3f3eed347de7bf5feef9a10bd9a0cabc1ff7df9fed7f2b77c9786f7fbafe11f2b3fefb57bf776a7cb2ab7a9749241be21d5d77cf6c7cfff566b3173f775ebf6db7cf67ee59c7dfb77be877cc77b45ca17fdfd5193fdec6bfbfede7e9e3357fd3f92fe350fbb3f5ffe
def card1471 : Panel := ⟨1471,245,ink1471⟩
theorem slab1471_0 : block 15 1471 (2^210) ink1471 0 1471=true := by decide +kernel

theorem safe1471 : Sound 16 card1471 := by
  have room : (1471:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1471 by norm_num, show 16<1471 by decide,
    show 2^245 ≡ 1 [MOD 1471] by decide +kernel, ?_⟩
  intro x hx
  change x < 1471 at hx
  exact read_block slab1471_0 room (by omega) hx hx

def ink2647 : ℕ := 0x6ff1ac7e77ef1bd91c5faf4df797e82ab1225d53dc63db30f84fcf9ffed56abceceb72feb3dfff6b15ef6e83e9efbfe713ec087dcfdfa093edc7ccef230cae4e12eef1de53e7b1b6236e39bcf57fec3f2e12f7d71df169f377dc4ffd7a6ffba96d7ce52dceb59eb793f48ffea9f75fa3bdd7abde995a7cfa35cfb81a656f5613fbee77a7d89afcea06b65e7ffa7979ffed9f997f7beaacff9ef17df1ab6c137d7276c577cb56a27f7dd83eff3febefb1fead153b6587b1fae55d1b6ef9f2bd76ee1f1f34ed252fb25df9672dfffffa2d71d7ab1da74b82df7d2df33d225afe36bcd5b5efc9db1dbf7b47b9dbfefdcb4fa4bfb5f1bfad4d79fae3f285743ff97d7dbe5e7b73df5b1fbcf77964f1b9f6bef3d377b9d11f0f692ed9f00e9436718db8c9be2d7e7b5dcff1dfebae7feba5fb3db6f2967eabee7f6f2d3d91ff16c697b3ddb379ddd55b69555bbf
def card2647 : Panel := ⟨2647,1323,ink2647⟩
theorem slab2647_0 : block 15 2647 (2^210) ink2647 0 2647=true := by decide +kernel

theorem safe2647 : Sound 16 card2647 := by
  have room : (2647:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2647 by norm_num, show 16<2647 by decide,
    show 2^1323 ≡ 1 [MOD 2647] by decide +kernel, ?_⟩
  intro x hx
  change x < 2647 at hx
  exact read_block slab2647_0 room (by omega) hx hx

def ink2843 : ℕ := 0x75f8fc0c37f983f5e7d9e7370d77a5cef6fb797fe13bf65a6c9de7cbef23dd9514a9491f5e8fe66ae77a5fa79ac3d5e9fab73cfffb5c1e54f354f6e39b735ee2d3bea85a2ddd45998fd7ac33dd7599d7e6f17fffbbddbfdccffbbaa7a4ac3aa6402a7f3451ba5ffb73ec5ed49b7d6c96493c3e4b608b0ccca76fd124ff0ee566efbbb39a1ce9a347dfad9bbfcab1ecaff3cfa39ec8911d8bffdeaffedf99bfc377acbf9f5ec68f965eddfaa7f2d96b9fa3fbdab7d0bbaf87d7dac6f742f7be8a27f7dab8a7f16bf333effffbcadf1bdad6cfb17df6f86e3bb8db461f95aecf1ccd5bf9fd01ae6ef5eeff576ac9e7fdbe78f2bdd7bc2b1e4e8fbbfa0576dda3d3f325bfaff7aeef1fb6f6213fee6ffce4ffee0576f6416471bf7f59aff6b7f6f4fbffbad8f7f87fdd4dfdcb78efbf8fed7d79cdae8faf5f3c694d47f7eebf1635f9a7dd93abefff3ee7ce256d9714962f54efbcd8f4c48dd6bbb2af3a336aac76f7d7317
def card2843 : Panel := ⟨2843,2842,ink2843⟩
theorem slab2843_0 : block 15 2843 (2^210) ink2843 0 2843=true := by decide +kernel

theorem safe2843 : Sound 16 card2843 := by
  have room : (2843:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2843 by norm_num, show 16<2843 by decide,
    show 2^2842 ≡ 1 [MOD 2843] by decide +kernel, ?_⟩
  intro x hx
  change x < 2843 at hx
  exact read_block slab2843_0 room (by omega) hx hx

def ink3137 : ℕ := 0x198bc5dfe76ce2fe7cb5f2bdf45abff79c3b43b7dc61ff75f11ccc1b5e4bdcbf4ce4c6ffe10ccd0747edb7bd7f37c74cce7b47e2eb8778cfdad40157ee07d256997b7f83be1d788dddd34ef659e5bb24f07277a53cc68b6fddf9fa74889f49dd7e723777df51af7f3ead77bb63b463b57671a37bf9fffef9cdd33f797a717ff56f48a2043bbcebbf598fcef1f6eb61f3d8ef23956dd436b6949be50b62d7ff787f2f9be9bfdeb1e0fa772ff73dfef2f39bfda74a7fefbe576c7a9eb8cd5c2df907dbd5b7a35e3fe872ce3ff197f1c479fbb6adbcdf297c2ff7adbb4e5c4aed43ab1cd8bd7bbe5fdd57db8f67ae47bbfdbf75c7ea5951cb43fdfdbef8b8e5fd5fe5b9e0dcf76d6babbbcdd3ecf66f7b8f79bd31b4d97d7dbfb76effa1b771fdc5cc71cbb93d9c5ecfad5a9ffbf6c06bffa697f1549fb6eafed33a5f55dce16abbfb5b1b17fd7cea99f4f918f7fff7cfeb6596bdd575789d566ff441fd7acc97c7f67fabfed5dabe1b7f5eff717bd5db057492f75dfb7dc73a3f36d7af37d9aebc5b77dbdffacbfe3bf
def card3137 : Panel := ⟨3137,784,ink3137⟩
theorem slab3137_0 : block 15 3137 (2^210) ink3137 0 3137=true := by decide +kernel

theorem safe3137 : Sound 16 card3137 := by
  have room : (3137:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3137 by norm_num, show 16<3137 by decide,
    show 2^784 ≡ 1 [MOD 3137] by decide +kernel, ?_⟩
  intro x hx
  change x < 3137 at hx
  exact read_block slab3137_0 room (by omega) hx hx

def group5 := [card3137,card2843,card2647,card1471,card883,card491]

theorem set5 : legal 16 group5 := (include_one safe3137 (include_one safe2843 (include_one safe2647 (include_one safe1471 (include_one safe883 (include_one safe491 (empty _)))))))

theorem paid5 : rejects group5 442720643463713815200 7 initial=true := by decide +kernel
theorem hop5 (before : Tight 442720643463713815200) : Tight 3099044504245996706400 :=
  carry before (d:=7) (by decide) (by decide) set5 (by decide) (by decide +kernel) paid5

end Window.Hundred
