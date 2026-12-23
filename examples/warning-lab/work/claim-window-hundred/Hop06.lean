import Hop05

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink107 : ℕ := 0x5a21ef731f7f17eecd9feb9ef37
def card107 : Panel := ⟨107,106,ink107⟩
theorem slab107_0 : block 15 107 (2^210) ink107 0 107=true := by decide +kernel

theorem safe107 : Sound 16 card107 := by
  have room : (107:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 107 by norm_num, show 16<107 by decide,
    show 2^106 ≡ 1 [MOD 107] by decide +kernel, ?_⟩
  intro x hx
  change x < 107 at hx
  exact read_block slab107_0 room (by omega) hx hx

def ink743 : ℕ := 0x71cc737f4f775bcfe36ffa2d95535ee632fcf5ffb5e6af5e05effe6ce7af7bbd065d3653cfbaffbc7cbae23dd6b137d78cff0475efe208ef2ee6fa5ddfffc6633fd369a6d1fb42be0bc1f2fc575dbaf3e856f3dfff6681a36dbafbe3ff
def card743 : Panel := ⟨743,371,ink743⟩
theorem slab743_0 : block 15 743 (2^210) ink743 0 743=true := by decide +kernel

theorem safe743 : Sound 16 card743 := by
  have room : (743:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 743 by norm_num, show 16<743 by decide,
    show 2^371 ≡ 1 [MOD 743] by decide +kernel, ?_⟩
  intro x hx
  change x < 743 at hx
  exact read_block slab743_0 room (by omega) hx hx

def ink1061 : ℕ := 0x75bfd2283fba65fb5d9f8bc6d6f3faffef063d961bfb93424743f63bcb77d87cd7bfc28db71f7acfbcfa50fcf7fa3c1179fbefd4c6f7ef9f0d77d50bcd59d3fb9efd2ae85b217f15bdffeb93b9fdbfdecefdcd9c05fffbaa57cf6c5fdb592eb3b5f7cf8ed7acdd4fc7ffd8113c4faada8e37591f778d56cfc6adf5dd5b58306e3679ffff7
def card1061 : Panel := ⟨1061,1060,ink1061⟩
theorem slab1061_0 : block 15 1061 (2^210) ink1061 0 1061=true := by decide +kernel

theorem safe1061 : Sound 16 card1061 := by
  have room : (1061:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1061 by norm_num, show 16<1061 by decide,
    show 2^1060 ≡ 1 [MOD 1061] by decide +kernel, ?_⟩
  intro x hx
  change x < 1061 at hx
  exact read_block slab1061_0 room (by omega) hx hx

def ink1697 : ℕ := 0x79d6c4385fd7920253f58ffb3721eca72f5e0beef6974ed3785bd6e3f8fc8b7f19b53b99fdde2e9bb5eb8feffed39afe8e771fb62fcf65cb3ffa0fd5fbf357faceb18f39f9d67a6d3bf04febba9f7bfdafb98f836d7d6da37bf52de7fae4e7deb6f40cfff7fcd301f67e957fcad7f6b17a9bf9fff57573b13fdf6f51d3e349193ffff47d3086da360c7f6bbe7f87ab5bb02d2db728fdec8ca9b5f6660f4bf77eefef1a1adc7a1c62bcf4b3f5eb969dbbe4d8fed179a38f1f3a1e6f73dac3f5d19ae7ae91dce7dc4f8e97b7edfbfc0c55f57fdbf7
def card1697 : Panel := ⟨1697,848,ink1697⟩
theorem slab1697_0 : block 15 1697 (2^210) ink1697 0 1697=true := by decide +kernel

theorem safe1697 : Sound 16 card1697 := by
  have room : (1697:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1697 by norm_num, show 16<1697 by decide,
    show 2^848 ≡ 1 [MOD 1697] by decide +kernel, ?_⟩
  intro x hx
  change x < 1697 at hx
  exact read_block slab1697_0 room (by omega) hx hx

def ink2333 : ℕ := 0x15a9d2a6a6a72eefbf36afc855b92b4fae6ffaddddff37599ccfdcccb5aeb9f3ce6fd8f1a23372fd23f8f69e5a760d644de657b9ee8fc471dffd1dd163fbbbf63def3c6d3ceb3afeddddf0bbd1315d75ad7394754cd8ac99f82fe05f53a7fe5f1a8aecf3da9fed7ef796d576d7bbc49fd1fde1f53ccbb4f7fdbcf667d0fffdbeaffe6fbbcdbf37b36db8bd3b8458ff6e3d2b7e5fcf31e7fb8b8ae39acdd9f1bff394c30fe3ccaa77cd80b3b1737c84c60cfb7f01b997fd3be33b766abdff5a7cd7579ee2e5acf8e8782b79eb713e448b2ba2f75f7f7b1ffe6ef7b9f6e7fa77e3ffa5f1f9bee8877efbe3dfd7b4ee86dedf8aa9b967e3537f7615edefbf5dd765bde7b5dffdfb0eaef757b9f753e7fc8df7c73ef365655fbdfc2f7da1d4e2d08f9e35f3df
def card2333 : Panel := ⟨2333,2332,ink2333⟩
theorem slab2333_0 : block 15 2333 (2^210) ink2333 0 2333=true := by decide +kernel

theorem safe2333 : Sound 16 card2333 := by
  have room : (2333:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2333 by norm_num, show 16<2333 by decide,
    show 2^2332 ≡ 1 [MOD 2333] by decide +kernel, ?_⟩
  intro x hx
  change x < 2333 at hx
  exact read_block slab2333_0 room (by omega) hx hx

def ink2969 : ℕ := 0x1b3e4fecd3e04cefeab76daf75ba4e5cc54f717cd7bfda7b5666f4b37a7f778ecf6b0307dc3caf2dffa641a3b152bdc5ededb7b8affc33f3f3e6faff67b4084b55979b8e5bbdbfdeebd4626bef777b4fc64e4bdb2eb71977ffb7b299e7fed7fd3b3f57667eff6ecf3c7de1f19e58c2ecee636e573efa795309cb7b16f98f1f7deac5f52af0bcae78b46fafa3f7eaaec3bed7c8b7c59df992f7cfbdfbafa3b15c351ddffda53d1bfb947afcaff5ebbffb6b6d1f82d75b26fefdb95877dd50bf2a6ad7fbcf4720d55fc3cf6d54615bbbeee3169fdddd3fd7e781ec7b01bd8dd295b9f7cc9ebe79fb69ebdd9af55ef5c8eff1f3fb724fb7429d9f527ff6fda7ef91b655076d7bcd4cbe9bfbf51c7b7375adb0d33f25fe9c5c644e3faaef9dff8f7fe9ffbcf7ddf76f467af7f34afdbdbd1ad56b30b7ddede5fdbb5fdf2322a7f86f4baa2cdf9b939ccde6e8ff86ccff7e413d2bb7df3f59d133d8b5ffd6cff32322ce952b5f39defabd96ffdfd1440ab89d175bfb6
def card2969 : Panel := ⟨2969,371,ink2969⟩
theorem slab2969_0 : block 15 2969 (2^210) ink2969 0 2969=true := by decide +kernel

theorem safe2969 : Sound 16 card2969 := by
  have room : (2969:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2969 by norm_num, show 16<2969 by decide,
    show 2^371 ≡ 1 [MOD 2969] by decide +kernel, ?_⟩
  intro x hx
  change x < 2969 at hx
  exact read_block slab2969_0 room (by omega) hx hx

def ink3499 : ℕ := 0x3eee13f4e3f6d5cb7724fffe5d9fc34bedfccf1268fefbf13ded37d6171b467addc0b28fd51d3c71f875a007316547b2cddd76b7739a92d399ef7749ef61affe7fd5b53fbe1b5dbdf3bcefc5712e9bedebfb4ff37bb17ed6a506f53beeeff7eb1f943fb98afeb1cf9ef67df96e2f03f8de783431c7c2fa5ef67db267fbb1cdc7df385e5d3c2f7d95075e5ffbe6ea2ae5f937b6f9d8dfa6b1fd63767db143b5ff5dd6fb9ee9a556bf6b3dc798f572ec9bc77f47ffeb7bafdc8ffc84ec0fb1ef9def6e5afd751de7ebe84f9ee0d169d1ddffbcbc7e18d2b5fcf626fe4ed3770eb7af3c87b063ecdf9f7f7df5fbb8cdf615caba371a1e39922e5dee7fa8f5d35746ecdb577ffa7d537774474c57cefadb54fd4f30aeebdfe2b0417fb974fb6dfa33fe8cb427e56369507d6f6f7d61d73f7be7d32aed69fbf7b317fbf55bd1fde5f7bd7d3ef5b7d972f07cf9ffe7c5e7b96c5bfa5d9df4cf137d277d95bb379dfcdf7b7cae253f797bdc7b3fbbf81bf3acdc585b4e7a7cf3c6da154f69fa87e55fdffe3b0f7696abb9f7fd5e579ee3a77f80e7c5b3e8fb9fdbcf457e77b7bbcf56cc227f7a76e25671cf73f56eb8d7d77a09b1b9bffabbf
def card3499 : Panel := ⟨3499,3498,ink3499⟩
theorem slab3499_0 : block 15 3499 (2^210) ink3499 0 3499=true := by decide +kernel

theorem safe3499 : Sound 16 card3499 := by
  have room : (3499:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3499 by norm_num, show 16<3499 by decide,
    show 2^3498 ≡ 1 [MOD 3499] by decide +kernel, ?_⟩
  intro x hx
  change x < 3499 at hx
  exact read_block slab3499_0 room (by omega) hx hx

def ink4877 : ℕ := 0x17d6c19fd877bf7993e00e7ed72e1c3f8e9c919e0bbf27ef5e66ff302791777dce39bcfa1bf3d07cf4e6ef2ea8944d73657ffdf008f7f95cddf1dedeee3f1ff26bfcf67e5a46ac4fb17dce9e6c172957b5dfac6efbb7c53f64e1f156cc7c53f0777f78ffdae37277bbab96cfb3dbfa53f6eaa3527b7dd89108ef68ebedbeefffaf5eea444f7fdffcfefd4fa6b5f7d5dd5e6b37f073c1da8c53fc1d61dfe77d54e686dedcac4f7dd523457c4fec731f1f3fb7d5eff2f04bbcb8134cdcf59469e6ebf43ffe998b7ff33ad073f3167ad4f1486efdf3a4676c6d2d2df7b59eb9c84bae3feefbaeff0ff1f6a0ff7beab36d7e9d7a7e8d593d96273fdafe55737f0b16e6dfb6386759dffbbcbf77bf57ffd0e5eeaa2176f36eeeb75dfe16191bccdae6af48e7935e6b33ebb379aef79dfbfc74779971fbceef45aace66bdc7eee6d7ed7ebf06b2ef76d7fd575033f3e7ff35bfbd5cef7db7211db1fd9df3fd64cb4cfa73a3fdde2cb5dd615b6787f997fcfbfa7fffa82bf3a74c7ff6ee7ea31c4f68df95bb567b027b7bc6f41ce3875df7637ddfcf3fdf96f7e552ad1af5eae65776be3fe73aa17396ffdf3eff4bf2d3cc7d5beaf5cff63eb710dcb45058f2e37db1dbaadafffcf7ad1e3c631ee7f7ecbc6d9b9f6eb72f34bbbf1d0647f27bb0dd9fb31f3b034edf5679797f9ffb722b6698d34b0dafd66e88f30d54ff7bfae7dbdebb6ff5e0eabfd8b9bfa9d2fb79f67cd6352ddd72235fadfbce0edf3ff1bd7e29dfeecf0fbdf60ddb7ed2d0e5e3fbec3c1e1f67f192bbc8ef63af75d2eebe8393cb31d37afcd97afff9d0fa6efe26ed3db373678c618bf7ff3fdfc3df7ba7fdbdbb7f1e
def card4877 : Panel := ⟨4877,4876,ink4877⟩
theorem slab4877_0 : block 15 4877 (2^210) ink4877 0 4096=true := by decide +kernel
theorem slab4877_4096 : block 15 4877 (2^210) ink4877 4096 781=true := by decide +kernel

theorem safe4877 : Sound 16 card4877 := by
  have room : (4877:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4877 by norm_num, show 16<4877 by decide,
    show 2^4876 ≡ 1 [MOD 4877] by decide +kernel, ?_⟩
  intro x hx
  change x < 4877 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4877_0 room (by omega) at0 hx
  exact read_block slab4877_4096 room (by omega) hx hx

def ink7951 : ℕ := 0x7eb796c4f7dbd8c5377b9ffe8dfe7cd84bfbb07b3f76d7ff497f5abfe2fe7e74fff6d638d71f892abfeff433b93739ffad97ffdf9ef9f9a78729653effa3bc64e894d9a4b9b0acfe7b8758ebc01f77f3fdb6e5e77ddb7ff3b3f7d7ff35f4aeffe084b1879a63efdedffce7041a72ff83bfdbefebec7ecffad78841a1617fd3c14f3ce8a5475aabd3b38f39ae74806f94fb7b23d7ff5fdeb2cdfc3fe7eb71fe6eee7ce6ebedfab7375f1dde49a14cdb5f8e95bdb83e1f869da01ffbf77faaff9fb554fe5fcee5b9c9dd7fbb2d1bf24b8eee715bfb6d6e74d6acfa3b7ef59968f559fd3ae827dbba5792b361df7b83a6f17a7f3fd19df87a277be2ef98794da76dfa3bbdb21a757eebff56eaaf6ca1a381bbf2d2f727ea679a622effd9db9176efbde3f69d97e78be0f1e4dca6067ff1f1d1f95d2fffac991055e67e1e6de87c893e0f97ffdcf3f89fc5d16b35ff3bc519dcd325b4bfbdc5df2a81d27ff74ac7bfbfc9b55b552fd4eebdbb5fdecbbe9955a5c729bd7b5afdfebdeb98cb9a1bb03d119e1da37f65a996cdc5bec0b569c4c97be9cbdd3da9aa5db8f7ffc7da9c0f7b6d11f863f758f8c5fbad1297c7ac9466d6c22e975d782d63dccfabd8967f4cb4ffb6fffbd1b2fc7d457dcecd1a3f56c6f5f5d63fdaf999dc53cdb6976e538b79bb77dd67fa8df7f96ec7cc296e2ddbafa11c7e7ef7dde4bfc5bacdd536f9ffeeb0e34afc7edd54cfc54fdfd515f6e8bcc38dfc838d2f74f78aea2b6bdedd9b9dfedfdfd847bb9577776956dfbeceefb8bfdbaa27b3ea29bd7dda73edbe6fcde67b9baea4db8bbf3a92c98ace7b7bcade4cf77f4f1c7bb4fc9de8fa35d7dee1fcdef7e8f09e7339e0cf7b957b675e77fed7ff56e16859e5cb5ca8fa6b28ef335bffe278c37b2a75fd698a9effd7dafa141bff67fe1cf5ff5ee8fbfe7df5d9224258f8af6edde5d7f3dc797a7f92d1169a5d1dbdcd2fb30addf3ef83f7373f2dee75eeddd3cecd90fbf7b5345565bfc7bfb385f5c7f7b94efcbdda5fda4ed9d357efcf2f7fabfbd9c978adf6b74ff5fcbd578b67f3bd4ffb3f3fec3ad7736983b6cdd6e3fdbffdba3e1dfe3ffdbd7f1e6dff5e7936e013adee779cc6e2bf7b2597fb5efdde58489f7adcda4ad0d7ef9dd73e7fdd7dbd27757adf3f33fef1e2beffbf6bbcd512ff7fae5774658fc9dab2f085865a6721fd67c5bcf573fc7de0cf48fffb56f7fbdeab1aaed6512754af4dacbf37ff1dea9f18bbf335d2edb1f54997e40df16ffbffda5dde9f7ad0f7ff74bd6ff1ddf757fefd9bd870dc5d57aeaffb3f3bc9fddb5cf187fa2f8323b20daf9d7d6c37506ddee48fafb456d8d63f3fed167993c7ee1f7e5bfbefe16e4f373ff964fd8f23dc76b8fb359bde39bbdbaab7fb3f
def card7951 : Panel := ⟨7951,3975,ink7951⟩
theorem slab7951_0 : block 15 7951 (2^210) ink7951 0 4096=true := by decide +kernel
theorem slab7951_4096 : block 15 7951 (2^210) ink7951 4096 3855=true := by decide +kernel

theorem safe7951 : Sound 16 card7951 := by
  have room : (7951:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 7951 by norm_num, show 16<7951 by decide,
    show 2^3975 ≡ 1 [MOD 7951] by decide +kernel, ?_⟩
  intro x hx
  change x < 7951 at hx
  by_cases at0 : x < 4096
  · exact read_block slab7951_0 room (by omega) at0 hx
  exact read_block slab7951_4096 room (by omega) hx hx

def ink9011 : ℕ := 0x509f312fcbdbaebeff9dc224090db76c2fe149903cd23a8f9e6adee3db7d8195f73fe7f79dfc3fefbf7b27239ddefcf97fd6efa91d96b6cce684dfdbffd7fcfebf41ba0b5f938fcf1af97fd7cf31f69696c2ff27cf45ea82bbaffd685fc733ffb7f5cad7fd7b9bbd31bbbaa7e7d4ddbca2568f0d5bfb36bdfdb913ecfe3c9fbf1cdd9179bdbb6953a772bfc4c8668ba2dfbf6bfc6f3adff8d7086dda77deebbafea7b5e229fdbebe3b97fba7f9f7ef54ccaf4dbbf0b92f6376d4e5acb5fa8fb32a2fc17feb2cbe1c853fdf15baaf7439a43ff1888bc587cbe8db4f9cb9ea86f9dfe5d11fdbef647cdff2b55b2d67694d9f977fe7af479bfd02dfdb3fdbfbade79b2bf7a3db17f6f8ce1d2dd7aeded7f6e15d51d919d81ee6ffff5ccdb5a5f7eb7af31af96c7f4bff0cb77f43c189a5f7397fe9edb1eef8bca6f8ff6f7d1cf3ee5df7faf5f6f3daabbceb9d33ccbe4eeef54f99b51dfd1b47becb9de7d6f67a77ce65faffa3ffef6dd3ff39038c7dfd41fbbbbd5bef5d49f5c9597f7aebe57b41fbf4cf7f6c3b55e83f13b4d9bdb55fb3716e5c635c92d2160fdb3fc5c7d68dd758fef2df4e9a7bc1e9d8df91357367cb3617f9f2688df7f32eff6f5fed176fe66ebfabb46e42f9bfc5702cdb7dbdd1b3d6ee554fd7ebaefd77b79ed3a3c29ff95bc6e9de8be7ee7bfb9b15f33f9cdec9837a7cff545fbeff68e3f30f2e5f53f77f9ffbc7a5af7df55f5defcd9cf0b71cb7793e7bb7678dc95f73f3e9139f7d328db846b75f70b0bff4ebfbf1cc9ef87fbefcd3f757dac466977ebdeff876fe27f933bb97efeebf3bc6fc2ffba23cd9db798fca5ee9f6aff3a9d5ffef85befffecc07f5fa703f7e85824fb7fbe6f67131433aed676edfcef517d4d6b6eae774455666fe7e6fabbaf8ebe53f56b56eb79bf5fffec2857d449af5366e9b99fffaebe2f6d5cd375dfdffe7fb10faf78d96c69fda3a455fff37070d4b72cdcff8a7be68de5c36ba1973cfdb5fafd5feeebca5737bca9dddbf77ccf1f4ec29ea261f2b9783fcf3dffeffb75faf034e7effe767bdf13b427765beb7735aa2cbfe232edbe7bde3d1c3ec8da34f56f1dfb6dfe93d3feeff51b244febf9f92e2938fe733f94c96a41b63d732b77ae3fbbfdbd5f7b9e4cf7debcbda5b5a774cfb935d0fb7aaf76b07e6a4531eb68aa5966fddf7c6b3e7ba535f4350f1ab31875ed7eee2d57b0d79db46c51f16cbdbdef73cfb3d5b8b79fecffffd529bff6d0cbf7bbeef47f76cb7bbf9eecff9f09f74f798ef11defd59bfda407f3f67efcd7b1bce2bea7e675fcefffeebf3f2ed1dbb5dfb6b36df2abb4df746f798717fcc2aa69ff676143bcd75ae4ffebe77bf2efedcf8fa7ca8fd1d4597311cf74adf35f767f5a124bf7bf3d6ef3d5f0b152aebe7c27c75bdeffffaeb41de20e9756b3e5cd9ddc96c3d62e1bff77fb7fefffb3c1d3b55f005ce47dbfa5eff776a79de308d755506253bb5aeeef3dd47ca90dbb5f6b6edeeef2efd7f4f9a777df3f475abfdecbaaf535e7b7b8fa93f77ef357c83575154b92ea1aff1adffa2ffbf78aa6e4f7417fb3df3eff4d5d9c0ddf37
def card9011 : Panel := ⟨9011,9010,ink9011⟩
theorem slab9011_0 : block 15 9011 (2^210) ink9011 0 4096=true := by decide +kernel
theorem slab9011_4096 : block 15 9011 (2^210) ink9011 4096 4096=true := by decide +kernel
theorem slab9011_8192 : block 15 9011 (2^210) ink9011 8192 819=true := by decide +kernel

theorem safe9011 : Sound 16 card9011 := by
  have room : (9011:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 9011 by norm_num, show 16<9011 by decide,
    show 2^9010 ≡ 1 [MOD 9011] by decide +kernel, ?_⟩
  intro x hx
  change x < 9011 at hx
  by_cases at0 : x < 4096
  · exact read_block slab9011_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab9011_4096 room (by omega) at4096 hx
  exact read_block slab9011_8192 room (by omega) hx hx

def group6 := [card9011,card7951,card4877,card3499,card2969,card2333,card1697,card1061,card743,card107]

theorem set6 : legal 16 group6 := (include_one safe9011 (include_one safe7951 (include_one safe4877 (include_one safe3499 (include_one safe2969 (include_one safe2333 (include_one safe1697 (include_one safe1061 (include_one safe743 (include_one safe107 (empty _)))))))))))

theorem paid6 : rejects group6 3099044504245996706400 53 initial=true := by decide +kernel
theorem hop6 (before : Tight 3099044504245996706400) : Tight 164249358725037825439200 :=
  carry before (d:=53) (by decide) (by decide) set6 (by decide) (by decide +kernel) paid6

end Window.Hundred
