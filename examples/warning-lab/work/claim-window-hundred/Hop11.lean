import Hop10

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink853 : ℕ := 0x17ef4ef4ed5eb1362c1fe6c588aec9bb6afafc37b75d8ca5ee43576d55cddbdde6d323267ef7ff4cacefb98ef16bf8b7feefdedfd851f6fd78bf30d92fedec6a6fd6fe4ffebff4b55db0edcfaeb3cf20afd1e7ed23e9f7fdf7d9c9ebfe3bc3be7bc1ff75ef266574c7f7f7
def card853 : Panel := ⟨853,852,ink853⟩
theorem slab853_0 : block 15 853 (2^210) ink853 0 853=true := by decide +kernel

theorem safe853 : Sound 16 card853 := by
  have room : (853:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 853 by norm_num, show 16<853 by decide,
    show 2^852 ≡ 1 [MOD 853] by decide +kernel, ?_⟩
  intro x hx
  change x < 853 at hx
  exact read_block slab853_0 room (by omega) hx hx

def ink1279 : ℕ := 0x225dfd8dfccf276f3a5c6fc3d7a0bec3dffd97fe0f8317d9f0d3d4237bd3f7255d72bbffdfce77d27e9a5f1a97abf14e3b3e6762cff714ad60d5b6e30b9efbd7fd8bb22d7daecff1b36fa23d6faf7c2a4eba446ba5e5d526f9ee9d31def66cdbbbf0f85071fdd1785d3e4b07effeaf11cd6a55fd49ffb9dfb7be5b93dd7eea8de7ee5e285eeb9f646fde57f4c3e54befa9ef667b8fd3d475e1e3fcb568ebafff
def card1279 : Panel := ⟨1279,639,ink1279⟩
theorem slab1279_0 : block 15 1279 (2^210) ink1279 0 1279=true := by decide +kernel

theorem safe1279 : Sound 16 card1279 := by
  have room : (1279:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1279 by norm_num, show 16<1279 by decide,
    show 2^639 ≡ 1 [MOD 1279] by decide +kernel, ?_⟩
  intro x hx
  change x < 1279 at hx
  exact read_block slab1279_0 room (by omega) hx hx

def ink1847 : ℕ := 0x6a7417ca4b9bace7758adec9f3d5b3f63b3677536d54ff52fbad0b7dfabd7f36fea30bff5be3fe79dbffda8f26c9abf94d5a99b7edb70f7377cdbdc27c235fccc3edf38bdffdfdd3cbbff1f4bed95d3b19ccf77ffc35799a7fbb333f6ecff9679bfdb5b689f8d3af5efbcf4edc69bb47efe5ffbd8b1b9b0df7af6c3afa9af57327ef771f67f3ef2b237dd8b65285a7f7fe95b7e559ddf7ff7f92bf3eff79c4bbbd967f8d56fffbe9b386d331739e3ea6fd6bea987f2cf13d55e547e09e657dbffc5e003f33bbdd777ff3f96e65b69d6ee5efe2eff30ecdd597a3a6d2bfd4fdffc5b9fbf7f9f3b7
def card1847 : Panel := ⟨1847,923,ink1847⟩
theorem slab1847_0 : block 15 1847 (2^210) ink1847 0 1847=true := by decide +kernel

theorem safe1847 : Sound 16 card1847 := by
  have room : (1847:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1847 by norm_num, show 16<1847 by decide,
    show 2^923 ≡ 1 [MOD 1847] by decide +kernel, ?_⟩
  intro x hx
  change x < 1847 at hx
  exact read_block slab1847_0 room (by omega) hx hx

def ink2273 : ℕ := 0xfbbf3d72c74ce3c0af2fd467979dabf7b4dd5a49dc03acbabef9950feb2ffc9e59fb3f4f729eff26bdab79feaf56be36c783dc76ffabaf65fa6dafdf3fdf6bf0bfeff456feda9fe34f0f5f4d6fe4bea7efbffef13f5bfdb41efe67f77cb834eb5295ff0efbc1aff0d7e09f07446bd171fe6ffe64aff90dc7ff4fdef302d7738d7aceb83bbdfd5f3dcf1eff8b9ba322b779f4fdb7fdb5866aba457f67f3beee1e454b91febaad81ed2d2dbcf2ef5c87e79d7beb697b9ef1b3babfcb7cfdc76ff86dbaf7bbbfd83ddae8b9ff8beeafd37b9d8fce0daf1bdf3aed88e73b71ff636e366dd9f7f9f45fe3fc7e6a7fbfdd3cffb64031a9d9d7be6bb3ef1e3774f309166fbb3b23f6e3b6490965c545493c05865e0ee253555ff5bf973befbf
def card2273 : Panel := ⟨2273,568,ink2273⟩
theorem slab2273_0 : block 15 2273 (2^210) ink2273 0 2273=true := by decide +kernel

theorem safe2273 : Sound 16 card2273 := by
  have room : (2273:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2273 by norm_num, show 16<2273 by decide,
    show 2^568 ≡ 1 [MOD 2273] by decide +kernel, ?_⟩
  intro x hx
  change x < 2273 at hx
  exact read_block slab2273_0 room (by omega) hx hx

def ink2557 : ℕ := 0x1e6fbff0dfbbca9e25fdd9eb5b199ded36d87b9e9b4e7fe596e36a7f7ea6b8f260fe769b9fdbfc97d6bca2e4ff9dbdf50c7fdb72835d9f93614bf651c418ea9f8955dc71b4de8b9bee76f98838b7f7e7bb665d97f7c905f374ffebf4dbfe8c7dd6cedefd3dcd24e87bbe59ceefed3735957da85fe19bebedf375e539cbfecbbd7fe2c37c8595a9e57bb2bc677e7f9bbe18cb719bfd7ff75c769d3e40c50fd3feeddf9f37e4fe7ffecd56a9b28ee95ef7fa95b7ab3bdff6fd5cfb5fed57e759ef77bf96cff239dd5d85bb3edfc394718f3baefcca26085f9c9b29af7fe57ffc6fd25b777f6db354bb9e7fb7edbdcffcf71f8cff355de12e5c29c3ef6d0ff77f7ff6cfcd52bfae6af47d4baec5351fb6d2fbfff0dfe63bf3efae77bf9e77f97adbc7debd6bd82f7bf64394aedfb21faf855d2f51176e72aaa5561b970ffc7b7f57
def card2557 : Panel := ⟨2557,2556,ink2557⟩
theorem slab2557_0 : block 15 2557 (2^210) ink2557 0 2557=true := by decide +kernel

theorem safe2557 : Sound 16 card2557 := by
  have room : (2557:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2557 by norm_num, show 16<2557 by decide,
    show 2^2556 ≡ 1 [MOD 2557] by decide +kernel, ?_⟩
  intro x hx
  change x < 2557 at hx
  exact read_block slab2557_0 room (by omega) hx hx

def ink2699 : ℕ := 0x3c2bfb9d60abff966d9bb6b67d7dfb7b35a7fdcf4eeacbb705a4e2f7eed7af2dda6fc9f6a2bacfe762fe8f9e69f6ad8ebc1b15bdff5bb5e813d97dcdaef81c75efb941edf5de1c6bf9d79d46cd7ebdd7ff7d2effa0f6fd67cf94e9ed1b6fcdbe86875808f87cedf73f7f3efeb4bbf0721cfaafefbd794f7902b99bdfe7be6975ec33467fbf0a3765fe2c1d6f161faf83e465b79f388a0bb266cfbfebfb29bfa9ee5cbbb7fdab0eabdf3ed74aaa1ef39cfffb2ad3685edeb56c6f8c77efeadc5c75f71319195d1a2f6fc9fdc39eba6f676fb42ff3adab9943575753adb7739ee539203ea67b7e40ebcacba6753ffdb9c7e6fffefabfd252afbcef665bef7685b5365489dba7e3d7f99fd5226712bc66eb3cfc7e7db7cffbfefd9f84ada6333fcdf377e2e5bfef9e8c4eeb3adde9f6af86e77d6f79853c1f7eb95723ef66d373335dbdf889a2595efdfb5e9fb8b6f57f9f7df
def card2699 : Panel := ⟨2699,2698,ink2699⟩
theorem slab2699_0 : block 15 2699 (2^210) ink2699 0 2699=true := by decide +kernel

theorem safe2699 : Sound 16 card2699 := by
  have room : (2699:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2699 by norm_num, show 16<2699 by decide,
    show 2^2698 ≡ 1 [MOD 2699] by decide +kernel, ?_⟩
  intro x hx
  change x < 2699 at hx
  exact read_block slab2699_0 room (by omega) hx hx

def ink4261 : ℕ := 0x1acfffefd8ae7ca68d4ffbef97b76a763e7beeea45daeefcfeb7cfcdbbfdffcd5d9bacdfdc9fa2eb8fbfc53dbf7fc7d7f57c6a2b7d596d7fbf0ddf1be9c8eee5cbed8b4fff9edeeb5179e31ff6ad6ae6fb7b6767fbdd7537fff70ce72097b55f1dd2ba94ff3a167c3f6bffa575358abbfe5e935ff8aebe115e78f90fdeb678dfcec856ca3e7bfb3dd53f5d9ce953a1ae578ba7af21df63695fd656d66b7edde690ef5ee2bb7bbdd1f6e3a83eae6bb6623e3fe3eddc363ee43e7f7636bfcc87b5bdefabeebbff3f7fb5efeedf48f73fec33473cf967f7f032fcf04ffdf0e452efc017e7c3bc9562c9fcbfcc6a4ead591f7bf7dc419f3dae539765b451fd1fade2ff53ebd7c7bfe7bfaac3d8376eefa97678cb3fefe7b3fc35f9d9b703dff887fac5db7150f9d3bff7967dcba2e5f3cddffe9cdc70df7154f1b7f2cc4f5fa3dad31f51f57e91f53ec221ed6b9ad9f926ff8b5bbfd4ddde883e7d7b3fca6798ff0976cff3f98921f75f45bc6d31fd3e558f0b63bf3be8d091aa5faf1b75f25e6e31b8e7736fd2d9e73f7757dfbe5e538fe3363e61dab9b7c375374f72feeafabdafb777e97fbf24fd2d8bf32deff9d1f76b7f6a8f6317b430e8d8bb9c1ff54ffbc7f6d2ddcc6e6bab5f3eebcd39519bbf6beb67debe3532bffcc88dfbecebf775b5dc8ff3b91637f6acc297bf4b2ec6fe1fdacb89f73df5c17cd3f7f7fadf7737f686225f3d997ad32fc7bec30f694def22ddf589ab9f
def card4261 : Panel := ⟨4261,4260,ink4261⟩
theorem slab4261_0 : block 15 4261 (2^210) ink4261 0 4096=true := by decide +kernel
theorem slab4261_4096 : block 15 4261 (2^210) ink4261 4096 165=true := by decide +kernel

theorem safe4261 : Sound 16 card4261 := by
  have room : (4261:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4261 by norm_num, show 16<4261 by decide,
    show 2^4260 ≡ 1 [MOD 4261] by decide +kernel, ?_⟩
  intro x hx
  change x < 4261 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4261_0 room (by omega) at0 hx
  exact read_block slab4261_4096 room (by omega) hx hx

def ink6959 : ℕ := 0x33ea372cfa16c2dab6f15614fbeef85f0d857f74d2b7f6446b34fb6447cf779fdfb9ddfa7ddedadf45f9f7f3b73fa37fffd692dc17af9433fba4e3ffbf6cf873e413e6b4e4badb79a6bfb1c753ec4cfcaaed1fe6fae6b5c63689f3e7dbb5f5be379b4d79870e6ebdf277cbdd853cfce6a5c53ec563db99dd9db7e66a7b9b7bb161ffd9efac5ab6371773bf4ff9e9e8ea3e23bfbeccb7db1dffbfefb5dff79f1ff34dde892e7edb9fdbcadb747f7bcb26eedb36bd3bbf6ee8b5fdff67fde79bbebc5e1eff23eb3a2b51ff6bedee22cdc85751e9fcefff2ca4b66654bcfffc1ff2bb62bf3ff7a2eefa77ebe784bbdbf6dedf89bdacdf80b3ded7909deefa1b6cb37e75209b2efc99e7774e41b7fbf3d6fe33b75fff2d2bdf6637c6cdbe39d17ba113979b36efaabfa7943336be5b7d8f63fbffbafe33f26d5c67ff7ccb5b138fb9d971eff6e1f5ffeeddaefe072717f9e59f608de687b8b2fbf22ddf7fb274e7ead9d52f886b77dafbf78c188ffe07a6f631dfd1eebfceeb576c1fefd57fa65ee675fd7ce1e692edef615ed2cfd1ebfd9fa93aa9d22edb7afbfe417fff3d7346f3a79da7148f7fd7fa7d16a5bb1f4afec7a56fcef839776297ba5ae9c678a7ff9e86eff81c5fd6b62b56e725e7d55ffda24edbf2cd47679d5f5ffcebbf8a9bb87daec743d93e9ee1ef7d52f5dbed9f7fbeb36ececb7bed489ff69fc7718bafe3105dcc0ef7d5b9e7addddeffefb6df81afd3d1cfecf5fabe7e75a8f0fdf1cff67c2dffeb2adfd770bcecf7d1fde8f54d1efbf58efcbf174e657ff1255b313a3ab7c827afb4feab8ff9bf9fb9befb6a7b3e87d760d5e11597b6bb577d36c7c89939002e9078b95daeef3e67d3f1f5ba4c2be8fbae5e32f2615a1f5b8ebf6dde47b3aff3646ffe7fd4fa3f7adce7675d9f7763147fb43d771427d8bc7f1ffb5f75d7ca37ce88bff4f6b27e2255affc6f9dc2b4fffc6cb32b6bbcfbc5daa7a5197bdfcef3937eb46491bfedfebf872de7ff7b6d5d2ebbb1bdb1ee08764d6fbbf9a3eddef12efec2ed533ecf47b3bf7ef84bf3c4beedfc9e7b7dda2ce5799a65a7637c986f60597e81edf6eeffed7e53a6a67e54fffd67b3d4873f9d551d36fb7c65804feb794578f9efad3b5daf7beb369b44fce7e6c495f56efb8e8ffa3619b7bae1ba5e5d78eef5474c557c9e98cc3bd1fcafdb8cb5879ff66bf99dfefe84a7ddaade5d6e2f7fff
def card6959 : Panel := ⟨6959,497,ink6959⟩
theorem slab6959_0 : block 15 6959 (2^210) ink6959 0 4096=true := by decide +kernel
theorem slab6959_4096 : block 15 6959 (2^210) ink6959 4096 2863=true := by decide +kernel

theorem safe6959 : Sound 16 card6959 := by
  have room : (6959:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6959 by norm_num, show 16<6959 by decide,
    show 2^497 ≡ 1 [MOD 6959] by decide +kernel, ?_⟩
  intro x hx
  change x < 6959 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6959_0 room (by omega) at0 hx
  exact read_block slab6959_4096 room (by omega) hx hx

def ink7669 : ℕ := 0x1e179674797ee73cdeabcefeaf4dfffee7dbf4ab9bbe3def877a76c4826e3c3f0f8eed13d3c7597773be1dafe1fcd8b9dd35b78b6f56ab7fc6091cfc8cd27f8bafdcbc2bd7fdacf2fe7f7ddf91d9ff6ffd78d1ec8c8eee5f5f8abf3c76cfd916b77ff92fe743ae8fdd8cb69b5ef73c7f669bbbefffb789ae3e3f3be8af6b3df3bee3fbe1be9f676ace992f3beafcf32feded5ac567bcbecffdcb3da9a7be1bd85b667ce07cdbbadbce7f132b295ca4bc0cd2eeeef657c1bd8efcf755deffc2c4dfd9fbe3f13d323c359c77de491fbe3ff6fdfbee9f917ebdbc4dab9ffe70291df76fa6aee606163f7da55e75ed65f756f7eb9ec6a7636738fe4a96b8edbf3cefeab3da1d75f6dead2679dacef76bff2e7ae6fb5bbef60ff7baeed5997f6fbaa3b75f11cf7fa66f62dbdfcfede9b5ed6bbbf26c2ed155163fd83ff8979ecde36565f6e577b6eff66e7d85b7f59c6591c2df483173bbc6715efa355de7cfbb24dff4fd218f2f55a5b7ee7fefbfd1372bdbb1bef7fbf37a3a15b753aff3dfeffafe687172d26bf9e20aef2cfbf9975ed5cffeff5f57cf7fdd3bbd4b5ce4f5f68b092edf7eda174aefb6b7eb7f5717f67bdbeff9ff939c9b38c3759bd6d89f78076395ffbfea5f7039f0ccfb1e6e85e2378e1d27f7f8f7971fdd2ec86fe3e319db5827df486dc77e697eca2dfb7550682b10db0bd3ccc3442fd7f98f2b377bfab364de6f37277fbc9bffa6df6fffd94ca5dff7f5c9de3fd77b77efd15d4e7ccdabde6fbbf5fdb1bda19cf1b757e47bb0ddfcddf629317fbf778f5f326a7ca7be74f5566e2cec78a3b6cb9cadbb31dbfb3a24143483b6dff0f7cfe8ace73eef31dd35abe7bfd7945a37bdeb15beaeffec0dec4229f6add74012edf57f7ecae7cd87b9e3e58a634375a3ffff566e4fbe91f36aaff255dae3b6e65eced1ea9929abd06df4e3efeef76e3fdabd82c64df3e93d9dffbecb233ad77fefbb759cfabed9695f5ce6578adad7f96f549dffbc4feff75cd5d7bee2f72f7bca57b67f9ed12e0cdb17fc9d3385bf8a26ea6f50e9f8a5d446616c55f7f6cdb487f57ee6c8fbf577756eabb33fe7fed3ebafd76e7c3ef5c03323e85dd379b54d25ef3a367ae98deff3fff1fa20dcda37effffb1ac76edad4bd17739fe7d1bff5a259ff167dd96f775d77d0366b51de27cc7ea47cb712bca77cd1eb53d7df7579f3f9adf3bc36c8f65beda73da7fda9ebcfe65ffafe763bb32547eb7fc55ded67796acaa562e7ffe3c87269fbf86ef9f78f9f2fe6d5e3dc8e6c6de97f1af6e11b3d17da81fe94957f73abe7b3a6bd4b12bf1e2b9f72b76d814bebeebebcea3e0f375d6e75e60bb3bf
def card7669 : Panel := ⟨7669,7668,ink7669⟩
theorem slab7669_0 : block 15 7669 (2^210) ink7669 0 4096=true := by decide +kernel
theorem slab7669_4096 : block 15 7669 (2^210) ink7669 4096 3573=true := by decide +kernel

theorem safe7669 : Sound 16 card7669 := by
  have room : (7669:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 7669 by norm_num, show 16<7669 by decide,
    show 2^7668 ≡ 1 [MOD 7669] by decide +kernel, ?_⟩
  intro x hx
  change x < 7669 at hx
  by_cases at0 : x < 4096
  · exact read_block slab7669_0 room (by omega) at0 hx
  exact read_block slab7669_4096 room (by omega) hx hx

def ink8663 : ℕ := 0x5bbfe71f9eb595e7fdfedbb270fdb66e8b1da7a8fd323adf19db9daf6ff36ff6f6b94ff5efac7f5cdffbfcdc37bf583f7f9c96742ef7377757eaa7d91f6d7d65ed3fd559fef736f99dff8759e2f8c89afdf5416a36d6fbfb17e5bcfaca9cf2defdef5b9992e649a3faf8df7fcb397d5cad0fdff775e77e7f0eb03d6efa7da0f97935d03cbe5b67d8f353e7faded3eef3094efb75b6b8ebde7df55fe13ed5f79a4fe1f25e72fbbbf17c1b7d96b57ff9f38bbc798ecf5bfcef72e1a6506fb0fff3338cfc27cde6ed7f77f10bbd7643ff3ddf448575726ead9d6bdbaafdeafdf6b9675378fb7fc7ad9cfdf97a1f2b497ffa7e7f6f55a59db03c8bf51abfd6f0bf52416eec6f7c76669ddf2c3ef39b60d5e5d4abb277fb47e5b8676daeed255e8b467b5f4dea7fe0cf7b170a7f25fe20fffefaef11bcd2ffaf4bf37e85fe6fdcd95f3aad06a5bed61cfa758b137ebb45d67b3e62cf723c95a4acf575bf3352edf365942bb0160f7c673febdcb6ee4354afdf7ef0cffb4d77d935f76c5ee3f8cde49f3f1a5efdffe77f474b9f7ccb2e9717d6b9eadcd4ea9b29682fb86fb57b2fffff4be11ff5050ddeebefa3feb5e0a09d668e90636bee6df1da9500b5f06dee0e9e5ffd7edcfeef779baefcf9af1c7d7ebd7faacd89bdeb8c907b9b3a7b723dc628551ebf54f7fd7b3f686fc78fa36fa2ab577d897bf5dabb2ba0879eea7de7ee6b53cbf2edb32caf8fff9df73a57fbe19bd65efaf89c169b7ba7fcf932f27e7ba7d8f3eeeefb5f52eed276a479ff8bafffe29ae99e543fd9719c5ee5d5b7bc6638d1980e3eef98a069f9bb39cdd106b73f0e15e77bbff5566a33477a75fd6eff1b3f4dc0d47bddffe2f57c48eb02ffaaaf7bfb2df7dae1a51ee0bbbf46556bff9d5d3fcb793fd55df763055696f4dffbf8d5c39f9dbe6946ccfd4dbeaba8dce2ff7cd847bf79b7a97ff72ab1dbe9ef683bd6cfce7bfaefd34ff29cddd27ee9abbf05b99596eddecfe1ffe9fbf4c4698a4f7d95a9bf5efd7e4765fb156ba7a17b52fa6e4707ddaf10ffe5fc7f3d99f79e33db56fdff79cd6e3ee2d7799f874086f3fb52fcfa5b73f57b1f26c7718dddbb8e5cff227cf1ed7779d7fd73257fdbb7d36b67f6aeebdff3a85edbe1b7afe5cdbdddade3a599ff9bfdeadfefbf32379d71eb0e3e7fa278774fe4db4cb2389bfe7d56fe5775dee71d67eefb9bf593686dc8b19d6bb7d35de76f6a23effc7c6eebbae473d8dd8d7becb6ce1ce9c5fb7d0c94f51ad92b6f97ec7bf4dceb2ef367bb5edf2c7edffb8985cbed1e1c72182f3ad24b0dcfcfc1c7a533c8eefaf6efbdeadff6f827a4ff3875dd9aefff83fefe18f3cf23fe7feb6f97ffdf9fa3ccafd0a7d367861e7b80ddef6d8b26c1bbb661f3dedded005cf54eeff73773edbb6f3a5fd2d52a21eb263714e92223f57f87fa6c53fabde7396f67b8bc407e79a987bf5ef3fed216fc7fdffbe265efe315a73b146e5df5ccdd9c1ff7eb353ae55b6be67ff5173fedeaeb3cf35d6dcfdf
def card8663 : Panel := ⟨8663,4331,ink8663⟩
theorem slab8663_0 : block 15 8663 (2^210) ink8663 0 4096=true := by decide +kernel
theorem slab8663_4096 : block 15 8663 (2^210) ink8663 4096 4096=true := by decide +kernel
theorem slab8663_8192 : block 15 8663 (2^210) ink8663 8192 471=true := by decide +kernel

theorem safe8663 : Sound 16 card8663 := by
  have room : (8663:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 8663 by norm_num, show 16<8663 by decide,
    show 2^4331 ≡ 1 [MOD 8663] by decide +kernel, ?_⟩
  intro x hx
  change x < 8663 at hx
  by_cases at0 : x < 4096
  · exact read_block slab8663_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab8663_4096 room (by omega) at4096 hx
  exact read_block slab8663_8192 room (by omega) hx hx

def ink12497 : ℕ := 0x1f16febefa8537a77f79ed7be9dcdfcedb70732ebb2ff54cfdfad9c78bf383739b7abb5ffd3ef1737f836ecf599f6bdfef8fa76e17adb7df05cd5763bf75b27aa6c0a1a55b55d53fdd9e797bec73fffff7c5faaa3afd0a22736d5ffc82dc3f747cb7fe65a3fc9d97b716749bf6a6bef75efab9d3ff6aefc29c8af7dec7566dcbe8fd1dfb67577dfbf267bbffafa97f7bef973e7fe677bc32677d5e7a92f9c93a37f7a64342b6bf966bd99d8c253345197e1fe601be7b7bd9e1b87dfcba5f5d7febdac37aefadaf7cddef89bbf1d7281ff84875b8fd5fc5af8ff40d4bc0b4afee6bf5cf67a3f0291146b0cabe06b7da6a4377eefef774b77e3142f4cad543d0330ff9fa35195c74e7c6fa3c5bbfff7df9652da1ee7ae83d721e6b35d5f2a4f1afbe6de7723d1e2de69fdb4ea8fbfeefd0bad9ff68d5ccbfb517ce77ef919ebcbe6aa8fef5ddcf7bb73bdfb2fe67db3fdd7dfdcce6bdf5b67437e6c5f033fe62b63ef83f7f3667e5f6fbe8f07be3cfecc46cb57faba3f7dfb90c6ceea5febaef01fffc9ae7ff29b6d4c96eae77f8151f3fdd10c0fdc5edd5cfedebdf0ef652fdbb1f6a9597f791718d7dfe0bed9642b75fd53e9a9be7b58ef907efd75eddb6fd6537f7f7bba599b5a57c72f5fc4a6eefcdb33b759487a79f633e7cee7cf8ed56be6b93efa75d7f51ede453dab556ec4f438cdaf9499fadafb9fcb58d97dbbafcfdc21db71b7dde6c669f15ba0c9a9defdb78417a7febdd775ffe7bded77fb373cea75c66bf3efe3efb37ede459ed73db7bdf39feeafd6983abc2745fb371594a822f643553fcce9729ebfbe233a8df2637e4d2f11a3fb67e638bdef110df7f69bbf9ffd8cf44f7d9f3debfb967bb1d63b7776db2dfe4cef37dbfa15a76808df497fb173ab188ebdcf7e3b71efdd519fe7f1d764fea9de76bfcbc6ffbaff7f15337dbfdb3ad1fae079fa7b5b97de5d5a83f8e4faa68ba9fdb69e9b43f616657f9394f6dfaf4919f7d6b0ffd77bf8feb6327febfcb0cef76e615bfd449632be3c15f767618ade65c607ddf2d7b637db6fdb6e8df0297d9a6cbb7f356f2bbd7d9eb6ef9f7e655f4f9663feaeebde8bb73436d9dffff77f61afa03ed7ea7dba7357ef25efb1fd9d9677d43eba3aa6e7b71e19fdfef7f868fa52271fa3f8abbffd9d5cedf774ccddbf3be45a995f363f8f7e0b4f5052bf7c45ef3b3bd7b28fd39ff6f5bded79ebf39ea0e7adbe1d7f3e2483fcaf0fcb2ea2c7b9f7d2147f3dd01cafad54df0ffb3defa20e5a9f5fefe9bd5d005dff5e6c7711a7e4f6f7a1bb4eaf5ff9feed4c65fb99df43986717ec7854efe4f4fcafe47e5f2a7f5256effef8b04f976dba5f6dade9cf6bbf7be3deea7e2bff7e4e6ffffead7377c2becbfff621bdfd96ed3736aa597f07ff122a757ff79d1fddce3f8ebffde91edb9777f788eca7dd1e6478a0c5cffbc3dfa55debbcfe6307f3ef9dfd7d778e988e7ecdfdf897b63f3be6b9bc3f1cd3e538362ef7e9f7ff7f2bdfb35597afd7719aaa3f8cff315bfbeef9969bba9aef94b6f0dbbdf30b596fa5f3edd9ffb3c1f98abbd45bd4e3ffc80757efeb5ee73ec9d0df0d8773abe487f4f9c6ffd95a3aa9717bc8a7f5cdfb8fe6a78c7bf350475d7eee6ff5f5723a9dfe5896fcf579e62c6bdea56534be669b967f4a2a6d5eff55cf95e3ccdb812575f4977dc6dd9b9e8e767b95d67dfff1958dfedfda3db2e38ef75f9afb77bf7cfe318d6feffe7f1b67bf3b1fc1164c28db3bd62ff6ef699be2e6efbb06fd271475747e875efeffee8b945ddaffdb7461fbfb5ddf620dad5af27ffbfced76fdfbe5f2afee409ffa6fb19ef9a3bbc7ff3bb567e1aec517c77cb9e7fb304f7baba77ad8babb63632c9dfc1b5edf64bec7bebf9d5af6475f7f80d9b679733ef3f5da946b97ff5f3fdf25b377357c985d37f3c3ffcafce7fd7e66b647dfff3f9ef5ee5f7f8defc3bfffcf18f6963c522977dbebffc63ef9151e07ef7cf5abee7f6d7cfe6ecc07ef7cbd3aad8efd536df337ff3463defbcc2d04faf9c3f2cc0f1451fda7f9d87e7996f75cfd517a6eefb58ca66ded577cfffab976e4360cdfad5f1cffafeb3ffc3d5cc1cf0e2ef0b78ff74a15c7ffbee22deeffd4725bbb67edf275b35ed0dfa35bd972fc0f565d9db87fc3d5d9f4ec6f38fa1ecfb1ff9e85452dfff64fefdba11a4b1e9bbfd7575f
def card12497 : Panel := ⟨12497,3124,ink12497⟩
theorem slab12497_0 : block 15 12497 (2^210) ink12497 0 4096=true := by decide +kernel
theorem slab12497_4096 : block 15 12497 (2^210) ink12497 4096 4096=true := by decide +kernel
theorem slab12497_8192 : block 15 12497 (2^210) ink12497 8192 4096=true := by decide +kernel
theorem slab12497_12288 : block 15 12497 (2^210) ink12497 12288 209=true := by decide +kernel

theorem safe12497 : Sound 16 card12497 := by
  have room : (12497:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 12497 by norm_num, show 16<12497 by decide,
    show 2^3124 ≡ 1 [MOD 12497] by decide +kernel, ?_⟩
  intro x hx
  change x < 12497 at hx
  by_cases at0 : x < 4096
  · exact read_block slab12497_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab12497_4096 room (by omega) at4096 hx
  by_cases at8192 : x < 12288
  · exact read_block slab12497_8192 room (by omega) at8192 hx
  exact read_block slab12497_12288 room (by omega) hx hx

def group11 := [card12497,card8663,card7669,card6959,card4261,card2699,card2557,card2273,card1847,card1279,card853]

theorem set11 : legal 16 group11 := (include_one safe12497 (include_one safe8663 (include_one safe7669 (include_one safe6959 (include_one safe4261 (include_one safe2699 (include_one safe2557 (include_one safe2273 (include_one safe1847 (include_one safe1279 (include_one safe853 (empty _))))))))))))

theorem paid11 : rejects group11 79211881234889091923261227200 71 initial=true := by decide +kernel
theorem hop11 (before : Tight 79211881234889091923261227200) : Tight 5624043567677125526551547131200 :=
  carry before (d:=71) (by decide) (by decide) set11 (by decide) (by decide +kernel) paid11

end Window.Hundred
