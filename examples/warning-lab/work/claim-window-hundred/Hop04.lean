import Hop03

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink283 : ℕ := 0x4baddbb3c7fe83e9dbb52e939f3d9facde67fe7f655cb6a76f7f3eb9b9f57ab98e39b5e
def card283 : Panel := ⟨283,94,ink283⟩
theorem slab283_0 : block 15 283 (2^210) ink283 0 283=true := by decide +kernel

theorem safe283 : Sound 16 card283 := by
  have room : (283:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 283 by norm_num, show 16<283 by decide,
    show 2^94 ≡ 1 [MOD 283] by decide +kernel, ?_⟩
  intro x hx
  change x < 283 at hx
  exact read_block slab283_0 room (by omega) hx hx

def ink659 : ℕ := 0x1f13a59b77fd8fd5e68fbbdc25567f7bba6bbf5fb025bbdbccaabed7dbde9f9d241b0d23ce3525bcfc36bcea376d07f93a11745df61ebbdb277cbd8daaca9b57bdbf7b4bbc5b4a74ae7db8f2fbc6f9eff6bf6
def card659 : Panel := ⟨659,658,ink659⟩
theorem slab659_0 : block 15 659 (2^210) ink659 0 659=true := by decide +kernel

theorem safe659 : Sound 16 card659 := by
  have room : (659:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 659 by norm_num, show 16<659 by decide,
    show 2^658 ≡ 1 [MOD 659] by decide +kernel, ?_⟩
  intro x hx
  change x < 659 at hx
  exact read_block slab659_0 room (by omega) hx hx

def ink941 : ℕ := 0x16e8f608a2adb497efd3be9fb876ebfeedfcf749f2fd6f172977ed7b573badddfa6b575cd69ba9eeb4e9b2bec7db8bffff692f3fb5cd26e8bf3c7bb3699e9db996293e6916dbf9fe17473ff6f8ba0bfbc5f35b4f6d7bfffed9ff6feffb5fefbc8dee8d8f6cfb970d5b5971cffafb87489cd9fd774ff7
def card941 : Panel := ⟨941,940,ink941⟩
theorem slab941_0 : block 15 941 (2^210) ink941 0 941=true := by decide +kernel

theorem safe941 : Sound 16 card941 := by
  have room : (941:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 941 by norm_num, show 16<941 by decide,
    show 2^940 ≡ 1 [MOD 941] by decide +kernel, ?_⟩
  intro x hx
  change x < 941 at hx
  exact read_block slab941_0 room (by omega) hx hx

def ink1129 : ℕ := 0x1b34f4f183efd3fb76b5b6d7f7d7ffee4fecdff59ebafeefb0578eda54debbaea7bedf6fdafaffee5cbede7e09f67ed9e5c1ffb14fc7bef7feaa4d7ffacb17663ff1f97329ffbf5d5dddf07edbfd21a83b9266fee739ff88efd3cdf781fbd925d6fbdfac77710b794bb75139def97eb53bf7bc7bfe91e66da3e9d7ff35da673ee7759f60813bd6fd74b58bf1f1e
def card1129 : Panel := ⟨1129,564,ink1129⟩
theorem slab1129_0 : block 15 1129 (2^210) ink1129 0 1129=true := by decide +kernel

theorem safe1129 : Sound 16 card1129 := by
  have room : (1129:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1129 by norm_num, show 16<1129 by decide,
    show 2^564 ≡ 1 [MOD 1129] by decide +kernel, ?_⟩
  intro x hx
  change x < 1129 at hx
  exact read_block slab1129_0 room (by omega) hx hx

def ink1223 : ℕ := 0x66a9efe857a2e9fbeedfdd77dfe0b1fc794df85a8ef5fb1f25fd66ee748eada65fb7f8bde5eb4dede609c9a36af6fb7bf7f3637771fe396cedd2daf873d19a7ee53bffebd3bde923f3d86b547e64bf3e6a6bef3ed3f679fdf94a75f9e94a45f3d774edfe0fad4df8decf14bfb88727e878d2be23fdfceed1d7badfbaafc7d5f8fb4ff1d9f5abb3ece7f78b6ac137776bb598fe456d3f47177e
def card1223 : Panel := ⟨1223,611,ink1223⟩
theorem slab1223_0 : block 15 1223 (2^210) ink1223 0 1223=true := by decide +kernel

theorem safe1223 : Sound 16 card1223 := by
  have room : (1223:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1223 by norm_num, show 16<1223 by decide,
    show 2^611 ≡ 1 [MOD 1223] by decide +kernel, ?_⟩
  intro x hx
  change x < 1223 at hx
  exact read_block slab1223_0 room (by omega) hx hx

def ink1787 : ℕ := 0x7aef7341b8dd13e5536eff93f6b7d7fede475d76a74d58d6b66429eef75cbbe9e4d77efaf816cf1ebaaabd96c1ef7a03af83fe5bfd2ffea7eb5eafe3fd46a7ed97d33bde995feab927d1ecdf1c957d9ac3b9d1dfef2bfc52bbbd08f693fbf37f3bfffd8f27faaf5d769f9975bd247e75bd8bf97f7ce5fe7a0cafd7bcb22cb55e24f3fd97bad9ebddfdfb2c1b3cba19af3e818fd9ff53edf1fd9fdda363eec77b5a5ee6776aafdf73af6cdbb756fab95bf9e8bda4f8ae2f27efba835ecaa36b500dd673af64d7ffefece7c766f947d43f22757f869775ef7cea7bfbdb9ffd3d7
def card1787 : Panel := ⟨1787,1786,ink1787⟩
theorem slab1787_0 : block 15 1787 (2^210) ink1787 0 1787=true := by decide +kernel

theorem safe1787 : Sound 16 card1787 := by
  have room : (1787:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1787 by norm_num, show 16<1787 by decide,
    show 2^1786 ≡ 1 [MOD 1787] by decide +kernel, ?_⟩
  intro x hx
  change x < 1787 at hx
  exact read_block slab1787_0 room (by omega) hx hx

def ink2069 : ℕ := 0x12a85b97fef9ff5e39dd3335756fe82774e3575dab27b58ef7fd51ab9f33f767f790595d6985e0f975ec7f5366ee1d35f27d6f239bbdd334fcb44ddbfa8e36a5498ded9a5d8fb8eb4e3df3fc9dffaff9f984edc9be9bd4d5f9ddf53dfd7c8035f6d8c5d1ea368eebe7e66745ae9ef9f6b2be7f27bbb7b9fa71f3367a75fbd95bdece3bc5eed0af77e5f73f2e8dbb4b0fc5706f75dad7cfbd7e5047b57c4f73aff4b7d4ad273f36f5dfdfbf8b7bf7c37c49989577ba77dd4fca0d3fd18a7912c763a47b3b9ffc4e71cdacd08427cab431797b6fa6feca0f73aef514b5d3fdfa2cbff9f11efbda23ae68bfe797fc5efbd46026cfe7a42efbbeb362dd27ef2cbfc77daf7e
def card2069 : Panel := ⟨2069,2068,ink2069⟩
theorem slab2069_0 : block 15 2069 (2^210) ink2069 0 2069=true := by decide +kernel

theorem safe2069 : Sound 16 card2069 := by
  have room : (2069:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2069 by norm_num, show 16<2069 by decide,
    show 2^2068 ≡ 1 [MOD 2069] by decide +kernel, ?_⟩
  intro x hx
  change x < 2069 at hx
  exact read_block slab2069_0 room (by omega) hx hx

def ink2351 : ℕ := 0x75fff6e75bfebe7dcd465bffaa77f6f13bed67ff7df7d20cd47c574637eb3ee7fdb3e49f3ef376653affe764b649ce5df18237fbc5fd373997c5ccee3d32dffdf3b1bae2316dcdefdfec2a2f9269e7fb44f967e6ffbd638de7ffbb5565efcf73cbd6f9eeccff6e73edff60de17e71e69dfa0f5e416690fbef316d77e6b2def9397bfdef4f2fab026dbb5d7fb9e7e6e0f99ddec38755a3c7e264579bebc289021eb7deef5d6656fb7f336deff9bf51f64e577a675df79d130ccfa1457a6debd371f8f6bf383f46b7f5b6bb662798ab8bb88e97dd9c33ff3bf8ef7ffae2f0fffeae97ffc35aeefcff2bea657d3f9a23cedf78efeb6dedcffa86b87a57ff2fb3f364748a7e5df1ff5d7d7abff5a9d8277a996c787e5b79b9f5c9b451fbef479fff7fcbd285fef7f
def card2351 : Panel := ⟨2351,47,ink2351⟩
theorem slab2351_0 : block 15 2351 (2^210) ink2351 0 2351=true := by decide +kernel

theorem safe2351 : Sound 16 card2351 := by
  have room : (2351:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2351 by norm_num, show 16<2351 by decide,
    show 2^47 ≡ 1 [MOD 2351] by decide +kernel, ?_⟩
  intro x hx
  change x < 2351 at hx
  exact read_block slab2351_0 room (by omega) hx hx

def ink4231 : ℕ := 0x1afabb5e6cb6df6a8d53fd7275ffde67dfff7d7fb6bf369dacbb2f5d16f6b3666f03fc35d4df57dafb7ccedf97eab9fce3ea5fbfd1d4af89de32ba2fa2e6da675ca4f9fefe7727bbcd5f73191d9ad7d4fe7f38a2f995caff258e7f774fca35f078c86e856cbbc9a77c3e879bac8fdbfdf9bfbbebc455ee8f266a607ffd51939754ebf3f9fd6f7eeedb66fafe3bebb479967f53cbaf7fd09df6fe5f76f3ef35739b6bf9ce13dfac5ee4effe7748e48efcf07f7b56a917ce2f536bdd5dfb93df2bcb71523d89042f7ff49fd2b7fafdcef5b25f133373e137bef4a86b64d8df7abbdbf3916e6f27ff46ceea48ebedc6ffb08d5b651976ec67ff2f3f89dffa369d3df05dfb3dc26e67c53889dd4bfe6af5302d76fee1ec99f5a7587a6d3b737efbf4e5e1ef249cbeeb677af766706ebf57bd4f9593dc2d37d7093faca9d7f475d5a7ee24d40efe5abff1e8be0879ed75e1f27d3fb7fe10667fbdd9ffe4c6ebba2ef48a1bfe927e5fbf51ddfdfefb3d3eecf572efa01da5ddc8e71ce3e3589eb39afe893ef1afa315fda97d0e1f83a60dbfb3dd1eb2379dc6f7fbd247f7f683bfb9142b9ffd9b6777d537bf01c79e17bec3d79fef7fdd8a82b33b6e3bb5ba5757b55e0502f6cb7ae646fa6dfcbf9f611be77dbdd1db6bfeb7db4befdb39abd05477dd7dadb6f7dda0f9cf95b629079dfbd6fbef5c7f18be333249f3aef9df7612c1febde338b37eec5e1b35ffbb2bebdfcdbbb7
def card4231 : Panel := ⟨4231,2115,ink4231⟩
theorem slab4231_0 : block 15 4231 (2^210) ink4231 0 4096=true := by decide +kernel
theorem slab4231_4096 : block 15 4231 (2^210) ink4231 4096 135=true := by decide +kernel

theorem safe4231 : Sound 16 card4231 := by
  have room : (4231:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4231 by norm_num, show 16<4231 by decide,
    show 2^2115 ≡ 1 [MOD 4231] by decide +kernel, ?_⟩
  intro x hx
  change x < 4231 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4231_0 room (by omega) at0 hx
  exact read_block slab4231_4096 room (by omega) hx hx

def ink5171 : ℕ := 0x2f7d39ff87bfacb3e9dfccf3785d97ba9e62fcea19ef9de69f5b7f65ffb7aab3bb9d18d6dd4908cf67ceeff973aedca6ac52c950fb4ef5bfe5bcff70eaffcfa6f9dc70b3ffc52d3f0ddcf9f6d1defc3dfbdaaa97ffd92668efffcb786998df6fc6f9b8f2d2effbdf377fe6de9d4adcc5eb28fb7b0b83e3e0d3eb99e6e36fd6f90f21c7f963cf70c0f1defe910ee7f390e5bfb613df59f59eef876e6bfbcbdc1e8ea96c92ffd6bcb8baed0ae77277be2dfea9f8ee3538b4eee7c9ae129b1c526dbed5a18fd09ab76faa9ae4b657bdc7ebfcefaffcffffbe7d7f5761679cfef76eff7f3ebec69fe043768a1d6fa9acb3ff387fd2cf9dffcc555e59fff7ea7afd9fd9ff637de9a6cebaf71f8d1ff22cdcffe5bbc7e9681fbd2a9bccce7aeecdfdddfdf4a2fde5ca2dedf72f992177b7fbb99b76872b8cdbeed3d71609367f9d6978f7243b632f1d7f5bb1f65f37fe57ee65be762ed9fd1216ec04eddf75d43f4ffb917ea995e3a0d799f50ef3c771e2e6617d3ff9ad3be5ffea4f9cfff31b2aa84de56757b806d9b45ef1f1ada751cfb61f6b272edaa3c5dc6ebcfffddf15ef6eadf797d21bcfdf1bf86af1139e1dcca53d25c6f6468459bf42b5e03e912ff5f3fffbd6d7cdf77ca3ced4f3ccebfec396e0338bdca9aafd9cb6cf996d4e7befca35c3c874f7de786675956971a4f572ef21a5a0eb6dc96efb7ffdbeffbcf8fffff431bf7bef3ff5b5fb1e2cf0eb870544afdbebefe7bd176fb6278fffd8feac9fd1df7fff5fe61fd8fae1daead32f8f2a4b0ffd6b5e7bbde78ce7bffad9eeee8f7faadf39ed8b27de0f661bfd29a72d17ae0796ad90eba97eb772a8e5ced052fde7bdf27cbf5574f751f958bb45ffc5fcabaabffd9fa0d7f0f5fc6a66f7aece3f70b6cf5cbebff76
def card5171 : Panel := ⟨5171,5170,ink5171⟩
theorem slab5171_0 : block 15 5171 (2^210) ink5171 0 4096=true := by decide +kernel
theorem slab5171_4096 : block 15 5171 (2^210) ink5171 4096 1075=true := by decide +kernel

theorem safe5171 : Sound 16 card5171 := by
  have room : (5171:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 5171 by norm_num, show 16<5171 by decide,
    show 2^5170 ≡ 1 [MOD 5171] by decide +kernel, ?_⟩
  intro x hx
  change x < 5171 at hx
  by_cases at0 : x < 4096
  · exact read_block slab5171_0 room (by omega) at0 hx
  exact read_block slab5171_4096 room (by omega) hx hx

def ink5923 : ℕ := 0x3ef4cdcfe7c11caf76f737badeefdf9b49bdaa84bbef20d3e7fb3f63a771c1ff87f5db57b7e3ee8bb7cfc1ee5e4ffdf3c475d7f7bcef1e44f9526be523928bfab7ddc9be7e84f1f92f7f3cf7567e7782f6fcbc4d5ffa727a779fbe80c34e4b5bad137dc6e653e27effe4db9bffb7dc907e629f89d77b72f0e7f6cbddb353f41335defd6565fd7f65aebf8f4a3bef4fff96a9786f1d4675dee2ffbbbf55577efebe45f556b3cec8e1ae677cca9df5353fdd99d31b37e79747ca5788bd77cb53dddef78c89d9297f32cfb5d77e71da973fb76fec9da95cfbe99de66e9ce7f3fe292de5b454bcf2aa7ebe9fedf25a072fad2e277dafd600db7eeef2cfeea376eda55e8f379b52e12efd3d4decafde7fbfb976466de155c83ef4bd775b96aff95bbd7f4579d5be5596f56ba99f9febdcdebf074ff68d15ebd096ed66b64f7ba5b9982fe2edebbe263f2ff3ff3bb7f95e6faea2cabd1c9f7f677cf6b5ef6dce74e8f4cde477dba3697573ffe9cf2a7a7db9dff825c139e594ef7cd2dfa85e777d252afff5ceca6caf5ad9ca8f6ac5ebe45d19efde56f0dbec3ee3db7d5f94eb55f5f9eee64de1489ee9fcbfefd5fbcff9cbc71aa63dd37ff7fdcbaefbf5f66fdcd91f309ee8c7fd238dfbe36b92fe6b4f5857bd9debdd76ff3a1ffb73ddde03f3e547aedb52ee177fbbbe672aaeb869666d5bb77dfcbb799be2f67ba88eaebc93b3ae4d05df3ade23b8533ed3f35c7fe1b9fc5ba8b9e6789beadd205e5f45f7bfaceeb7c60fb7e2fff4feaf44efbfade7d9d75fabeabe5f42f7f372aab7dbedf738cfc7e6daa9dfed9f3a1f1cb5a32d35f7d6add526aded7d7f3e6db3838b9bfbb7efd8372f59392b97b69e0ec7bfe9bdfd7fd1d5f8cbd84d9c7b5ef692bebcbb9fbd3a364c6b57bcddb169d2ea7bb1deee5e3f05649be5eee978bf6ae3d32cbf4cd9777b3f6c7dce7bf8f0ead59baad7ec5a4adbe3b859bbf68990824befc6afcdf877b77a7d1aafd4f6cff7fbac8f0f73d32f74f6777c7fe12f95c36f05ffd3df0a1f37fdf9f
def card5923 : Panel := ⟨5923,5922,ink5923⟩
theorem slab5923_0 : block 15 5923 (2^210) ink5923 0 4096=true := by decide +kernel
theorem slab5923_4096 : block 15 5923 (2^210) ink5923 4096 1827=true := by decide +kernel

theorem safe5923 : Sound 16 card5923 := by
  have room : (5923:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 5923 by norm_num, show 16<5923 by decide,
    show 2^5922 ≡ 1 [MOD 5923] by decide +kernel, ?_⟩
  intro x hx
  change x < 5923 at hx
  by_cases at0 : x < 4096
  · exact read_block slab5923_0 room (by omega) at0 hx
  exact read_block slab5923_4096 room (by omega) hx hx

def ink6581 : ℕ := 0x171b65e36e3d2deb666f874bf6cffd5c339bbfff4c7dd7fe7248b970e6283eb530ba9eb6fbdab78f3b06331713fe92dd3f9b86fbfffa9f4dbfedf07e3d71a98c5b153237f7219193ffe5f1bf6d476d594e2f73e9ffc396ef7c3c7bc55fff5d73f8ecbd8637f2a5e7fa0f6be835465eadbbfdc09ff72dfcb6a69d5b2f7022fc5589fcfff4fbfd1bf15e55c6ed7e0ef69fb7896705e7ab50b9e7f3ff5e743bf80ef7d9cd5b2d86ab7eb7cd707a654a6f666dfbbf755fd2dda89790f8ff65de51a9def37f7ad68f698bde786ffa895d2eccc69f074b5bd72b48d3bee75d9d23b86a121e56fffb5f9baaa0e36df5dd60166f2a47d7b78fb417a4c627ebf29365beaebdf9f55b8126a745b79d7febebffbe67f5f2becbbecb4cbe6de5d6c63d3a7efdfe0fb68702f3ff4aea9dc780f59227bf56fefac8dc5f87dd7ade5550e7bbfeb7b8d6e5dd3e49a20e988cd37db6b12679f569deb7aa6dd2daaebc81babc8bfad615ff2c5bfaebe8d363355d9789f757b73e6e3f3c6cff6afb7a5fb369fc1de9e7fee32f3db6e6a588cf6e53c75eee7fbd37f15d1725626b9fe3f9efbf59f976b7799dca9b7577e3ebb9937def7bd34377c7bedb1a3e75aff853a0ecff6cf7d5bffffd7d76f663be48ff76ff15fefa74c2bbf73d7fd0bdaf95d4e45a11cb77c5bb8dfc8a1ce9b4cb7e7bbf9d55d0fb6ed78afddd8295aedb9dcfbe6af2fdcbe54fbf75dc4ff6218d1b1af3483ae9a6773c2fbd0b6fbcbecc658ffc83bb3f2ff7f77333f4d7c9871d7c59efbfed53a9efc8879a4692acfee7cf8fef9d0923d0bed729faff5b59c60f31fa29ddcb4efdbbabf38dd1d1cdbf066afbeebf7dfb3feaa3e5f63ffc1b717bae557bd69f17dbca0ffdfd5e3ebfedf54e7ffa7fe44963bc7dce7f468d4e4b7b7fdf2affbbb7bde375fcae5be96fedbced74fb99fe4d99e3feae73e4944b7dbf3e71e74cd452a8bb31b66af657c9e7e3abb7d8b09fc17bbff6b5feeb90b7c13bf997be6e7fdfeba79f1cf777dbaf2e7feec1d79ef6c961a85ed88ea595bc07fe6779f72bac2d5fb79bb9fc6e7ff9fde154b1ae96b4621b18bef33c3c67dfdbbf11313fd7f6d0f75cfc5f9b3cd260a7734321a32dea9ba361cb3cc7abe3fd3f4fbfd962e73feffae959fd7b2de5bbf7f6
def card6581 : Panel := ⟨6581,1316,ink6581⟩
theorem slab6581_0 : block 15 6581 (2^210) ink6581 0 4096=true := by decide +kernel
theorem slab6581_4096 : block 15 6581 (2^210) ink6581 4096 2485=true := by decide +kernel

theorem safe6581 : Sound 16 card6581 := by
  have room : (6581:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6581 by norm_num, show 16<6581 by decide,
    show 2^1316 ≡ 1 [MOD 6581] by decide +kernel, ?_⟩
  intro x hx
  change x < 6581 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6581_0 room (by omega) at0 hx
  exact read_block slab6581_4096 room (by omega) hx hx

def group4 := [card6581,card5923,card5171,card4231,card2351,card2069,card1787,card1223,card1129,card941,card659,card283]

theorem set4 : legal 16 group4 := (include_one safe6581 (include_one safe5923 (include_one safe5171 (include_one safe4231 (include_one safe2351 (include_one safe2069 (include_one safe1787 (include_one safe1223 (include_one safe1129 (include_one safe941 (include_one safe659 (include_one safe283 (empty _)))))))))))))

theorem paid4 : rejects group4 9419588158802421600 47 initial=true := by decide +kernel
theorem hop4 (before : Tight 9419588158802421600) : Tight 442720643463713815200 :=
  carry before (d:=47) (by decide) (by decide) set4 (by decide) (by decide +kernel) paid4

end Window.Hundred
