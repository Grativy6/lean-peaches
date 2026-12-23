import Hop02

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink173 : ℕ := 0xaf3f483782bcfeffdabfc8ffd8beffe42094b6fe37f
def card173 : Panel := ⟨173,172,ink173⟩
theorem slab173_0 : block 15 173 (2^210) ink173 0 173=true := by decide +kernel

theorem safe173 : Sound 16 card173 := by
  have room : (173:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 173 by norm_num, show 16<173 by decide,
    show 2^172 ≡ 1 [MOD 173] by decide +kernel, ?_⟩
  intro x hx
  change x < 173 at hx
  exact read_block slab173_0 room (by omega) hx hx

def ink947 : ℕ := 0x368be266ffdb7636b7c344bee6dadfcdbe0dc37fbf9d53a9edeef72df5afbf3ff7c1367c56f578392b16fe5aefbef56bd2ed253fcfdfb5b373acbfd0cdb67137703ff8ff20b73bfd415778f9fdffdf9f737cf334f543bfb36d268bdee33e6b3bca3a34fef19fffa33eb62abcfff6f74fd1ee1fca5bfbe
def card947 : Panel := ⟨947,946,ink947⟩
theorem slab947_0 : block 15 947 (2^210) ink947 0 947=true := by decide +kernel

theorem safe947 : Sound 16 card947 := by
  have room : (947:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 947 by norm_num, show 16<947 by decide,
    show 2^946 ≡ 1 [MOD 947] by decide +kernel, ?_⟩
  intro x hx
  change x < 947 at hx
  exact read_block slab947_0 room (by omega) hx hx

def ink1291 : ℕ := 0x719faadb7f1de9bd671a6fe4d75f55e6ffbf50b8c97bbfa6f7f09b3cc66cceb059f084e783ef7ea95f3add65d47cd9dc1fd97423ffaff5f7c7efebbd6f7857aff9ffd3f7a373a34f778ec5f97ce5e51719d60a77067ff3f46ef9fd3c7fbb7636a87a80b65ef0e74ed997fcd6bdd3d7b16bfef58d7ff7d783e9687318ee72fbf7be9ef0d7e6b86f36bd7279f86f7a8f6f3772edc2eb7f523feeb76fd3d7b7dafbf77
def card1291 : Panel := ⟨1291,1290,ink1291⟩
theorem slab1291_0 : block 15 1291 (2^210) ink1291 0 1291=true := by decide +kernel

theorem safe1291 : Sound 16 card1291 := by
  have room : (1291:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1291 by norm_num, show 16<1291 by decide,
    show 2^1290 ≡ 1 [MOD 1291] by decide +kernel, ?_⟩
  intro x hx
  change x < 1291 at hx
  exact read_block slab1291_0 room (by omega) hx hx

def ink1549 : ℕ := 0x157f5fe62ffdeaaec9a7bb58ff6ff7f1faf4267f16d97cd7525fff6ce441d5ebf59d5d7fdaef2f7bd4f48ff63f660c36f5e41d877bc2d2ffe0865d52d2c646bff0cf165ff4c8174dde68ffead791bbdb55f1fb0fe5ff57fef8aeff2d31df3dfe6a2915bfdebefef5e35b896f2e4e3f926effa6b7e9bf6f96536d8f9d5e3fbcf7fefd677dd4eae993f757a79193dafe583984f2c9196395da2dfa725a638b574db7ab694bfe254b2d6dabfb5df565c8f877ff9f697d2e2e97b0dfc6c2fd29ae7df796
def card1549 : Panel := ⟨1549,1548,ink1549⟩
theorem slab1549_0 : block 15 1549 (2^210) ink1549 0 1549=true := by decide +kernel

theorem safe1549 : Sound 16 card1549 := by
  have room : (1549:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1549 by norm_num, show 16<1549 by decide,
    show 2^1548 ≡ 1 [MOD 1549] by decide +kernel, ?_⟩
  intro x hx
  change x < 1549 at hx
  exact read_block slab1549_0 room (by omega) hx hx

def ink1721 : ℕ := 0x9cde14675dcfae576f6cdd2fb99fdde5cbbff609e4ff430feae3c8fbd3bccdf32c9b47d75decf7bd345be9f99fa32f7ad67ddb7a7f75161c7edaac2bbb5e7edf47d9ff73b7fffc3f7ed19a6ab9ef75ebfdb7af5f7c1f7d9f2f386736f757769df7f3d96e7766f4f36df65272ba7e7bd8fb4e7a3c73cff107f571be6b3b59e7af5de8bf16f3525fdc439ff9c3dc78adcef82dbfec6b2abfe6d279f0f34b36cff3c7dbff6d8bdf9f8e5fee1d137b76f5edc6364e7f4a573fe9fac7bb02783352b9d0327f75fef6ff8b7fbd9f7f0b872fadef77bf5189ef7e
def card1721 : Panel := ⟨1721,215,ink1721⟩
theorem slab1721_0 : block 15 1721 (2^210) ink1721 0 1721=true := by decide +kernel

theorem safe1721 : Sound 16 card1721 := by
  have room : (1721:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1721 by norm_num, show 16<1721 by decide,
    show 2^215 ≡ 1 [MOD 1721] by decide +kernel, ?_⟩
  intro x hx
  change x < 1721 at hx
  exact read_block slab1721_0 room (by omega) hx hx

def ink1979 : ℕ := 0x40e2bc8fb8a7eeae7b0eec744df27fb3d84dbc50cab9f93f5d6a9bbff998fbd917e243a99dada7cfb776b2d2dd364b5f37e18e5b6fbb7fae90ff734d71ff71ed7f7dc7fe58d6fe0f2dfffca5dbfff654c78f8f5fb25cffb5b367fba19fd2afb61ef8dcb61c61dbdff09ddead175775d53fff948bbd67ddf9b3b9ff21bf7efb997e5b2fcda7d9a1fffda3de53bd76a6bfde78cfd4e73f3fde459f3bbd8242edd8f7cb4c341b7e5f1b07f7319f5bbd90fffe6f1f8e993fcf7174de8aaadce57aff966fab24cf9fe0da6db32f7778dcfdefd8a25ebfb33dff94ffbd3fbee7b5f5f3ffcea3f791fdefde25eb46dde67fc3dab7ff8933a771ff7
def card1979 : Panel := ⟨1979,1978,ink1979⟩
theorem slab1979_0 : block 15 1979 (2^210) ink1979 0 1979=true := by decide +kernel

theorem safe1979 : Sound 16 card1979 := by
  have room : (1979:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1979 by norm_num, show 16<1979 by decide,
    show 2^1978 ≡ 1 [MOD 1979] by decide +kernel, ?_⟩
  intro x hx
  change x < 1979 at hx
  exact read_block slab1979_0 room (by omega) hx hx

def ink2237 : ℕ := 0x1b68e871963bdf716bf64013ef3def732aceed61bebd6bbf778902429f7e1ace0f3fe9dda7dfe63bd5beebe6eeeffdfe1bfe6d99f33ffb5fd76fdb365febbdcf4b16d76cbdbd1bbfcabbffbd9f6bef50c98d1fd33e3d75c352b1f7f6d7fd1bdf85ffbfff1e4559ddcc30f7d5bb9ee45bfeed6ea4fdd8dc92984fdfff3134df65e487dcddbfbf737fcdcf5a7cbe552ffc4d8d353cd6bd43eb9c7d5d357e7f6ff7dda98745e76d6ccfefad257ee3ffdab186af9ff9dbcb784aef7536adc265b3a52b2ad8ff8ec74745fb56e0081ecf45e89bb7f768b1ff7bfbd18b7d0e4d9f93bd027fd2a9feeef96058dd9cf59e0cfbd8fa38dc3dea51edfdb6e1f8cf4b4297f9ffdffbccfb5bdf0573fbdfe73bfb49bf49d3d49947dbb75f
def card2237 : Panel := ⟨2237,2236,ink2237⟩
theorem slab2237_0 : block 15 2237 (2^210) ink2237 0 2237=true := by decide +kernel

theorem safe2237 : Sound 16 card2237 := by
  have room : (2237:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2237 by norm_num, show 16<2237 by decide,
    show 2^2236 ≡ 1 [MOD 2237] by decide +kernel, ?_⟩
  intro x hx
  change x < 2237 at hx
  exact read_block slab2237_0 room (by omega) hx hx

def ink3011 : ℕ := 0xdac37cd02cd5a7fe51de95a419bbdfc67d6cb9aff2c537d7dae3f675f4fe0b598e5556d02c5eaac8b7fd9e97dffb4ef75f5f150cea37b0edf3b7d7554db6f7ff8f71deaf776eafd57cadbb97c5d24fcef5ff29e68e6dbebe56a9b4dfbae94be84b53c584ef5651ee17d7ed4bfaafd6ff7897d97424b5e9bdb6c3e8896cc7e5fddefeea78ffd1f67d66fcc0ddebfc2ff97b2f95effcf89fb9aae6b7edc8df6b3d23bc7fa7937b4fdbaf8677ae24f3e7577f158e31b5eabb367f5ef1ceb6db7b776052dfa63df2fe3695b432b9b87b669ff7d7f575783dbfaf479316be6a5ec52dfb7ebcc9d2bf1f2ca5fbff3cefc3add2bab5399d57cefadb2bbdae2d680d706c9edf37c5fe8bd96bf70f5bdbffeda6a93ff1ff5dbdacdf5ff7d1c42c1efbf9acfacadcb2def8cdbff75ffda3dd07f6ff5fbd473fffaa75758d4f713967e95133b171137dc7abe7cdfd655f95f94fcac3df3a8ee7e4ec1b494f5e4aaacf5fb4ae5f9cabee3c7d77f956ed91077756abadebffeecba1ed3b76
def card3011 : Panel := ⟨3011,3010,ink3011⟩
theorem slab3011_0 : block 15 3011 (2^210) ink3011 0 3011=true := by decide +kernel

theorem safe3011 : Sound 16 card3011 := by
  have room : (3011:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3011 by norm_num, show 16<3011 by decide,
    show 2^3010 ≡ 1 [MOD 3011] by decide +kernel, ?_⟩
  intro x hx
  change x < 3011 at hx
  exact read_block slab3011_0 room (by omega) hx hx

def ink3527 : ℕ := 0x5cb7e3fb09cbfbefaf756d7fe6ffb3f6fb97dd67451a8261defffff9e7a352fe6fc7cfbe93e8c3571f5fc12ab7bb7f1ad8cb646fbddede0b58ef7499e237df2de9ef3b79fbcc5d2e5dfaed6eef56ddcd7b7edfb19e95bddf6d9a7eaac76f75392ffcd3e8f99432c67c6fee5bf9dd13f4f875e73ee7b32f76bfcadda76bbb8bfdb37715df4f73e5b9c57d7cd7376fe7b6cb9cfff3fbffde3a3b28bff7d7bf7edb732273fd65fb757b6dc01eb89e7b1f7c3be9a2dab3ff6fb8b77bbe76feafaa2335fa383e37f7b97dd21c995fa38be6aff75c78fdbf53f3f6d9de2c23f9fffabbc915bfb8b69da9971e7443c27e2efbdced5dee37b8abcbe86f1f54bbea5d26edf7ebaef3ef097899eb6b39e6bdaaceff97c3d95eea3da6becedb4d9d66ffbddfafe4da3373359a797a75f5b5bc9b9bbfffe9fefed6b3bf49d7c34a8b7fb3307e9f50f05fabdebefe302bfbd57276d92c3e4ddff076d11e5cea130d2f3fdc3f8e976fdd13efd9f56eefa78b46f665afbfe257c6e34fdd67ea5bed276433e7abe57f0865d597fd7eba4edb4093be50fa6dd9f593a9feab4bffb3a7aaa2fbbfbea5efbe9e2f737da8fbd73da10793fef6e52f3e37dabfbe57e7d7
def card3527 : Panel := ⟨3527,1763,ink3527⟩
theorem slab3527_0 : block 15 3527 (2^210) ink3527 0 3527=true := by decide +kernel

theorem safe3527 : Sound 16 card3527 := by
  have room : (3527:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3527 by norm_num, show 16<3527 by decide,
    show 2^1763 ≡ 1 [MOD 3527] by decide +kernel, ?_⟩
  intro x hx
  change x < 3527 at hx
  exact read_block slab3527_0 room (by omega) hx hx

def ink4129 : ℕ := 0x1a3e3e79bf8674119c3eee8b22ffeb7d7e3beff75f37db7c9e34bdfde875fdfc3d75b5bbdda439bafc6b047f89a9795d07de42defb3db5bd059dfde7efeef89d5fba3f99ce0d9e733e5b3dfefc7fbcdb5fcc2477b969bc5c14eb1a19e288c39f81f1a36fac41471872b6746eadbefb1c7fa561fc1de6b03dd7df1ff7baf71d5d86465dd9979df1f1ea7ff6a6bfcdb52bb35efa5f50593dda695bff2757ff7e2b77abdff10bb59947db9db7356d737bd683f9f5ffced5c61e357bbf73a86eb3b9fdbbb5336dfb39b9fb6671f593f5f7d45ae583dde3bb614deff9c63f93f166daadcf59ebdac8fada1fb4f8da6fbfddef2ade6fbe8cbda6ffcb97e7b27df866fd6ec3efb29d9aa228b5f13657d3ef146d8737f67f7bcbfde7fc6e5acf7f29f83c5b1d337dbf26e9ceeefb96fd663bd5df9ff394faaeade7b5beb6be4bb261fd5cea29f61674d8ddddfe3b8d0f08d5beebc7d79ffec6bcffc27f8be1be5bdafadbe9dce4d82775764b9fa569faff55b1ff3fd6b9f1f69b87078e1efe29608e3ed638fdd673b58e6c8e3ffa36f55e78fe76bef3707fb8faff979667ee36e07f79f7bcfc36723ed35fbe6ed76ae03bfb7ff0b6f4b6b99ea07a39bf67b7cab80892a7de9eda3a5e8e3b55e35e6b1698f79dd36ff20b2d6fd8fa365dd511ae7a46eb54bc6af361fbb7df095defcd8fe77c560ecde766ccd436ffdfbd27ada9ddf6f8631ee27b7ff
def card4129 : Panel := ⟨4129,688,ink4129⟩
theorem slab4129_0 : block 15 4129 (2^210) ink4129 0 4096=true := by decide +kernel
theorem slab4129_4096 : block 15 4129 (2^210) ink4129 4096 33=true := by decide +kernel

theorem safe4129 : Sound 16 card4129 := by
  have room : (4129:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4129 by norm_num, show 16<4129 by decide,
    show 2^688 ≡ 1 [MOD 4129] by decide +kernel, ?_⟩
  intro x hx
  change x < 4129 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4129_0 room (by omega) at0 hx
  exact read_block slab4129_4096 room (by omega) hx hx

def group3 := [card4129,card3527,card3011,card2237,card1979,card1721,card1549,card1291,card947,card173]

theorem set3 : legal 16 group3 := (include_one safe4129 (include_one safe3527 (include_one safe3011 (include_one safe2237 (include_one safe1979 (include_one safe1721 (include_one safe1549 (include_one safe1291 (include_one safe947 (include_one safe173 (empty _)))))))))))

theorem paid3 : rejects group3 219060189739591200 43 initial=true := by decide +kernel
theorem hop3 (before : Tight 219060189739591200) : Tight 9419588158802421600 :=
  carry before (d:=43) (by decide) (by decide) set3 (by decide) (by decide +kernel) paid3

end Window.Hundred
