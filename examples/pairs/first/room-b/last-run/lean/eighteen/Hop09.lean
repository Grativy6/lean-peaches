import Hop08

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink641 : ℕ := 0x1422adbf77ef4bf66bf8f6e70970cf5e9e5d7aff3c33f57fd27f4b5e253a1d3fecb7e4bf76fd1b3d8b2dc42dd5fa3b50bed9ecf1a3e76fe2f7b8c16f6ec25bf03b777aef4cdd2ee775af7b82fe9a15f56
def card641 : Panel := ⟨641,64,ink641⟩
theorem slab641_0 : block 15 641 (2^210) ink641 0 641=true := by decide +kernel

theorem safe641 : Sound 16 card641 := by
  have room : (641:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 641 by norm_num, show 16<641 by decide,
    show 2^64 ≡ 1 [MOD 641] by decide +kernel, ?_⟩
  intro x hx
  change x < 641 at hx
  exact read_block slab641_0 room (by omega) hx hx

def ink1409 : ℕ := 0xf622be16df8d59f797fffba8c59316eff72cef2f9f1e6537f6a2beff49e7ff72feea597fba865dc5b1c936fffb5e8ae759e49ebd6bdddce72c7d2b58d5ab5df44d7fe8d56ebd30cfc72645d06d8abbca9e767fd5579feaf7bb1dee6afbbd93bcd68bf7efdcf37f655a47ceac37d3fcbd75dfe7faef77e9f974a8b5f3d7db0bdf7fe3ef1cdeaf7b85fc27e98f775f8d99a5ace7d5bbe790e0c2983676dc7040fb7bdf5a3d35ded703fedb66977fa7033e
def card1409 : Panel := ⟨1409,704,ink1409⟩
theorem slab1409_0 : block 15 1409 (2^210) ink1409 0 1409=true := by decide +kernel

theorem safe1409 : Sound 16 card1409 := by
  have room : (1409:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1409 by norm_num, show 16<1409 by decide,
    show 2^704 ≡ 1 [MOD 1409] by decide +kernel, ?_⟩
  intro x hx
  change x < 1409 at hx
  exact read_block slab1409_0 room (by omega) hx hx

def ink3457 : ℕ := 0x10cb8717a859f68d15cefeeffabb0b39b3bcb7d722ff1be62693cfebffd756f5a78f7f38ecffe7ed3f2bc57facd6fa9dddeaab6ef7ecdddb7af56ef7d1a8bb8efceb2f1e64ebfcf30668e577dd9fbf88bf5f7da9fffd2fbfd7773623cd7e6f567e263ba85eddad2ee67415ac6f8f9b7dafef10fa3a317c7d7dcdfe94ebeefcc523eb8d63dffae2fff53feef7b7b7f656bb787567daf3ea7df9c1f31c956db73ee0f74ebdaf8467f4fffb3963b1e22fe775eddad7eda46e9a39e93df3adfc86bc4c9deaf7c5ef733a73597d125ffe3fef743fb93ad7baad19ff43f0b9dfbe9508e7ffbc87071fd1c3fe8f0ff6b373385fddda8ddddb2b1bec67db2117bddbc03f7ff5b9befb6153cda33a9aa3d6213e4efdb06752de17bfcb5bfbb31fadbbcaff1f5e29b8edacf7dcdbff9937d0a5e942f55fbbd6310bdf6febe35e97afaf2eedbee5dfccf30bfdf4d7fffdb3fb36ae0f7cee5f127a1df4fd6679bf9ffbf7016adb5f7f3a6baaaf86eb3f5bfdf9fe67c7f34f3f5a0a6c7edcfd40e6fd7ed7dc2f250babc55de56dfb533bd17fcca7885df3f19bdd7c15ace5fdb7edfff2df7f4df63cb98dfee0ffe7fb5ab18ef6df117b7
def card3457 : Panel := ⟨3457,576,ink3457⟩
theorem slab3457_0 : block 15 3457 (2^210) ink3457 0 3457=true := by decide +kernel

theorem safe3457 : Sound 16 card3457 := by
  have room : (3457:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3457 by norm_num, show 16<3457 by decide,
    show 2^576 ≡ 1 [MOD 3457] by decide +kernel, ?_⟩
  intro x hx
  change x < 3457 at hx
  exact read_block slab3457_0 room (by omega) hx hx

def ink7297 : ℕ := 0xf68bb67fb7ffc866fb5a387fe73d77baebcafea55ebefc6a773f3bb38aad44d07fd8ffbf7e7f75cdcdbf88d83740e8ffd25d4703f5bc5abfbe3d33166d79bad02c68db97bd2ffd550729bd69f55beee8daff28faffb6e60fce3647cf8d5ea320fb335a0cf4fb7cf7e7dfc0af54c2b4ffcf7899775c784f9d7fffdd4d0dfde2febf2b7fc01e73adbad6d61e9afdeb0f2b9bde70ceb57aef21756ddfa06bc3bbd71ecbd4feb7f2fbde70f3e7c9e8c7ec22b87bb6f997e78d0a69ad474d28eeeaf43c70bb76bf95d6233afdff14877f2fffbabd8e6ffadcfa3cef7e1dfdeded6c64bfb2704b1fcbe666d5fd5ef04dbb665d5e8c5adf3dc751a2f7e24efb303eda71eb1f163e19f57db9f7f4fb6ff9b9f6aede3e479bcbde1bb19fcdf9ffce0f5359bbdbdf857ba0f6bddf3acdc5f339924cb9febfb9adff9a98ffcef7615d7635d5c56e4ed2fffa666c3d3b97f7d3dc3546fbebc7dd017c637fcbbfc397dcf7e9d6d8adb97f71b8bcbb8ebf8fc9fdfe717f5ba153cf87abcef136ca31fb7dee6439b5e5ff7d78d7bffb6faddffd124dad99778c7d73ed1eb5ef76df732b9d65f5aea14676f4b8f1d785e78f1b48f57acf7feba7bdf5bdaee3479b8ff68555f77b767f5675d3d7fe7fb5ba3eb5772f777be3feae7de4fe5c25ffc9b597ee7b09f5994adfd7e7ecdde7fd5f1756df7b5b2dfcfbbdddbd5fa746f83ecff3bbb3f99af78eff7adc9bacbf2d1f74c65e4cb5c8fe6de597cf3f7429e5aa525c0b2525d0f7164a17973fbfaafabfb4f9b7ffef7b1754a717fb457ab9eeea5f4b5bedf677beeed78dffdf4cf3ba8b72e396aa398fe77537e55757a77a46c7bba9db3f73af1b098ddcd715f77da76a9932cd34da1dc9806f6a9eabaa3aedf71b697730cd23eaa7fb1b4463fe37e910feaac5e7fcdbf53bb9df47c37cf984abbff6daf74af0ee2efa6cfe45a492e17f7fb97fd89379f5f5ae1f53f9e47a26ee96de93f317d6a79ff7cf7d34fcf3f615e3917c3f6f2f277b77d1efff6fff9c87fddf7d5287bfcfafaebbaf1fbfb7f7dc1f19422c2c0f713b537a7fe9adef97fff78b67f474cbbbdcead8de76a77effbd62fbff1df7ec3bfcfbd1baff046f6f1b7cfd153a3feadfb6edfc53ddafef1f57e3feeb3f16ffa71edb7a5fa082e6b9f1bfdb75a7bb9bf7e9b357755137bfbdbc17f27df77effa79d7f399efddb5ebec078d663758d36b89b0f9adadd5deeff28fcfb2ecb3bee9fbf5b6e9de5fdf378f5e65fde5535cd579fbdfcfe3ecbe5f356ee6dffb0236bf7
def card7297 : Panel := ⟨7297,3648,ink7297⟩
theorem slab7297_0 : block 15 7297 (2^210) ink7297 0 4096=true := by decide +kernel
theorem slab7297_4096 : block 15 7297 (2^210) ink7297 4096 3201=true := by decide +kernel

theorem safe7297 : Sound 16 card7297 := by
  have room : (7297:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 7297 by norm_num, show 16<7297 by decide,
    show 2^3648 ≡ 1 [MOD 7297] by decide +kernel, ?_⟩
  intro x hx
  change x < 7297 at hx
  by_cases at0 : x < 4096
  · exact read_block slab7297_0 room (by omega) at0 hx
  exact read_block slab7297_4096 room (by omega) hx hx

def ink9857 : ℕ := 0x14b69ef19896fdf56cf44fb7f9edae539f37c6af63d5f279f73ff05abce4efe7fa9f5d3526652d7f2ea720db28aaabdcd2f834bb1426714fac7df6ed3b3befbd21ef97f6d3f625d17fbdf7738672dfa657373d6dbcffff59bfd6f02ffbd73cddd5dfff78c17377ccca5bcad8993d7baee9968b7f4fe779cd05a91595bb4133ca9fa6bcaeb79e6bdafaaff8cf4dbf0dfff00dff39f408f3797797fbe857fc75985e9cf05ed5cefe776fdfb6ea9f6c55f7bdc5fcddd15b1f3e6307cfbef27dfeea75fdbeb67c74f62afafe4bfee3b5e96f5bbb4f122a1dbbfb8ded7f3fb179cdce7d0ce87cdf3649b90adef55fb5ea0af2fff309febb7beeda9f8fc569f5b4febe8dc7fa7677b5ed74fdbffd39d95cedcf55ee49fc673dadf38fe44edfe50fd87eebbffbfbded6a7739d727efef7fbbbca3fdf7fc900f87da6df4efbb3f7d59eafb49f9d9cf7c68baf5fdebbf8e9f799f7bfba7079dc4e7cfc7e4ebf2997bc88377084efa9bdd7a8492d12f1fbe7db49b7e51ccfb4dbb74a6ec175b34f6ec431e2ff7f7b5e54adfffe9e732edfdbe588eb4f24e6a462b6af9d93cfd9756ecf94b7caf7966cb5ff5ae64bb5369e1bfdfe749edd4d8177be3cdbdd77a771cb5dd9feb2c6bfc4cdafb57afdd3fbb69e13f662fcf4ff47715a9f2afff8fe9de9adac89f6671ba1fbb7f65a4efe59aabdfd2677346faff1fbedc2cc21b389184992e99bfd3efbfd974d1f755e4efddf82b79b2c78afdf0c79c35fa6dab376339ffd6fb33ff9315d8cf58d56df9bdf6b5b2b9b41def71377e0eaf5971fffbf5ab2f63b8752eeff7ab8e3b437fb3c5fc9973dadbe7781b6c6dfbdacba58d7ddbd5cadff2be87da9db6b8ffe6fcb7ffdd5b70f9bebd6fcfbae5dea8ebd0b170ffae7e5ffefdd26df941773f5bef7a63edfec51edd66fb37da7f2c8fee6f3fdf19baeeaf3278f771a82aaee3f7764f69fe7de42b32e7eeef9e45b9effdd37fd61c565ef3f13ccdefda19452fc4fa3327f2a5f4f4dfe7f15fef963b7ed59ea3bc7d1bf276dbee7c9f3e3a9fe79c5f7f7a4eb3ac674d1de9690df59fe09f5f253ef35eeaffa9b3bf7b76defd595cbefee37e1fd2fcb657d76f8eecf9a1ff7e88f3ebd756f27e997dfbaffb309325f6aa77abf6f72f7bf9ecfbf4796befaf8b6be6df1bf5d76875bbeefcf5776863b938b4ff7fe972f435ff345fbf6ba89edffe670cff764c1beb83d72269bbb5d1e518eae8549b7e4151ca4eabb2e999ee387dfa29ef24fd441d6f83fbffbd3525e7d97bfb5dc199226a99b9ce1dccf73ed1c7ec4b4f7e26ebaec78f73ff7cddc7311ff454bde3e7660afff4ce736d1cf5f573ea367fd74f7b5dceccfb7bdda7cb6ef37ff832db1de5fd66f6ad2f7b5b59e28be94eff19db9bf7bcb8a1feea0ff8cbf99a3a3bf9b23bcdf9af7dcaabdfa3d4fffa69fe415ed1f3bef9cdbedc7d2c533f2eedf07febeffd435dbe78ecbe9d6be7edbef96679e75aff2ff0b11fc8e567a1fcd2afb5b80af29dccb697bff157a6c960ed89f4f774dad7adff6dae479c67d9f77753dbbd4af977ccc8bdcfcdfb96b4e421103297bbf3dde7ee4b65f6be8f6f9bf3d5c5b1bde3a5f2663742f5b3bbf45bbb7d711ef6746f72d15ccfbbc5bb6af5fa73fb1ee561e7f2cbbf3f21b7a7a253f65cf15d75ddc0d35a791da7773fba7e6a724d6ffdf7b997fbb733c9ae6af65efde78a6e7e1bcff55e0c3eabe39bfebfd787cf59ffb7
def card9857 : Panel := ⟨9857,4928,ink9857⟩
theorem slab9857_0 : block 15 9857 (2^210) ink9857 0 4096=true := by decide +kernel
theorem slab9857_4096 : block 15 9857 (2^210) ink9857 4096 4096=true := by decide +kernel
theorem slab9857_8192 : block 15 9857 (2^210) ink9857 8192 1665=true := by decide +kernel

theorem safe9857 : Sound 16 card9857 := by
  have room : (9857:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 9857 by norm_num, show 16<9857 by decide,
    show 2^4928 ≡ 1 [MOD 9857] by decide +kernel, ?_⟩
  intro x hx
  change x < 9857 at hx
  by_cases at0 : x < 4096
  · exact read_block slab9857_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab9857_4096 room (by omega) at4096 hx
  exact read_block slab9857_8192 room (by omega) hx hx

def group9 := [card9857,card7297,card3457,card1409,card641]

theorem set9 : legal 16 group9 := (include_one safe9857 (include_one safe7297 (include_one safe3457 (include_one safe1409 (include_one safe641 (empty _))))))

theorem paid9 : rejects group9 591133442051411133755680800 2 initial=true := by decide +kernel
theorem hop9 (before : Tight 591133442051411133755680800) : Tight 1182266884102822267511361600 :=
  carry before (d:=2) (by decide) (by decide) set9 (by decide) (by decide +kernel) paid9

end Window.Hundred
