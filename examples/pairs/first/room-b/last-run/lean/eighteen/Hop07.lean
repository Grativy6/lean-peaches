import Hop06

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink709 : ℕ := 0x1db71d28abe76f3e9d2fff1ec876d59ee97ae3d1ddbd3ea683dfef95ff75fdf6accdb9ed1c49faee7fffa8edd097bcffd3e9d7e7241ddbd4ef7c41f93fa93d75547777638a3767ed3bd5dffb4c2b37715ff9e7f513ff1fbffe
def card709 : Panel := ⟨709,708,ink709⟩
theorem slab709_0 : block 15 709 (2^210) ink709 0 709=true := by decide +kernel

theorem safe709 : Sound 16 card709 := by
  have room : (709:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 709 by norm_num, show 16<709 by decide,
    show 2^708 ≡ 1 [MOD 709] by decide +kernel, ?_⟩
  intro x hx
  change x < 709 at hx
  exact read_block slab709_0 room (by omega) hx hx

def ink827 : ℕ := 0x42f326cfeb629a5cf45e99fc3a530ffa710fe34e6146dffefe874beef4f36ddbc5bfaf2f3dfff3f02717fb019dc7ab027fee1effb69be31c4fc36f3fb75c0778e3f57bbaecf7aaf95fa8f258fa67e27d70bfdbd6a4de2cd765efbf9bf8bd70bb9b6bdb7d2dbef37
def card827 : Panel := ⟨827,826,ink827⟩
theorem slab827_0 : block 15 827 (2^210) ink827 0 827=true := by decide +kernel

theorem safe827 : Sound 16 card827 := by
  have room : (827:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 827 by norm_num, show 16<827 by decide,
    show 2^826 ≡ 1 [MOD 827] by decide +kernel, ?_⟩
  intro x hx
  change x < 827 at hx
  exact read_block slab827_0 room (by omega) hx hx

def ink1063 : ℕ := 0x7a07e2e443deffb02c1b1edf777dbcd3f786cfddffedefd77d7fef7d31b9b9ff35f8aa7173297fabc937bbb8bef62f4d57b7fcdf6b937a5563f94396359d80bfeb1e3fe2bf8de47fae7fde7ec1f1f87ff966bb4f165f0715cd8cbef7befc91507c7e1a816316e373deaafcc981adfeaffff46775ff9e730bd9e013cd6fb3b7f6d7dbef7717
def card1063 : Panel := ⟨1063,531,ink1063⟩
theorem slab1063_0 : block 15 1063 (2^210) ink1063 0 1063=true := by decide +kernel

theorem safe1063 : Sound 16 card1063 := by
  have room : (1063:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1063 by norm_num, show 16<1063 by decide,
    show 2^531 ≡ 1 [MOD 1063] by decide +kernel, ?_⟩
  intro x hx
  change x < 1063 at hx
  exact read_block slab1063_0 room (by omega) hx hx

def ink1181 : ℕ := 0x1dde726b5f3c071aa59fb5d4edb370a5ece737f1edfa97f291e1761e177ec2a3d7bcfd471f179c9c1ee6db9771f59b656a5fb530ddb3fd1df4f788bfbedcbb3ef9f79dfb43d62cbbf21ded3cbbf79fedbac3ff1579e97c2692b399bf7941c721edf96d7bf755624ff56daebfcbbf7dfff78d21f5ffa7d4aeef40fc6ecb2384fa9def7c7fd7d4c7cb18e6ead3f5eebe552cff7f57
def card1181 : Panel := ⟨1181,236,ink1181⟩
theorem slab1181_0 : block 15 1181 (2^210) ink1181 0 1181=true := by decide +kernel

theorem safe1181 : Sound 16 card1181 := by
  have room : (1181:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1181 by norm_num, show 16<1181 by decide,
    show 2^236 ≡ 1 [MOD 1181] by decide +kernel, ?_⟩
  intro x hx
  change x < 1181 at hx
  exact read_block slab1181_0 room (by omega) hx hx

def ink1889 : ℕ := 0x18703fe5cfcdc574994516457669f1fa2fc7d2bdf4f167ebca7543f775ef861791ae9a7e5aedf35db0bca71af075bbbefed62fd737d63afccd7fdcfda6f3bb6f4fed87cf514d5d47df58aebbf07e359fef5823f03ebac1faee671bdb7092c1babdf97c88e5ca60e2b7efdeba32319f6bec72df7f6cedffa97cff7361b6fffe74b9b7577b4df5e925d7b2affb7cb762bae1efc91d3ff1f871ebddfed66bbc6beff2d047a8efccf7bdd6c9b73efd6f8546bc8c8cfff47ee0fc7e7d8f2944f9cf57993e4f78776f3d2dfbdbc35d92adff7f5fe7f63aef8cbcd85effbf0b7d36575ef4c3bc9d1f524ffbfffd747df
def card1889 : Panel := ⟨1889,472,ink1889⟩
theorem slab1889_0 : block 15 1889 (2^210) ink1889 0 1889=true := by decide +kernel

theorem safe1889 : Sound 16 card1889 := by
  have room : (1889:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1889 by norm_num, show 16<1889 by decide,
    show 2^472 ≡ 1 [MOD 1889] by decide +kernel, ?_⟩
  intro x hx
  change x < 1889 at hx
  exact read_block slab1889_0 room (by omega) hx hx

def ink2243 : ℕ := 0x7b5ce5181fff8b5d7e91aebed80ea6e7bdfcaa3555e7bd365bf8ff593e83fecbfeddb43cd5feff619d879b3c683a3b9fbbf7b6a87be59eaee10fdd9c9a7f8a7ee2fbea7bc02ebf6becefd7ef1b6f5f6dafe14fc7a1fc097dfa9bd7ee932adf8d1a5bf9d39b5ea6c9edf5bfd1e7adf71f7dc35bdb6ae97f79ee986b5be10a9fd90c15fe3fae2938dcdf12e017bb51adfc50a4abe5d614955d7fc99bfdc337f69948777ab785d75717f6b48f74f2be77d92a8aef8c7fa9ecf62b0eefedff7b9eede7deffcdea570d6f24bb6ff5797edb6debf3ee085f987beef5b3d1adad72b17776f4e4fcffdff2efdbeb6b37af5ff9a4956175d9f4ebfe4afe2af5fead8a3e26972afbffa72d5cf7b6fdea1a3c5dfbe0f2db748fba861f79f
def card2243 : Panel := ⟨2243,2242,ink2243⟩
theorem slab2243_0 : block 15 2243 (2^210) ink2243 0 2243=true := by decide +kernel

theorem safe2243 : Sound 16 card2243 := by
  have room : (2243:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2243 by norm_num, show 16<2243 by decide,
    show 2^2242 ≡ 1 [MOD 2243] by decide +kernel, ?_⟩
  intro x hx
  change x < 2243 at hx
  exact read_block slab2243_0 room (by omega) hx hx

def ink3187 : ℕ := 0x4cafd3537e837ffd1599ee8e7e79f37cce78957ea8de8cbab47cd3fd1bd497f77f77b7e556586fa7d3f6bd94b3dfe1ffdb7339e819bcd8b6bf30be7f56bfd69a72bf83f77f73e9d0f75b7badfdbcf41b1ee23dbece7ed3c33c35fd56f1f5edffc39fe82f9fef3f0f16e0e98abd05cf96473f5554f95ab78849affb96e16e17768fcfd7e6ccb93dbf3bef56775fae746f759773febdd9ff27dd9f3c81ef8abf1a66d2bdd8c4a27fbd7dddc3decc77e3ef56ffd8f1fd6dd1deef187fcffca6c13693d9fbd67e7afa3e5f58c6f4fa76a9e9f1c7b91e1fa78e7374595efbf257cb05d726b87cefd4633ff448bf4fd77d966ddfebbe8be952917b03cc463f7fdf7314dfd3efc523fa59f4fd926628f6e9bbfd5ef9ff35571ef4ec78fc6d9ebff4c893654b01a9b2bab6dbfee5ff1fe9f12e2b5ef5eeff5a36dfd3ebb40e3faa5e3ed91b1e0aebda12dfa9cff397bb5f6edeff3b1c40fdff757d8d15ff3cb3aee7afd3dcdd54115bd6d921daf7a07daffa90d7bf6f5abcfc3cb157b9fef6d3e74738eb7e93ad30bda7d319699c7a65fafde
def card3187 : Panel := ⟨3187,3186,ink3187⟩
theorem slab3187_0 : block 15 3187 (2^210) ink3187 0 3187=true := by decide +kernel

theorem safe3187 : Sound 16 card3187 := by
  have room : (3187:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3187 by norm_num, show 16<3187 by decide,
    show 2^3186 ≡ 1 [MOD 3187] by decide +kernel, ?_⟩
  intro x hx
  change x < 3187 at hx
  exact read_block slab3187_0 room (by omega) hx hx

def ink3659 : ℕ := 0x68aa198c39ebdb7c4b3fb2775eefb2fb1c7f8ffdf4678ab57cfc43fe7bff85ecffb53f6dbff7751467ffcd544ea9ebebbf0357e2fbd3fcf976877bdeebb3a4df6eedbb29a45aa6f4e8ed367f5cb44dbcefeca497bf5b0de9a7dd5dbdfceae5bf46318ea9f6f8db62ffffaff265e16cf3fa9fb83d65f3e083b2e72d9505d3f7c32df27e67fab3b6fb777c7d4fcf2cf5cffdeffdf4ccfb56fc675dbdac3c7ce7eafce7f7f9e6ffc9311d1f74f77f6eedba3d3241dcffb0d717b436aecbe1d9d77d86e11ec56ff9473fbf12bec47cb4fcbb50708c0e2aafbdfd6cbf172ab2ec7f816697add9365e75bf95a954d6fe6cedcb47cebcf665a715eafebbff3f925576c9d5ead715e1de047fcaed7bf6a77bb3fd7eadbe85d9ff87d3a6f33f3c7fdfef8199dd3b63d7ea7126df9fc6737e3afdfd3bffb7ff0b88fd792e47657d2ffb4ea286fb3bfbb94f775edc76afda8f6effb3ffe4fa0cb4ff9afbe64bfd65f40ffc939b67f5af6ff7773e3748e79f7a876df0aeb3d5d2fdcdfbd741ca6e5efb9ffc4f7a7a7dcb1cf3e63779bf656fce379234bdbbebfb03e7bf7d786c70db4bd4cb3fb7177bd19d3f7f81a8b10d359bbfff70e73fdfed565f8f57f3b840ef3cf6e6eb00d88a2f13fffafb3f6
def card3659 : Panel := ⟨3659,3658,ink3659⟩
theorem slab3659_0 : block 15 3659 (2^210) ink3659 0 3659=true := by decide +kernel

theorem safe3659 : Sound 16 card3659 := by
  have room : (3659:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3659 by norm_num, show 16<3659 by decide,
    show 2^3658 ≡ 1 [MOD 3659] by decide +kernel, ?_⟩
  intro x hx
  change x < 3659 at hx
  exact read_block slab3659_0 room (by omega) hx hx

def ink4013 : ℕ := 0x19ed52bd267a7e403af1dc86ddffffd7b72f188d9e7649e87c25f611d5e172e7bced17edd9c1f57ffbc86fb397d7b9e7abf327c479acce9398b4afe99401fd4ba5e913afb38d152edb5d4b6c5dd95b9dcf6e4f617a76d27be769ffdfefe8ebbdeeff8dcbe524f9dffa7cfffed7dce455c1866374cb985f79823ed59c08fe50c8fe62739da7b3bfdcafdd9f6b37daea3cabbb7efb64f7dff8c757e37644537bdf85fd4b8d3abdfdaf3aabfdfbe8f7d33f7ff3b1dedda5d575f78fafb53f8ca97dac3f7fcd9fd5cd3758ed7d472f67f6faffd9763daf9177f78dd578ec76b0a23b3f5b3fcf73d93bbef7c223ffe9c54f9f93ff5eb9bf6fcdcf01df71b5ffb3ea9b7c1fa46f3fed79f7cdb18faa3e5c96ddc7f17ff5bf8230cf96e7b767ea1f92b6b3b8cee50d73e85a3de2f3a2e1bb996fe1702d6f0febcfbec8f7e56d25d76d77fde6f9f6b18e7a1bb7e992c65ef1fbaf2613b337bf9bc2eeef90ffb2df8a7f8efef1d6f7a7def5ccaace6b598fef8a77c55efbf0733f24fe2baea3e0bfee95ac77eeaa05e778d19ae95cbb23fff37dd14db4b5a47fdeddfdcf73b6bdbbb7fd0d69f7f7dbe3bcffd7443760e75def98cef53bb4a77a79fffbd17306ffeddc5a7f6690fccf63eb22dfdb7cf4fb3fa4fe7655fffee375dd4ab7f3cf07bbdff2ccfc9e753fbebff79b1e3cdccf7f1f7bf691f4ff2bdd7fdf
def card4013 : Panel := ⟨4013,4012,ink4013⟩
theorem slab4013_0 : block 15 4013 (2^210) ink4013 0 4013=true := by decide +kernel

theorem safe4013 : Sound 16 card4013 := by
  have room : (4013:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4013 by norm_num, show 16<4013 by decide,
    show 2^4012 ≡ 1 [MOD 4013] by decide +kernel, ?_⟩
  intro x hx
  change x < 4013 at hx
  exact read_block slab4013_0 room (by omega) hx hx

def ink5783 : ℕ := 0x29dd691febe75b4cbf8b7df6ce6dec9da9af9f77dd41d7b95dc55ec0677ffff7d64bd937c734f9709ffeafbe552fdafffb63510fff73ca9b5f16f2fdf0dbbe4fb3fcf7b83a3bdefd0bdadfedcb3f54b91cf9f5ef760d51d275cfccbebe97e6ee5b8e2918fc2dfed5d4f6af9f5f614cf75a9c5f35cda9dd58ec7b6b50dd7be75c13e537bf965af6bff95b222ade878ad293f2b97a1261267d4fddfdfbbecffafc500fd1edcd14cca5c17d1d323cfe8e5e1d41d68aeab9fdda09176156ff7edebdf992eff4ffe15f955a06682b52f099753fe9affb5c7638cea5fa3d7f6afcfe6dbf6b3e8b10863fbedef7dc76ba2cbfa6a9fefbb68f7c9dea39abadfcf7f6ce73faf5ec7c63bd3df5429a277e420c7ecf2df6f6a5a7993ac3ffef19b6f4789ef9c6afaff93c7bdf63bedf048dab97daedeb6ff7e7f96ee755de9efdf765efefd07abf12ad9430ef50fd1a4ab76aaf0aed5f73ffc9e9cbdfdcbfdcf0b87cf4c5fa54edabdd06fb1bdfbbb1e50f65f877f3bdb9dfa2fc03ffbe6f6762afe17dad7ddfd785a3f3f3d227fb637eb762f399d1c9067e7eeabf7bbfebb37f624b796bcdb1cf9fe89f6f7fec7fdbe4f7636f3f5fe3971ef59f5fbc667fdd6ff4b3fffd8ff865ee5edbaa191c413769973b5d9fcacbad2f79fcebf9cfe767ddd98d774eabceffebf6ab8f6d87ff5eadc61afe5b575fbfdb5f228bfa4128b3e22b47d276fe915b7bf3aba6165fbefe1133dd4f631255b9ca5ee7ca6fe6f2bb70439f727ccbd1e9b366db09c49ffdd9cf84bbf332ab7fbda7ca5ff3fa7bbe033cb55b6bb71eb67fed19dbeda37edb633dfc77e7735d72dbabddb4bf1b5fc2faf6f5ab355ae6dd9d08e9bbe7b9eff265e69acf76ffefa518cd7fffd5f9eff56e6920775fe0e1fd897bad347fd5b96904c4bbff75bef98d79e767f3377a3fa9e92c1b9e4cbde57dcfe557f96adda44ad7cbea9ebfa799797efd2776ffa9fbb331f71ee767f7d6eadd7fb97ff27e4e3b7e7fbfab709da609effe
def card5783 : Panel := ⟨5783,2891,ink5783⟩
theorem slab5783_0 : block 15 5783 (2^210) ink5783 0 4096=true := by decide +kernel
theorem slab5783_4096 : block 15 5783 (2^210) ink5783 4096 1687=true := by decide +kernel

theorem safe5783 : Sound 16 card5783 := by
  have room : (5783:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 5783 by norm_num, show 16<5783 by decide,
    show 2^2891 ≡ 1 [MOD 5783] by decide +kernel, ?_⟩
  intro x hx
  change x < 5783 at hx
  by_cases at0 : x < 4096
  · exact read_block slab5783_0 room (by omega) at0 hx
  exact read_block slab5783_4096 room (by omega) hx hx

def ink6491 : ℕ := 0x5ed7f3bed6ff4df67d7bc796f3de885efdddb9e5ec3bc977fe9a9fb9be2ebcc15bfd9b67dd6e3f2fef5bb1dba4f7cd1c13fedaaefbfe9c7afbffa8f1b27ef7fe5c1b876db7d4d5b6d353dc5ff6d5bbfdb4ca347d6cf75ac5ece380f007c3eecfa9979e5f5b3f6f7b2bfe6ded3f67ad66fbbce3c57be3fd7fea37e6743b3cbbd9afb3d799ec2e273fd9bb99eebdf7ecf8998d60d97cf67cda77ec876fbb5dbefba4bff6b37ed3c6a7ffde3c3ffacaafe5257b3c8fa5f9b0ff89f6959d887f9f5f297ac5dfddb03acf8f9eff694ceea2645da9ee8fbe9ec9ffddff6feb5b6d05d353dcf7bfdfe9fd1ff57337a9f56dd0fbf4ebbd5876eb79a5b6e9927a63978cad3f7f3ffdabdb61bad198ebf57ed773654fd5ef921659abe3fe63be6386f29eed9dedf6f74f13cbbefffd665bfdb9fdfef89c5eeceeaf7ffce74b73f88bc5d5ea9bf86f46affdf2f872231fbe3c68135af3daf97399e1e8bf75b7ac3b4faafef93766bba8e656e6eaed7366ddbd7ecb307e679ef7d26551bfc1b67ac383e21cb1d72d798af7fbc47df14dfe5e7c7f86ff7debce96fd6d7a9e1d7937ff9bfa75b5eafcd5fee4c5ee9d7ff95938b171be9bf518df500fbeffd77e3e352b3e3dce9e7536dea7bf71153fe2956318fa1779c7f2712bdf83f067b6fe5e6d8a5dbbbd6afcdaeaebf9e77e2f853e730c7ccbeacb8e3cb7d36afc9ae7b5ce7bdbf5f73abd95e7dff61e373ecb0c2b675e1abff7f2ae9cdc5ebcec7a6b3eb2f1becbffef5ecb90927ba6b95fd9fbff72bf6df697bdf82feb85b6dbfda777fed27dff9ae9f32fdf7feb355b6bab87dc5e3927dae8dd866beb24f3cd6b1ecbe9319fce6eaffe3f6776e0e36de75cfc8f7df0dff5ce4bc55ebcd661b5dee8bafafb7df934d93752ffd7dd6dfdeeabdf435bd73ab4b2f3f0ff7c56d487fce1a2c32bf779aba8de6c55db26b1ecffbf37e3f6beb3bfda3dbefaf3df4be7675bedcefdbc5cdca9f0ffbfa36bc735ea67bb6c427ef6b65fbf4fd3f3eddf3b0abcaaf4ffbd176fd3bebae1fed0f3afd699f5264b55907a7bc615a78c4fc713bc708ffcfbb83d6c3fface4fa8cfba11ffc5e745a671bd9ffedfabe87efbab79db04f9707cf7d9dbf3abacf54ed18f84fe35eb9b3b7
def card6491 : Panel := ⟨6491,6490,ink6491⟩
theorem slab6491_0 : block 15 6491 (2^210) ink6491 0 4096=true := by decide +kernel
theorem slab6491_4096 : block 15 6491 (2^210) ink6491 4096 2395=true := by decide +kernel

theorem safe6491 : Sound 16 card6491 := by
  have room : (6491:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6491 by norm_num, show 16<6491 by decide,
    show 2^6490 ≡ 1 [MOD 6491] by decide +kernel, ?_⟩
  intro x hx
  change x < 6491 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6491_0 room (by omega) at0 hx
  exact read_block slab6491_4096 room (by omega) hx hx

def group7 := [card6491,card5783,card4013,card3659,card3187,card2243,card1889,card1181,card1063,card827,card709]

theorem set7 : legal 16 group7 := (include_one safe6491 (include_one safe5783 (include_one safe4013 (include_one safe3659 (include_one safe3187 (include_one safe2243 (include_one safe1889 (include_one safe1181 (include_one safe1063 (include_one safe827 (include_one safe709 (empty _))))))))))))

theorem paid7 : rejects group7 164249358725037825439200 59 initial=true := by decide +kernel
theorem hop7 (before : Tight 164249358725037825439200) : Tight 9690712164777231700912800 :=
  carry before (d:=59) (by decide) (by decide) set7 (by decide) (by decide +kernel) paid7

end Window.Hundred
