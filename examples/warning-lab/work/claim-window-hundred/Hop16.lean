import Hop15

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink179 : ℕ := 0x56eb0ff88fe1b7a28ffdbe236bca77f3d9de3b8efafbf
def card179 : Panel := ⟨179,178,ink179⟩
theorem slab179_0 : block 15 179 (2^210) ink179 0 179=true := by decide +kernel

theorem safe179 : Sound 16 card179 := by
  have room : (179:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 179 by norm_num, show 16<179 by decide,
    show 2^178 ≡ 1 [MOD 179] by decide +kernel, ?_⟩
  intro x hx
  change x < 179 at hx
  exact read_block slab179_0 room (by omega) hx hx

def ink1069 : ℕ := 0x10f77b5317a3e49dd5f56dec36b776ddfe7a0a8eb86e1efc1f3a20d7af3b89d178f3eeff1ec05de51ffbbadd5b7faf3ba3362b63383fdedfc9ef7d10be395ed7c7de8d78b53f7a926ab01b8fedff5a11fd5e91e64adedb0ce1d32eab1fdfef7b93dbf7d7fb4539a7bbba9f077d98999c75fec7cdb4f74fead0ffda1eeced7c7fffd3ecf3eff7
def card1069 : Panel := ⟨1069,356,ink1069⟩
theorem slab1069_0 : block 15 1069 (2^210) ink1069 0 1069=true := by decide +kernel

theorem safe1069 : Sound 16 card1069 := by
  have room : (1069:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1069 by norm_num, show 16<1069 by decide,
    show 2^356 ≡ 1 [MOD 1069] by decide +kernel, ?_⟩
  intro x hx
  change x < 1069 at hx
  exact read_block slab1069_0 room (by omega) hx hx

def ink2137 : ℕ := 0x1f645edbfc5468ff775ef45e9f996acef784ddbd9cef7ddf347b9fa9c768f3e3b528f1be29f5f2d82dd6733c63f6b3dbdc3aa01ee1eadffdab9f0036c45dc5b66480bdcf7e93e6e787b76bbb7bf7be9f5ddd4a207b7be32272fcf7d163ebf2987c24fddd67c32bf17d9daf7ef1b7f67c4f9f5e4c92a24fdb64bfbf79f4f2f2af9bce786a7dffdfaff57436d9d2e9e90773311f86fe43bd7f689b876ffffe0e4fe1f0bffffdf576fbab8637a87a8e2cd2b5fb6fa3eba7b69abca4cda9bd32ed8ef737f4d7f7e13175e996f53dfc27bb2176fe1b54fc0d5fc94b2dbeff26adfb7defdf37da6927dfca9adee7fc71a9ebbfb721d6e799a6a95df776ebb03657aa1c7dee6f52a08bf37da7f17d6
def card2137 : Panel := ⟨2137,1068,ink2137⟩
theorem slab2137_0 : block 15 2137 (2^210) ink2137 0 2137=true := by decide +kernel

theorem safe2137 : Sound 16 card2137 := by
  have room : (2137:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2137 by norm_num, show 16<2137 by decide,
    show 2^1068 ≡ 1 [MOD 2137] by decide +kernel, ?_⟩
  intro x hx
  change x < 2137 at hx
  exact read_block slab2137_0 room (by omega) hx hx

def ink2671 : ℕ := 0x77dbf68ff17d90657da19a638a1db0fffdd44e97e99bf47dc7237eb65dbe8a6ebd362aa39bbfae523f2febdeffe56713f25a3e617ba8ef65eeffd795d5b1e8b8b67b55bd11da7fee6cdea6fb0def59ba32fa9ebe60e7fef7cf60de65df5e8ff776276fbb7fefa3e8f05ffb0bffde6c89dd407aab1cfa0c9dd55ed7fbf7a21775f1e7ffddb3f7ad44493b77c75a795a16dfff3cb49cae64c27dfd8fffe3bfb3e56dbea8bfdfef5af9276be26ce6cf53b3b68df2bfa3652cfeee927bebf5dfeabfa5bd61ff3b46fc53d6b3bf3fd17df37d19b7ce67fbfc121f6a177e6ed45fd16f72fa84c2cd165b1fb2e9bccbd37d7ebab497c77bb7c94a53fd3f57309b307b0d362f43f29fe3d7ced57defc929fffbcbf75deebb71bcadf5f57f233ff5e51e59e84deef3b747d69d08e7fbfbbdf585fb6b01ad2459efe96fa4fa9ee750abd7ceb74efba3bfdf4cebe3bdab157f97
def card2671 : Panel := ⟨2671,445,ink2671⟩
theorem slab2671_0 : block 15 2671 (2^210) ink2671 0 2671=true := by decide +kernel

theorem safe2671 : Sound 16 card2671 := by
  have room : (2671:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2671 by norm_num, show 16<2671 by decide,
    show 2^445 ≡ 1 [MOD 2671] by decide +kernel, ?_⟩
  intro x hx
  change x < 2671 at hx
  exact read_block slab2671_0 room (by omega) hx hx

def ink3917 : ℕ := 0x133dd399cf4be2d3dbd9ddc77a96bfed87ef248395bd379766e79be5a89f4977b3dd9fe393fb7fefb9beee1a9eefabf61adfdd95f6d7680bfedb9ad2ed33319bfc2b71eda7c5df8abf0b74fd6a9873de77763fcff3e84f4174bfba2755fd67fb7e7ff3a76fc0ff1e312caeb9c9fb0dd6cbf9de769e1a9dc7ffbefcf7d1c4d15d7a8719b7f9ebf80f9ffb3c350f2ad2dbaff3ad50f19dbeda7767e6938c7ff671aac799f38c92577f4fbb8b7b5d49c672d94cfddddeefc789a761dfacba936b6624cfecad3c7cbf209fdded78507d71aaeec5fbcbd79bf468b9c37af3f6190f95ffcdeb5ea1afa4bdbedb17eb74f3abf9579d7ca4bdf9dfbe0add2ffd49fbb1be47f7ebfb3b793add3a4de797c54636bfff7d1d33d791f198c71bda867560bba6cef97e38ef8f2fffa6d7f5fff545eefefec3fd07be5cede9be7076d677f5a27a4bfee6bb4547e1ff4495b18df6787f8ad4b3a4b9fef7fae0e5aeeda2bfbd8a57d99aea15897e9fe9db4b9583eb9f703ca19e99ff08b76e9e27de66ede5f3ff5aedb27ccc5ffe9dbaa127738472eece7ddc6fe5e6396f3d0d4d6a8e3bd5eaf342cf3dccfa77fbfb77fdbdc75dc6b26bc118be9dfff1cf6fdbe56bb726a2caddeaa83ed4a5c7ff9e367d5d8cfbf5b2ebaf70fac42bfff5cb97f7f73d485b72edd7ef39fd0aa7f7decfeb3f
def card3917 : Panel := ⟨3917,3916,ink3917⟩
theorem slab3917_0 : block 15 3917 (2^210) ink3917 0 3917=true := by decide +kernel

theorem safe3917 : Sound 16 card3917 := by
  have room : (3917:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3917 by norm_num, show 16<3917 by decide,
    show 2^3916 ≡ 1 [MOD 3917] by decide +kernel, ?_⟩
  intro x hx
  change x < 3917 at hx
  exact read_block slab3917_0 room (by omega) hx hx

def ink4273 : ℕ := 0x16796dde38eedb6ffe77ea628bd6fefeb34fe38ecbb61b4be76ffafe6d7fd58077f1f6ed74e07ff2deeaad37efa3db163b647f9ff959bbd71fd62fdd87d3dbe265543f5fe4f7cf2bcdfdafdaf78abdebdeeffb5551f33becdb34f63e9ef7eefb8babda5b5d4fded136b46f3764a385b7cefc65a1d87ef1791b7e677ffdfcee1efee832784aebf79eeae77ff4e973e984fc0b6f76fa67e63bf4e31efebd8aeffbab6f3fad2ec9c3723f6e2f3f5a7137b3bd7bb47bffbf6cb79b7a8f7d2ebf6b3eddf5d58ea5773f64ed53e3bc1fff4a7eaf4ddf5f3841e3fe9fd7e567ebdbedba159cdefff09fb84e73f56ee722b2dbfbfdfee4df3d79d095ffefe193bb1b9cb66c2fe76d787de7c867517df5adfe6d4f8d065d7d24fc926b19f2dfbff4b660d6f4a39b70bf711ad5ffeefa2f8dea2c33b315d7a5dbe1a75ae1f969dfe7d971e2531b967846efb5d4b3b5815577ed5d868db4d3f3fcf57dd6ccde90db1b51d9eb9dbf7703f72b4b39b7f2fefe6bb427fb12e37a8999ddf3eeb3b75c1e57c35b1fa765ead9b0bb6abd7dffe7b33cfad919d3faeefb3e37f7b6bd677f9aa29ebb22e14defdfcda7bf67bea33b6fabcb38ebedbd75d2a1ebdbbab93ff73357df5f5651df6afffb7942e7d61b7dcbd833fb187defdd7837cef56a97e44ab6efcfa75cbfa3fe677f216a7c3850df7f9ef6dbd6efd4e593cfedf66851988f934cefce7f71e7fecf76dade7c67af6bffaeedf3cf9eacf4a6b2f77
def card4273 : Panel := ⟨4273,534,ink4273⟩
theorem slab4273_0 : block 15 4273 (2^210) ink4273 0 4096=true := by decide +kernel
theorem slab4273_4096 : block 15 4273 (2^210) ink4273 4096 177=true := by decide +kernel

theorem safe4273 : Sound 16 card4273 := by
  have room : (4273:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4273 by norm_num, show 16<4273 by decide,
    show 2^534 ≡ 1 [MOD 4273] by decide +kernel, ?_⟩
  intro x hx
  change x < 4273 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4273_0 room (by omega) at0 hx
  exact read_block slab4273_4096 room (by omega) hx hx

def ink4451 : ℕ := 0x7c5bb7ac0f4a7d1d3b3a2dbf4eb99fffbff945b5fabd714cff7712e8ecd9c75514aa4d9e7bad1c8968eef56cf336d7d6ddf6df7ff8aecbe2ed0836fc4cc1ffeeed7f9ff3c9bc2fe56f7efa8d8e5bf73bff3bbff6ed776fb9ee1d9ba7776737f7aabbe1c3abc7edd539d7eeb3bcfbfbfa80ca59cdfe738ebcd7197dd4cd4fe46ffebfdaf195ed57c7ffe6537acceaf73ce7663bd5eaaed8fa3fef0e31f275bbbcb313ed44eda9fc3b6c55d746e7ef77ef12df6e6f5e05f9dbe6cb73d2eec1fbca072ea7dccee87bf45845d7fafcb77f31fd5f2e69a4edf37ef700d7276f72c7aee172cd2edbdf68d37fffdf3f9bf75bfdfccfc7350bfc1f115f7bc9de8a7f236069c1fd5fd7b273b3729e5f77ece66bd83ffcd199d2c7fd42b237f3b7f433b8afe3e8eefdcf8799b7ff3efe2e39c942cc661fffb9c63c579dd83f596df99291ffe69fc157bf9793ff7df1ffeb819fe2f452f7a3182207f56227fedfbb4f5865a8bfaff7ff7bf5ae08af2c9fd0cfdf69e72f6a56dafffc7ad6b8a342d7bd0de7f7d8ffad0b8dcdf3dbc8fea57c32ff3acffffcaf55f1b77d4a1abcda9ae5b2d5366fe68768fff8f9fb3d545837fa9f4f3f7faf1fff93d119ffedbfe6ed7dff36c33c56baffbf7f71fe3e47af6f503fce9fae368f40cbbb727273fe5f37d2676987de34bc5f0294a7fb5f3a1eb759ef67fecccf71ddeeeb35f52ebe8bbab59d56fedbf7c9ffff1fff23e79b2b9a11dfebe3ce6fa353f57dd377fb97fed8b5de5e7d5fe9a7d2f7fdefec77191abf6
def card4451 : Panel := ⟨4451,4450,ink4451⟩
theorem slab4451_0 : block 15 4451 (2^210) ink4451 0 4096=true := by decide +kernel
theorem slab4451_4096 : block 15 4451 (2^210) ink4451 4096 355=true := by decide +kernel

theorem safe4451 : Sound 16 card4451 := by
  have room : (4451:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4451 by norm_num, show 16<4451 by decide,
    show 2^4450 ≡ 1 [MOD 4451] by decide +kernel, ?_⟩
  intro x hx
  change x < 4451 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4451_0 room (by omega) at0 hx
  exact read_block slab4451_4096 room (by omega) hx hx

def ink5519 : ℕ := 0x7bae7d2dbf7c5bbaf9734b1ff7f5befbee9fa82979951298966ca81d7fb9fadd239f3fbd5ded59ef693c362faf26b87cffffd3f0d02fffaf54fbcfda9a3c6f7e1af8dbfdef5afcfb7bf37767f73ddf7bd4aae96339b7e839b7e756c9fd77e7767dddbedf1230b56eddbe8fffafb4598ce3f8db6fe4dfb7fbee97e9f70a3dff69a7b5ebf0ffee60f7f3345efb66ffeb74cb3bcffee2768d62b9fab277b838f7facbfdfdf1c0e95defaeafaf7e3ff73bbb856fec69b16f74f7cc677f7b75337be87ff889a67fab370ee03f8d87c62bbbff5fcce5f0773bb8ff7faa98cfbc3535fbff0e4a90b74e8c86e0563bde5ffd3dbf2e7e04b5175bf343a3ac3f8b3de7c9bfde658abaae83a7ef5967fda5fb9ff7f33ff4cbde3ad9eb36ff912e65bd364eafd6efe653e73290a9ef1b65fb7e57f63b967d5e59f8ef3c761c4e75ba937bb6b5cf9479ffab2eddb0e89775f059fadaf7abfeeabffd7ce09fafefaf5ff9d73f94ae60fcb280fc34b970e7f60e7df6e2acbca17bf85fd31b6e57d7deeb2324f18feefe1af3f0beb6e5fcae33e1bcde793b6dff4ea58f73f3d8f2bd9beca9f4e5de5628cfb26ac9957759fbf95f7db1dffafffdedde9d1edfb9b9db363ec5eb3755df7c2fcfe4af82c75c4957f6dbffeda67c3fdeeaf714763efb89ec8f83c9afc429d776eb96531fbef90febef6a7faf53cdff6d3ddd7b22ee17b371afef2f1dcff2bae08c7edacbffeffa1cfd3c39c7f0d35ab76ecfd4b78bae8718d75653bbcb62677fa6bb69d5ae23ffc7cbacb04cc74b9f2b0a494e6f35a9d0adb9fdff3fb90ce44af6aff7acc79ef5caddebdfa7697ca35a7bd4ddb3394c04fdda7ead75a3e8f7db96dec6f3fb65b6abb8337fbbef7abbcd3e5f7bbfe4d4c9ba0e78bf3ff758a3948731d60ef9953f670ebda533bab83f7a4ddf437d534263b76ffeec556f6ebb44fc951f853ef1390df09ebf980bdbdf
def card5519 : Panel := ⟨5519,2759,ink5519⟩
theorem slab5519_0 : block 15 5519 (2^210) ink5519 0 4096=true := by decide +kernel
theorem slab5519_4096 : block 15 5519 (2^210) ink5519 4096 1423=true := by decide +kernel

theorem safe5519 : Sound 16 card5519 := by
  have room : (5519:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 5519 by norm_num, show 16<5519 by decide,
    show 2^2759 ≡ 1 [MOD 5519] by decide +kernel, ?_⟩
  intro x hx
  change x < 5519 at hx
  by_cases at0 : x < 4096
  · exact read_block slab5519_0 room (by omega) at0 hx
  exact read_block slab5519_4096 room (by omega) hx hx

def ink6053 : ℕ := 0x87c47e34c2ddbdf3989e7aebf954c5756d3cde6bba734aedd7a8e77cefadd7adaf7422bffd86ff557dbcf8f0ec374eef78feff7f6afdfdbb9d76badeb5f45e1fb60bfad67eedf8de5f97bcfeff671ec7bf364cfd8fe60a8a273d3ffef5c7cecef7cb9affa3bfb5ef7eedb3b7ef757aedb67f90d2854c7ba4ffdac9ffb4dc7b1c1febbfad785e9492cb84ee9df7f1fef373feae9f7ce30e2dd77bfbdefb271fcdff8ad1300e7c695ddfddfedf70dbf35f4eaf11e86535be380895d1de7b7f5e786b3ce9f78df7905813d6ff887bfe57863f4f5f6653e4c82bf6bd4b7f6b76f7ebfda2bfbfef9eb6e3b917b48fffaf53232960fde1f51ab38f91b3dac8c1813f04cdf7fdde6f6f9eb0f72deadc1cf4f830ff567a6e9d7bd7f1ef178f3c8b43dc758fef7b3a3f2e60e2f7bcf14f6e3ff29fb2bf77f7d7f7848556e3bf847abf586e1f9fcb5ffde514af4c67d3d65df39a77f3fad6d4d7bfd498fb3ed3defb54c91ebf274f6fb4dd76432e26fff9a5fe0efef7d17dd3ff8ceefcfc3fe9cdbf10e5c3e7fcba6878de634ddfd7b7bb3ed635bd7ffffe66dcc45b2672b47dee93d6bd3efdfd7eeaa6fb9cfe7af80bf6ffc17eebfe2e9f7ff4f17bdef76df5bc255b11fa29f2bf3dc1ff6b771a37bcef3d4b95596bfd3fdc07e42f9ff32fe6dcfc74ad1d48f7ff7f59697057a1e99b7f4ff833ef702dbda3972b58d0bdca8797b23cf5fffdbbbe997ef63feca7150dd8bacf6c8d3fee5b89fbfef9efd5d274fef1bb169e1e77829ae5bbc2374ef858f9f7d77b62c94789fdc24ef4edddef3bd2773ff555df06f9b3df9cfff07ad6f7ff5eabfdfdd5a9b953e9259cdff936679ff61c5effa38acbeb7f339ffeadefebf37e3bf3cd8ed5fbab32c5f47e4f8e55ebadfcede9ffbbce5ef4ffff7bcf55ccbefe9df5c1b91d619df17aefaa299f349f3f569e9a97f6fddbe3eb9b99fffe1a47fb59d127bf0ee70d3fef62c0738d1f35ee9f0c31e1ffc770b954e86e9ffc71fd9175777fe3582de7df589ccf4bba8ff7adbde808f965e3b3f3a10f8ff9fe7e9e5efebe4d351fb6797
def card6053 : Panel := ⟨6053,6052,ink6053⟩
theorem slab6053_0 : block 15 6053 (2^210) ink6053 0 4096=true := by decide +kernel
theorem slab6053_4096 : block 15 6053 (2^210) ink6053 4096 1957=true := by decide +kernel

theorem safe6053 : Sound 16 card6053 := by
  have room : (6053:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6053 by norm_num, show 16<6053 by decide,
    show 2^6052 ≡ 1 [MOD 6053] by decide +kernel, ?_⟩
  intro x hx
  change x < 6053 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6053_0 room (by omega) at0 hx
  exact read_block slab6053_4096 room (by omega) hx hx

def ink7121 : ℕ := 0x1fcf873dbf5537cc1372ab67e3bd3f256fc6efe9b66979dafcfdfbf76725faf3aaac9c6aff3e0bd5e20fd07dbbf7fb1cededc5dbb81fe3fd33b37353fdbdf733ecbd4fa77dbecdfbac779f18bce48ccfef93dbd70abb9f3f11def9e94ef457fd7dffd01c6f5d15f5423ff9a57608bcbf9ef2fea75bfd28d5c2e3fab8d3ff99de8d4f09cbb9c1d9fff4d8e7ee1ff15e2e6afde9c5e17bf7e6d1c3336cc3308cbaab4ceda568f9fc1ebd3fddcec73abbfef623f8ad5cf7dde0a37667ff7e776cd89f92efbfdedcd79fe60ee396f7e7156b858dfedbe9ee735272f2e2dfd85a396c0f0a196d22cd53aff50181fe157f2fbbaf1cc7e6bfdfd1749dc5dfd1f8ee69d2e751e5901ff7d0ff7b66f56e1b5cea533aed2f47fe7df24cecaec144ffe7a2af537e75757b35cfd9efd16bf51675ffff9722dff8ce577bbbe7cfdd6247c77e0ebff383f7d3da8e9e1443b7ea5cc8f46efcf7ed3ff1fb3b13bea53f4ffa937e1f13fcfffda7b7ddef7f5cefd171b8ce85ef5f7d72e9e95f7f74f933865c807cdf0fbed7729b1ad2eddb97476a3ff172e6dafe4b771b9f4d86d95bf6f4ae9d3be65f945ffeaefe77595cb0d7a67dac6ddf638fca742cef598ca2744aaafde895ee1b9eb4d48ebdf3d2d67f345d56afe38c5726192e9f36ddc6f63fddf6dcf0b3ffcdd73afffb93d072d2e72e4fc7dd9567bbeabeb95e41eee6dcf927dfc87fd363ddb7fb1315288f05fe5dc9febf608cb7ffcf52dea36cf413c5f93f7f45b7ff7a5d54363dbcd395be924a572bc6f2e67fe59dbeeb187d6b835da441cb33b7fada4a3a71abb9ff1fbff99f9bfedd1e4a5baf6d9db753f7c23f9f9bd556fb2fdf9f0e39daf5fcfd3b3b9cb695d5e49575394ff5c7fecb39cdff797ddea9d6eb65ce78cb9bde29821b773bbced4f3fdbc9f3ddeef9fdb7936ba1f49cd5e7bfbfbc43bb3bbfc77ff76fedf8f1e67dcbf1f73a77bef3faf77da7dd9faffc2e77fcb875fecebaf1ff0b0bfdc6c541efc3ddfe88d4fdea2788d7ee7cf6db4c7bffcaaf4fae8677c9c9f2f375c7a2b8eb75bbafa3f7fdd2a5ff17f2c16f7b7d3dffabe535bb9dfc5ab81ddd07bbea8d27bfbdfc7f94ea6fda56fede756d6c99fddef9b7ebdbbbd5796df78bbdafff879cce7d5adcf96c9efcc9de77e2f2f7b3baddc1f7f9bc2249d5f6f6ebe3a9d9b5bfbfefa9aaef6f3c70d3c8f74ee9a7ffd7bcdfd73fef7e59c5c3b33d44eff99a47f1736ff539dfd7f27feb304f9abdf
def card7121 : Panel := ⟨7121,890,ink7121⟩
theorem slab7121_0 : block 15 7121 (2^210) ink7121 0 4096=true := by decide +kernel
theorem slab7121_4096 : block 15 7121 (2^210) ink7121 4096 3025=true := by decide +kernel

theorem safe7121 : Sound 16 card7121 := by
  have room : (7121:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 7121 by norm_num, show 16<7121 by decide,
    show 2^890 ≡ 1 [MOD 7121] by decide +kernel, ?_⟩
  intro x hx
  change x < 7121 at hx
  by_cases at0 : x < 4096
  · exact read_block slab7121_0 room (by omega) at0 hx
  exact read_block slab7121_4096 room (by omega) hx hx

def ink7477 : ℕ := 0x155957edb7bf75f211aef9fbcfff857aaf157f936362f6c4e64a76bd7470e267e75f5fedbd5612776ffdb4127ea9ffe7dfde1bc8edf41445bb667edfd293e777e67ce6dbf9f75adab7cd2f23e7c973bfa872b747e4f2dcdd4baadbc1a3f9357bfb3ce0ff76da952e8679349e373af35ba4fd67ebdb97ffef894efe67f7ff1f6b35e4bff771b86fb9544f6d1697ee16765cf375db5be9dda77b4bf0b0bfbe5dea99df6dedabdf42f8befe3f16b7f41edefe16e5fb2f9b767f2e88fc3a66b65bcf88df1c7eb8a9bfffa1e7bcec27a2ba7ab6fcfb1edc2d86ff6349fe7f49d95ef4b9f323738b5b7ff95728969fe59bb370faf3a3dbeff6b7476bef9dbefe4f3a8b9df8b5fbeefe69ee2f7de77571b9f967bdfbf975e742537d939b6b63deb8ebf7f7239f9bf271f55214f3eb08c93c5fad6c4d0af8f7b66f22febe2feb5a1ee7c3fdad5f9d72f9ffe9fbbdd7d59644ab378efdfcee76dd9ef2ddedfefbdff553e32ffdbff363dfdf3a1d7ecd1fe1d6117dfffe37fb81faf2f0fcfc64f322befc777ff52ec77aaaa3057f6f35ffef13397968b8b0d3a677b73ddae5de737b8a84ebffc5ea30f26691dddfda9fb5ecf9b3faaff7f97b98de7697fef7fee8579ec3ef61ae699b66fa7f7e44e7fa78edfafefe2b835a6dcafdfceff44b3bf7d6fb77a67fa5ef72c30f7ab8ded6a6a3c733de5ffa1fd0f695b67bee5cdadd9f5bfefcbc69ffb7bffbf7e2bd0d80edfb6d69ae2be758f7b557914e2dffdc7d3e7c7c5facaa6fd98dda4861fbb38a5b8563d64ea80c657776732af736777625333e6b39939e9efddfb06feeb5756fb3dce4cd1f0dbb650999ab6152b7f43f7a244ed51feb06c088dc843d6d6b21db7c3dd3fff3777b7c9e63d9dc7cf3f49354b7baae3c77bdde576d9e7e9f5fdf918abd7add33e1d3d3fab5d7aca5f0be9ff407ddbb774b7abf72b9c6dcf98fbe7d5dab59c5df167bfeb1ef5cebb39ecef95fbdf2be8b1771d6f9fef37f7b74fa79f1fccfef9f5ffbb1f75fadbffbb7b6dfbfde7cf3880f3a257c2ef7a5e3aebfa5d2fff964fa32343fedbfffd0a61fed5d7fb4bc661938fccaf7babce5cb72c93514e55fd33eb7f0bb7b9aa9fcb6f5e88d5e34efa623fb9fde99b2f2ff957f5afd37e26ada92db3fe3d1d5f5ba6f49dceffce42fbece5366e11aeeddd2f526a779d84c659b9fdfdbd8b4dce7fb5011f7ef6e739ed2c25d2bdd3e4bd77953da9dfb3bae6ffb5ce3bdf7a9d5f33d0ff5dbf459d1decafeb9dedbfded781f71bd1eafe78edd8b6bd9d737dcbfa43b6df6739371c93ec767ee721e4f3b4b3bbf
def card7477 : Panel := ⟨7477,7476,ink7477⟩
theorem slab7477_0 : block 15 7477 (2^210) ink7477 0 4096=true := by decide +kernel
theorem slab7477_4096 : block 15 7477 (2^210) ink7477 4096 3381=true := by decide +kernel

theorem safe7477 : Sound 16 card7477 := by
  have room : (7477:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 7477 by norm_num, show 16<7477 by decide,
    show 2^7476 ≡ 1 [MOD 7477] by decide +kernel, ?_⟩
  intro x hx
  change x < 7477 at hx
  by_cases at0 : x < 4096
  · exact read_block slab7477_0 room (by omega) at0 hx
  exact read_block slab7477_4096 room (by omega) hx hx

def ink9257 : ℕ := 0x1337dff6faadf9b56c6aff641dff7af65a9b6dffdfe8feafce6fb7177fddcfff4efd43dffe2b569f7fa5feb55d6bcde7f5bfeffe7e93dc59d65fdcadfffbbfedefdbdbed9485b775e41ddf7f7a9ff767f7f5ec55cf7e2ca5f9fc7f6ffe4aebdfdffd79dfe7764cbf5efeaf36f90f17feba74dbfe1e59083db832c7c9ca203d97beb3be565537b78566fba89ffcbe4e62ff97be0dae6486f626fff3ed3ebeefd6359f8efdfbb1fbf0b7acd837ffd420faf54c6e5f85f1fec2b62f9def9c54b6e535d1b11a9dfeeffebf37eed46cdee259acf97ff2f7d15b7d949dfb0bd6a76c7a87bfdc5bdad9fdffff96ff3de7dfca7735ded9cf0fb34546e5ad79a5cfc6fef94be04bbf1fbc7f7f2f5bdf55f78fdb3fa379a1ced1b3e15bea69b545797769787fd7ded8797ca75661d491dce94cf5f7cff7779fed37b76ddc65d7dcff74ebfb2bcb46af61fe07edef5c23acbee85e360aa21ae3f17be72e7e6dbb0fe52c4deef4396f83b1f8547d0e796df697b5f3fdff17f78bab3d7bcffd4c79d9a4fe0a4acf577579a7397d47f77e4439eedc8734fc2deb3ab7ff3585cdc67fe6a2e67a764f7fd31bd2c7d7bb35d7647ed5aae6cd3f35a9d6f9fbfefdfddf7c3eff7fe986f7aad5e76a9cbd8cbaff9ffcca6fffb3e83f8df2bce794aedd2bbdf4ae5cdaeeef9ef8d8d5ebfd96befbab08cbacce04537a5f0d7fb72e5e6cf7e58b7bfce49b7d825931e516aefb88cf4773f5f379d1bfb08effbfc2de5f73e554adff09656519fe6a48c773cf63fcef95df1abe31b77ef466ecabf2dc45bde37130ff3ff1ee27e79dffb4ffab77e678cba26de8a4a3867f7507667147bb653f1eaf537aef5f1b27a3d0e67e77edb68fa7d7ea9fdebecf7741df25f9daa6bb5ff9ae8edca47edb2f76c5fbbe16945cad67bd0be961d2b7b5cddf8f6eae7ffef77fff2371ebbd7fa4bcceff7ed1fbf3a9fbfce9bf66b1ba53befdea7e9e82b5d5cacdd5e3ff20ccf1e7f527de99fd00b3b75a5025c3d88716ddcbef6ff2d87038dbddf7a77efb971da59eff5f739793e9f5bf1ca3fbe3f978a1fc977666f57f7fc7365acc1bcfbf93d4a92f2e8137d465ef2efbbf887bbdfd7f741b8a77fe87fadcbffefdff4da747fd4412b6ff15d9fbe1afeea34cffac602ce75eefe87c4fdfd6f670f5bbaa45f67057d3e7b7eba375d590e7a81daeb1399afc87fa6536d9feed5effeffe6fcde76eafbcfbf7afff39bbf5f7f64e9d680c16b57bbeed7df41f6e7cb1b7e6f3accbcfb593fe27f5d6567fed8efd432db8deef88bb6b8e967f7bdf4bf71cff9798d797e6670bda549baafbf395e6caf5affc0feff7fffe26df6c76de6f90f1961e1efdbc5cefbe3ec7fcd4febb3ecd6a3ca9975b7f53593dff76d6fdbf8f7d26897bce37fbfb95e523bf39f7dd7ff740f71f2741986a2b76fa7df5ddb76fb036bffeb5b8c7f59e3950bcd4c71ffef9fddd97ab5395fe13ca98eeff5d8d95eaf8fb465f2fcfde2f1ceeedde5d63dfa69fd757ff5f81a2b79e7e7f54cff0d17bf0d86fdb6f7f36bc171f6394b5775ddf8cf73baf0aed3ffe896e9169575ee8f5e6f31deefc1e7fedeb67b2fcf7ec7f67bd2fe5bfdff6b338dbb1be906f3f729fd74fd98a5bf76
def card9257 : Panel := ⟨9257,4628,ink9257⟩
theorem slab9257_0 : block 15 9257 (2^210) ink9257 0 4096=true := by decide +kernel
theorem slab9257_4096 : block 15 9257 (2^210) ink9257 4096 4096=true := by decide +kernel
theorem slab9257_8192 : block 15 9257 (2^210) ink9257 8192 1065=true := by decide +kernel

theorem safe9257 : Sound 16 card9257 := by
  have room : (9257:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 9257 by norm_num, show 16<9257 by decide,
    show 2^4628 ≡ 1 [MOD 9257] by decide +kernel, ?_⟩
  intro x hx
  change x < 9257 at hx
  by_cases at0 : x < 4096
  · exact read_block slab9257_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab9257_4096 room (by omega) at4096 hx
  exact read_block slab9257_8192 room (by omega) hx hx

def group16 := [card9257,card7477,card7121,card6053,card5519,card4451,card4273,card3917,card2671,card2137,card1069,card179]

theorem set16 : legal 16 group16 := (include_one safe9257 (include_one safe7477 (include_one safe7121 (include_one safe6053 (include_one safe5519 (include_one safe4451 (include_one safe4273 (include_one safe3917 (include_one safe2671 (include_one safe2137 (include_one safe1069 (include_one safe179 (empty _)))))))))))))

theorem paid16 : rejects group16 8076030954443701744994070304101969600 89 initial=true := by decide +kernel
theorem hop16 (before : Tight 8076030954443701744994070304101969600) : Tight 718766754945489455304472257065075294400 :=
  carry before (d:=89) (by decide) (by decide) set16 (by decide) (by decide +kernel) paid16

end Window.Hundred
