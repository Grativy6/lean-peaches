import Hop01

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink83 : ℕ := 0x3b0cfd71aecfbb9e95bbe
def card83 : Panel := ⟨83,82,ink83⟩
theorem slab83_0 : block 15 83 (2^210) ink83 0 83=true := by decide +kernel

theorem safe83 : Sound 16 card83 := by
  have room : (83:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 83 by norm_num, show 16<83 by decide,
    show 2^82 ≡ 1 [MOD 83] by decide +kernel, ?_⟩
  intro x hx
  change x < 83 at hx
  exact read_block slab83_0 room (by omega) hx hx

def ink739 : ℕ := 0x7e65c6c767aabefe67dff6dd654c6bafb1f5cbdb8fcdb4eb07f1afd9fdddf6cb42d549233d5d9fb34bbe39faf37f6e425e17bd0b3027eefa7b31dd1dff7b4e5f29d6ffd77a7b8a95e2bbf8af97c73b136475e0b61fff5dc17d65ffffe
def card739 : Panel := ⟨739,246,ink739⟩
theorem slab739_0 : block 15 739 (2^210) ink739 0 739=true := by decide +kernel

theorem safe739 : Sound 16 card739 := by
  have room : (739:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 739 by norm_num, show 16<739 by decide,
    show 2^246 ≡ 1 [MOD 739] by decide +kernel, ?_⟩
  intro x hx
  change x < 739 at hx
  exact read_block slab739_0 room (by omega) hx hx

def ink821 : ℕ := 0xff5f9973a89f2ff35ebf56f9f55f735fddffa3a27da277ed965b53ccf23ee24f217eb5372ad09cddb37eff5e9de5c3cb30eec7ffd75165f79cd76b15dfb6b15ad2b951f367ffdefba827fe799ef2febcbe879334b0beff6f157ffcec7eaed73b34dd9e6e9bbde
def card821 : Panel := ⟨821,820,ink821⟩
theorem slab821_0 : block 15 821 (2^210) ink821 0 821=true := by decide +kernel

theorem safe821 : Sound 16 card821 := by
  have room : (821:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 821 by norm_num, show 16<821 by decide,
    show 2^820 ≡ 1 [MOD 821] by decide +kernel, ?_⟩
  intro x hx
  change x < 821 at hx
  exact read_block slab821_0 room (by omega) hx hx

def ink1231 : ℕ := 0x45bccf9debd9fbbeda27d9a7e5f5a7d3fdeb7abebeadc844bf2de89d7b2dae7bb45e33ecd63875cf763bf6cca8de6bd2eb55fcefadd2f2bc0d2bffdcfe9feef73bfdfd0712fbd55b91fe1899bf73bacabafebfcf6d4396f76f6f9353faecce647275d6d3f0f262cdfd1fa1ff1eabcb97721e92b9f5b37e33f25bb65f2fd5866b736ddbd363dde1a319f9cfccedae4fb608bf0b2dfeebb1b5bf9f
def card1231 : Panel := ⟨1231,615,ink1231⟩
theorem slab1231_0 : block 15 1231 (2^210) ink1231 0 1231=true := by decide +kernel

theorem safe1231 : Sound 16 card1231 := by
  have room : (1231:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1231 by norm_num, show 16<1231 by decide,
    show 2^615 ≡ 1 [MOD 1231] by decide +kernel, ?_⟩
  intro x hx
  change x < 1231 at hx
  exact read_block slab1231_0 room (by omega) hx hx

def ink1559 : ℕ := 0x3e47fee335bc5bfefbdbd7b6fffed5cefad7747cbe5b55fb35def917aeb73ed38edd5af8a6072eb2bcb747df34fffcd737936ef4399efb8c217ddd59238d0e38f7e79913e7bfb95a2eb83dd07eb163ba7dd782fd4fc7cd7febff9c7fe7737eeef9b7ead1014b076575dbbbf4ddeabf782bcf910bb920bafe1eff3fef5f5c7b2f6ebbb3e3e8dbbb9e38aff1bce20bef7cd7ee73964bbcb53bfee93957ea26c740ff8247cbd63663dea584a7c2bf2ffd3e6bff5d1fdd513a74efc7576d67ddedebf7a757
def card1559 : Panel := ⟨1559,779,ink1559⟩
theorem slab1559_0 : block 15 1559 (2^210) ink1559 0 1559=true := by decide +kernel

theorem safe1559 : Sound 16 card1559 := by
  have room : (1559:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1559 by norm_num, show 16<1559 by decide,
    show 2^779 ≡ 1 [MOD 1559] by decide +kernel, ?_⟩
  intro x hx
  change x < 1559 at hx
  exact read_block slab1559_0 room (by omega) hx hx

def ink1723 : ℕ := 0x74bf3fdc7e57f773fde4a305b76bb7b658f62ff821dffdea4c4bff9bfcebefbbdf26b309640f98c569265afe71b5c7ed50efaf03f92abf2f170ccbafdb44a85ff2efc0fedb6db58eabb341c7d0545d9f9ef927c870dbf5d33f1e7161d45a76dfde02bfbaced5abd0ecbbece1ed3cdcd6faf1272fdfbf706feac757d76f3f7b4df69bfe7ffc9359bfd14ffdb8e7cfcb8ae4f5ffe1fd839239febede1ba776e7ea55215d4379c4dc4f3b0f7b5b9fcefb97ade1db9fe7e6f9712f3d17a33f9a6395e5bfa447cffa4759bf8b1fa6eff9b7ff9f91fefd9fde317
def card1723 : Panel := ⟨1723,574,ink1723⟩
theorem slab1723_0 : block 15 1723 (2^210) ink1723 0 1723=true := by decide +kernel

theorem safe1723 : Sound 16 card1723 := by
  have room : (1723:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1723 by norm_num, show 16<1723 by decide,
    show 2^574 ≡ 1 [MOD 1723] by decide +kernel, ?_⟩
  intro x hx
  change x < 1723 at hx
  exact read_block slab1723_0 room (by omega) hx hx

def ink2297 : ℕ := 0x1f6c1608ecaca52debddb1f81e3f764bf15a9f6a677f779ed5f0e2e58bd7cf53bfd9fb836a2bc6e64fba1feed97c5d859b2f99846feec53f9e5fa928fffdd8cf39b99ebf93d6affeffdef6feacfdaeb6f63ff6b1d3d51d5656dfeda1aef7796e8cd1793d981b5ffd60ace8ad69e2d851cc7e858382afa99f4ecf6cf6ff668b366f2affa55f7e31997f9c39b274dbd567df1c7e9dcf75df9e933cfd131e1a63b9b97db3b04bf125b96aec9feef8be7c1eaffdaa0e4ff9e6a1fde3bfdf7bf9b4fe7deca7fb71b732af7bffe7b77f5ada169ffb7eeb1cedcf67ea4feddef97a715f792b77ddc5fa2ebfe3fffbf6bdbfafdf9fb379b77133fe19d4776bacedbee59ae874efe4a77ff25f3e9efb7f32cf9f36a6d378683ee3f6f1e04df5d5bab3fbe
def card2297 : Panel := ⟨2297,1148,ink2297⟩
theorem slab2297_0 : block 15 2297 (2^210) ink2297 0 2297=true := by decide +kernel

theorem safe2297 : Sound 16 card2297 := by
  have room : (2297:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2297 by norm_num, show 16<2297 by decide,
    show 2^1148 ≡ 1 [MOD 2297] by decide +kernel, ?_⟩
  intro x hx
  change x < 2297 at hx
  exact read_block slab2297_0 room (by omega) hx hx

def ink2543 : ℕ := 0x738bc00b2319d0c6e8db6e3d376505d6df6ad9096ec4d65bd4913fb337e0e677009ffb4bd7dbede5d4fdc773eb5dd57d2d47cb37a4ad06f7122e7ead53b17d996bcb154f1ef1e7ffffcf8bd37d1ccaf7f4cec7dee853920fe5adb3b73d61af75ae5e3578f4bed3e2fcbaea4d62bf17fb7516a4b7877cebfe7a5d74c29bb770f0f27ec473fb5ffcbbd9349c1bc9abd8babc84df8eedf692df7d075e735892f82f2f7ffeabecdf2b5a3dcfe6ab3ef7f2fbcacaec7ffdb7e9f9f25bf9ce3d69b977efb8ac50eadbb3ffbedf5f6cff5eb0c665fe87fafafed0ffd19bfd5fdf2605b7ef79b9a5fef2cbacda7fa57fbfe8bfd4ffbfaf9f139fc879fd879cf5fd596b9adfa3a833de6adabc68fd729bfcb699e377787fc6bf38d7fee4cd7ef2ae9d7bece9c15327eefc7ffee7d6cefeff6b95abb8357efb84df5dcdefffe34727ff
def card2543 : Panel := ⟨2543,1271,ink2543⟩
theorem slab2543_0 : block 15 2543 (2^210) ink2543 0 2543=true := by decide +kernel

theorem safe2543 : Sound 16 card2543 := by
  have room : (2543:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2543 by norm_num, show 16<2543 by decide,
    show 2^1271 ≡ 1 [MOD 2543] by decide +kernel, ?_⟩
  intro x hx
  change x < 2543 at hx
  exact read_block slab2543_0 room (by omega) hx hx

def ink2789 : ℕ := 0x1793ef4ca5dddb945f39dd75ffef67c7ffbea17edbc2da6ab9ec6df37d7f3e5fd80ed7b5bf7bd3e396eef9fddfc990d3e1f2f3e3fbf1fcffe887dbbdb9919ddedf6e7df1fb6f5df5fee3b2dfdb7ce8b6f2ef7967b47ff4f2f7fef7e66d2fef463f6413d1fdeeeee0559e3df046ce554f4ebffbb9c2fbf9830330cbd07ffc7f3dfd9a5be3f47373ea6ffeff27c713a3e6f5fe2eea9a9bbb8c6d6bf4daf5f5c66ddd7cef7f187d70a9eebd8639f537df73060df2a3f7ac9caaef2fd775376ff2f6b9d7f34bae5e0f5dbafe1ba2e75c277dbdff7e23d5aa4e13f5c77cd5f3cebffcded77acd9c610e2a56ca217ffbea55dbebf85fff4ebff7ecebef1cee3bfb79b1b5ed07a759b7dfd3ffe6ffb4fc1a6e95bfdeb7fd5db77981cbfdbfff954ce5d2fcafb16d6acf69225ab4575e90bffeeeb9dff2ea7ffa48523fb7dbf78b86af930da157e25c9177f63adabac91f6d7bb4d2f3ae9bf76c7beeb341bff35f
def card2789 : Panel := ⟨2789,2788,ink2789⟩
theorem slab2789_0 : block 15 2789 (2^210) ink2789 0 2789=true := by decide +kernel

theorem safe2789 : Sound 16 card2789 := by
  have room : (2789:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2789 by norm_num, show 16<2789 by decide,
    show 2^2788 ≡ 1 [MOD 2789] by decide +kernel, ?_⟩
  intro x hx
  change x < 2789 at hx
  exact read_block slab2789_0 room (by omega) hx hx

def ink5659 : ℕ := 0x34e37f5d5c7bff0f2cfa2c6b3df8c4d5e93de2fa13dfb9c88a5cbbee7167fa36b0bca8ea9edd3fbb8ddd52bfdd2d3f660fa77e7e35e9f39ffdecbf8fbc954fc5e66f9e3f7cffcf27ead7744a7a3666e771c53daed252b3dce4df8f6fd6ff7f9e1eb7f06254efa7ce1f2ef2d17fa44ecdebf71a9f6f750fe585b7e3ff9bbdac7535ff1461ee7c95dff8e453efea549ef3fab5ff9d2a6fec9c7f345f2b34af27bad69fc9ef3d775fee79bb81f0eddde9ebe55adfb43533d7f91bd779561ffd4b7d37438ff097b287c23215ca0bfdc63af5e2c7aefd93fb6e6cb3777790e7a4ce9fff4dd76cff2f8effc3972ffbe17ef179ed3fb0ab63d7d1fd2d5f6daf75ff5ad232718b8fc71b5bd9b1bc5fa7fefef9fe0a7b3fcbf22db763e84ec6de8dbef9e98d51df77dde7db2d68d2dfd397f38f37759adffde5685af2b27debcd8d9e6c775f35cdfcb5aec66f644e259fbecd9ff1ff8fe3939bf11bedf6fef91f439a6cfdf63a4e6ac3ccfecfff7c6efbab9c8d5dafe4bbef80b23b7ebb5b8b377ebbc419425a3fdfed1a4f34e34b7cdc6164bdf58f6fefa56bccbade9ffe15769d6defd9e9eecbbbeee289c75ffd6fe2ffeb4d76dbdeda69b16e7d7eebbf97e96d69f66f4985f79bc676dfcbb6d7d6d79eeede9e22e9ecfdbeffe637e73fef73377f8b1b3febafafb3edd8bcb5d3fc56c7a67bfa88e9fd34ef3bd5f73fbeb5e9fbcb7fe5af7d57ad8b7eb2c37d056d7da48d76d9f72fe64beb696bb11a573fbfe50ebf3c9f87659f6ac715f7c5fef6b0e0a3fdf88b721e23f9e4d575dffaf5f87432ff09bf6e385055eff45fa7daf1f61bdd686fdf5fc71feeee7bec5ebf2efd9ea5ad7f9fe67f916933dbdfcbc7eba33df0e9999aedf26fd6567faf5cecd74f7076053bbb4aefd7ca2bad701fff5ddbde4b6ffdeff7782f65df1b7b2dfb35f6747dffe3f935ce7f7bf32d7cff8fcf3d967bfdbcdc6d7eff7de7b7d0d3bbe870a8d7ea3fa5bdf5f
def card5659 : Panel := ⟨5659,5658,ink5659⟩
theorem slab5659_0 : block 15 5659 (2^210) ink5659 0 4096=true := by decide +kernel
theorem slab5659_4096 : block 15 5659 (2^210) ink5659 4096 1563=true := by decide +kernel

theorem safe5659 : Sound 16 card5659 := by
  have room : (5659:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 5659 by norm_num, show 16<5659 by decide,
    show 2^5658 ≡ 1 [MOD 5659] by decide +kernel, ?_⟩
  intro x hx
  change x < 5659 at hx
  by_cases at0 : x < 4096
  · exact read_block slab5659_0 room (by omega) at0 hx
  exact read_block slab5659_4096 room (by omega) hx hx

def ink9349 : ℕ := 0x1c6cc6e7f71e51fdd2f17c7e29ecbe982f8ff957e713e7b81fd279bafefbf2f3dcef557e5bbbf9d93812ddf71b99fbff2979ca79a5d75ee71e7a7b7891e1b9f67e3267edb6773bbb8ffffc79bfbfc4b8bf5f5bbbd97d7ba765bc7fa5a9675fafbdfced25fffd7d04c18fb9bf61fcc2669acdffe2f73dcefe3b42633d9eeeb79dec8e6b8b9a4fdd14b2b89636e35b63d21f74d95dab7021f3ffb25838df7d3db2ef7dffa7a723e83f6f3b57da7979bff97d5bf06f7efdbfe3fea6b7b4aadfbbfde9a77c5de7b7fec7b2a6bdefbf19d3faf7af7b6a02e77bfeaeff8f67671d5fec8efb9b39863c07f338b71ee655ed67bf6f69fd5f49dbe82bad9b7131da751eefba7c4cf753bf3ef7969a15c5bf13dd7cd937d2bbf0f79744d6ddf4ffdeff70e6dcf937eff8c98ffc66536bfe94c5fadb0bba99efa6be92fef1bec8a7f6ed9ff579f39abde27ab1d16ce6c5a6e2cdffb07d885ffc65ebbdbbbbb91df9b5fbade4fb2fabfb9d39fd3ba877f22accf72fad6c94dfffe9fc5d3f3ffcae9f13a7eddfad556ff3b15d7cfffbd7796f7fe913f7d6d3a52ba52cffafcfb5e6ec867fbcff55badab1b570fa77fe76ff7c34edfe874cfbef76dbf560281906db62f947778f5639eba5e8e3bfefe1a87fe5b6809f3d9793ff2fca8c7f269ee699bd7daf13cb927f6ebfb47f2e7f25ffb9dfeb77ee1abb7792f8ef7aee295a1c7c7f3ff8ad91cde59b06ddbf976738ceddf36753a27435bbdc095bf7ff2dd67722fd67c7bf5e95df9eef3fbd59df0b0ecbe7decf526b17ffcabf6befeff9fb33ac7ffb3627f72fdab77cf5ffffc7cafdfa1fbbe7ba22a2b6a17f3bdc070ff726cf6a80ded18fcd7bfb6fc22ebff7e2f3bd4b7713c66a53cff5fff37bb26b3f8e96b4f673a626266d9e5df3fa08d94a5a7f9cd8d6bcb5c9b62f65ddd6d6354badffa5eb7d5f1de3367337147c7f97eb276e5dfeb58ac9fb769e7f4e6bcb5f8c6da533fafd51eeb0ae7c6d560e583a3554ef1a6c6f476de4a5ff6aed37ad9cb8bb43bf1714fe74a5af71c8aa6b7bfee5da61d74da7c730f3a6c8c53d19ddb56bc29ec63fab63db3fff27bdf6cd7a3de7956379bf75f5ff1a3b544774aabef0fcbb3cc5c7eaaef5ad714cc9907e661bdb9afee8571f77d26f1de46ede2f1e9d6da3ead83d47ff3fff2a473efe4b9e65fe856cd6dd61abb72d1dbaf78d3cbd59e32b59b65ae17ffc72ff0f331e82ffa76fe7bf31c7adf6b3a79d7eb773f8b246ccfe9ff997cbbc3bd5d5c174b8c7f7fbefbf33fbdbef7a4d5971c6e91d09f85ee3a8722ae856e6a573cfc57f0ef56ef9ebb77857d2efd6eefcf6efaff39df398ab6dc986dd3fbafa27f5f764eadb69fdd55e0d44ead7e4fb5fbbfe5c7bd802776f6e40ff34d3462acf1e6beaade753f7bc1affb96fe1f4f7b8edfebbee483f35fbc7febb3deea17f3dbfed172df6fcbd5b7e3f7abd679d975f2167656a2d80e56edef7b6c539771eb9f1fdd8fee56ba0efff9df3ee2e5ce7bfe5f3f274fd42afa93977f5ab597aeb5eb66fcdfdfdbbffdcacec53fedbfba9f7bde89eab04dbfbc2f8e8dfec9afaef56779ffc7bf1ef9f5ab77d577ed9abeaefd7fb71bd64fbe9ffdff5e72cfbff7eabfadfdef27fb79fedf6bfe9c9bfa59bdf
def card9349 : Panel := ⟨9349,9348,ink9349⟩
theorem slab9349_0 : block 15 9349 (2^210) ink9349 0 4096=true := by decide +kernel
theorem slab9349_4096 : block 15 9349 (2^210) ink9349 4096 4096=true := by decide +kernel
theorem slab9349_8192 : block 15 9349 (2^210) ink9349 8192 1157=true := by decide +kernel

theorem safe9349 : Sound 16 card9349 := by
  have room : (9349:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 9349 by norm_num, show 16<9349 by decide,
    show 2^9348 ≡ 1 [MOD 9349] by decide +kernel, ?_⟩
  intro x hx
  change x < 9349 at hx
  by_cases at0 : x < 4096
  · exact read_block slab9349_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab9349_4096 room (by omega) at4096 hx
  exact read_block slab9349_8192 room (by omega) hx hx

def group2 := [card9349,card5659,card2789,card2543,card2297,card1723,card1559,card1231,card821,card739,card83]

theorem set2 : legal 16 group2 := (include_one safe9349 (include_one safe5659 (include_one safe2789 (include_one safe2543 (include_one safe2297 (include_one safe1723 (include_one safe1559 (include_one safe1231 (include_one safe821 (include_one safe739 (include_one safe83 (empty _))))))))))))

theorem paid2 : rejects group2 5342931457063200 41 initial=true := by decide +kernel
theorem hop2 (before : Tight 5342931457063200) : Tight 219060189739591200 :=
  carry before (d:=41) (by decide) (by decide) set2 (by decide) (by decide +kernel) paid2

end Window.Hundred
