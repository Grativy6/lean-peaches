import Hop07

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink367 : ℕ := 0x7c35f6efe1c75d8e6ddfb17d73fbe795be6fc27ebd41be5ed3f26bd63fbbe571eee653f3eebdd83ef0cf4ab75b7f
def card367 : Panel := ⟨367,183,ink367⟩
theorem slab367_0 : block 15 367 (2^210) ink367 0 367=true := by decide +kernel

theorem safe367 : Sound 16 card367 := by
  have room : (367:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 367 by norm_num, show 16<367 by decide,
    show 2^183 ≡ 1 [MOD 367] by decide +kernel, ?_⟩
  intro x hx
  change x < 367 at hx
  exact read_block slab367_0 room (by omega) hx hx

def ink733 : ℕ := 0x17fa8a31d818dc895fe2ff95d9f5b6e7fbf854f76cce29fdece1f4fff4a1f6efc3ebebffbdd3e9f77dbe671d7c3360e618fa30dfff591bccdb46d197ec7c9fd7ca7f3ec3667aaf83bcc6f7ebd7acfeed946f7f67aeee77fd793d377f
def card733 : Panel := ⟨733,244,ink733⟩
theorem slab733_0 : block 15 733 (2^210) ink733 0 733=true := by decide +kernel

theorem safe733 : Sound 16 card733 := by
  have room : (733:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 733 by norm_num, show 16<733 by decide,
    show 2^244 ≡ 1 [MOD 733] by decide +kernel, ?_⟩
  intro x hx
  change x < 733 at hx
  exact read_block slab733_0 room (by omega) hx hx

def ink977 : ℕ := 0xdbb4ff9dbd99f5fcd51bcbb5d25ed7c39aff3e5da2f75375bfbda6af761b2ce0b3992b78ffd7aeafdf779be8d57ddfb76fb2c841d7ff3bfafa7f08d8f0e35bdb758529ffde753b97bf7913c48a5d15b7b18d0b164723fafa8d7f52d7ffb86fd60fef9f33bdc76ef9b91fcf9eff73738f637b7f2ebd593b5bbfbf
def card977 : Panel := ⟨977,488,ink977⟩
theorem slab977_0 : block 15 977 (2^210) ink977 0 977=true := by decide +kernel

theorem safe977 : Sound 16 card977 := by
  have room : (977:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 977 by norm_num, show 16<977 by decide,
    show 2^488 ≡ 1 [MOD 977] by decide +kernel, ?_⟩
  intro x hx
  change x < 977 at hx
  exact read_block slab977_0 room (by omega) hx hx

def ink1709 : ℕ := 0x92baf87d99ef38eb3aba6f8dedfdfef67a5fbee5d61dffaffd88fabcfd9af7e6e2c3fb1b31fb588f18fb3fdbfd9c1e5cd7cbbddffba65dbc4aadef5858fa9f97f191aca0de16ce16dddf4da1a7e7b69865cfcbbb717fbf99a76f2cfbdeb7ecfed5ddf696af7f6f2bfdff9ff38f23576f795714cf9af3471b163bdb7238aef1cdbf6ff6f3f117354e1211dfde6ccddf8ffffb6e5ff1d5bbff0034b2e2cedf3ddf7df71fb714d11fc7ffc7adb7eb1e7e966d79bb45fffc9eedf31feb2bccbae7fb7f9fbf7a533facc9ca7647f6c9dcd775addbe6357f7
def card1709 : Panel := ⟨1709,244,ink1709⟩
theorem slab1709_0 : block 15 1709 (2^210) ink1709 0 1709=true := by decide +kernel

theorem safe1709 : Sound 16 card1709 := by
  have room : (1709:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1709 by norm_num, show 16<1709 by decide,
    show 2^244 ≡ 1 [MOD 1709] by decide +kernel, ?_⟩
  intro x hx
  change x < 1709 at hx
  exact read_block slab1709_0 room (by omega) hx hx

def ink2441 : ℕ := 0x167f9ae7a0ff71eddb4fe795e7ffba1ebfb787bbf3037eac6dafdade779ac6eba95dd3eb98cc3f55abf35fcf84e71e7af7f7e61fdcee2cff02bdf4335b0e5fcddb866356bdf335fdbea72e9ef8f57b3c777a7de7df93fa7beb8dbab9dcfd72ff5f3edfb495fb6b67ddaefef9849f816a33e69ef9af83d7a32da98f63fde90f8fa7f716cde359fac0d5eebefee3a4f61a55b7e8e091f7ae17cc5fd35952f61fb1c059b7eebd59f7dfccde576d9a3f0f9fdc9f35df6573f5cf035e9fed7cbf8fffbf5da7e3037ffbf3b78e40ffffabdb7bf9ffd588ae24ef5bffde9d277dedce0bc7ffadb68dce253afa476e95bf4bf4d7da9f37962afd7a994c63f3cb0e74c7ffa6e0d5ff7f6797dbeb70676fe9a96bfc7ad53d5fb3d3437673a870959df9d9b31d70f7afe2d3dcfa0f9dc398b7526ebeff6
def card2441 : Panel := ⟨2441,305,ink2441⟩
theorem slab2441_0 : block 15 2441 (2^210) ink2441 0 2441=true := by decide +kernel

theorem safe2441 : Sound 16 card2441 := by
  have room : (2441:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2441 by norm_num, show 16<2441 by decide,
    show 2^305 ≡ 1 [MOD 2441] by decide +kernel, ?_⟩
  intro x hx
  change x < 2441 at hx
  exact read_block slab2441_0 room (by omega) hx hx

def ink3539 : ℕ := 0x7faf9277ceb9efb85f11633f71fc17fed16dd5dd6ccb77df9f9bf22b104ff47c77d23fa21ebdbee79ffba187d9dddedbbf2f57f19bf3f9e9bda174da77ae9588b09ece53fcff7e875bb798dff27ef474ffd772cf8ecf5fb12d73c4f7d79576b9f47ee359eaea3e5f7ba16b6e5fdcb623fef7ebbd1f3effd7efda4c6d90efdfbfc6b1fe7f5c3fbebfdb56dfa279effdbfc94ac3089dc2ee62defcef3c216e75fff1fced65a2c6c18ffd7b7615c77caa20b32e2b64e98d7beec5db3ec8de9bcfc6ceff4f837ad3ffff77fcb5cfffe556b56baa1b7dc3fcca3f2f5bfd72be3843ea97f3767be545e193ffe5b49fc2fdf4ade9e5e6c1f7c77fff4e3ee2901cef6feffdb7f6fce4cf471d09ffae63d59ee1706eaa6bfee20dff21cbffc65f5bb27b153f37fbfc9f73fc1c306c3d9e0f39bf49b1499bd5c6dfbdf0cfdef73513b741c7bfebafd6a1030aefeafbf2f4ecbb5df95b7f72ffd4930b753b5afb7f67eef9ca84defcf07ead72ff67ef5a3dfeaf79a7143f9a9feafd2cf56b7ddf74aed5eaf8ffbd2fd6ddff93bb557f4eb62b593e75bbd6cbf8bfdc6fb3b12e3e725bef31289d589addcf61fddf41f7dc67f4fcfecc73f87de8f0bfba65fb7b6
def card3539 : Panel := ⟨3539,3538,ink3539⟩
theorem slab3539_0 : block 15 3539 (2^210) ink3539 0 3539=true := by decide +kernel

theorem safe3539 : Sound 16 card3539 := by
  have room : (3539:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3539 by norm_num, show 16<3539 by decide,
    show 2^3538 ≡ 1 [MOD 3539] by decide +kernel, ?_⟩
  intro x hx
  change x < 3539 at hx
  exact read_block slab3539_0 room (by omega) hx hx

def ink4027 : ℕ := 0x5500adfebe8b9d2ca935f3fd61f0398ae2396fddb7b97ab780e8dea8d67c6ce74eedba7ff6ff9777a42ee39ee398f1577cd39f97df73ddba562b3cb91f5de8dc578ffff80bee5a68cdfa2579df6f7bb59fdf3ddafc1e7d1e57663747bb77a04995a863badf1df1fb78f3db36273d1f6d775f3c79bafb2ed7403bfaf04cfdfeff8f3582ffd7fba1777fd96a7e9bfb6ff64f4cba5703b949f5650fdc1bdde2f75e67bfd63befbf8fc33f3d0d6c8edfbfbbff7312b983adbd74bc5fffe4510d7edf351fef34f7719e2f75aedff5e0bba7a6b775007dfc9dffcbe1fcffbde67dd5f4cc44afed8632debf3767f93e7d753af48cf3efe9bf3532f2e8ff7eadf99797efe8bf3c7d77ff618f6aabdbe5b715a2f621bebfc3b6fda9637cb3fe23d7fcf1535ded2315bdab1915a7eda9f5deffdc7c7e4e22cba75dfbf559ddecf535ffd532ec67fc6ff2f9977b34f96d7bc867e9fefad6f1fab5bb574be17fd79794e5ffedde7fda47d73e44fbb9088ffa16ddc63dfcf5ff09d9bbe537b7aebe6b2effeffdd52e87eaf15cc581ffa7d518d75aea6b7af78bafdffea84fdadb70b7fe1f6a6393acab77cb9f7b4cef4c9b75d9ceaf3d8becb7655d9edf1ffd7f87dfe2d2fe9bd93cbe7c7f9f9db7e7f31a7fd69b0759cc99e5ea3f3ae6ff3ad2977c2dc6ba7f36b8eff6fafeccda7ff0a337cef14a7e7d2378f4bf9573e
def card4027 : Panel := ⟨4027,1342,ink4027⟩
theorem slab4027_0 : block 15 4027 (2^210) ink4027 0 4027=true := by decide +kernel

theorem safe4027 : Sound 16 card4027 := by
  have room : (4027:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4027 by norm_num, show 16<4027 by decide,
    show 2^1342 ≡ 1 [MOD 4027] by decide +kernel, ?_⟩
  intro x hx
  change x < 4027 at hx
  exact read_block slab4027_0 room (by omega) hx hx

def ink4759 : ℕ := 0x4fef71f6abce887ebfd03dffabbc2d99f75ddd4acd1cef579afe90ea973e01d4dda8be8f259cfece838c9edd9df6d7cbab6f7b5b15651e3fb577706bf9edb7efaeeaecfa7f7ab0f9d7bb67b1e1be76eedc1d79f7edcfdfeef8fce31d3fa9af57f6679bdc67505d77664535e1b5ee2759c756e745b409f77b6e56b708d6e7fd2ebe5729e7ddc517e2f3d6dfe67dfd6cf5ddeb9db68d2ac27ddf16fef4bd3147d54fbfb4e44fd7d3e3fb58dd6ecf4fdfd79e9af929e8295d667e7dfa02aafbcdde395575fe277e2edc597f8ded959b71f1befe4ffce7f7ef7ca6f0efe767bf2c2a76a5ac7f3f4e777bdffcb96bf1fc7f6ff9cbffdc7b11cf9d7f61fe1afb75ff7dfa8a617afc66f3ff5b536f365d3ef5b1b5f1118737da9ede0ff7f1b7f7b0dff593bef32ce4e07ec5eed77fa4555acbedb7d1fdefb440d8737d4143ddfcfb12ba34367e76973bb125efeef7ffbdb273ffa27fe7edf5fa9a9b6ce4fbdb5f9f4ab567ead8afeea4df956343777391d3226778671ff5fdefeff15c13eefb59acd7cce1fc183b0ede3c4e26ff697d3dbe25f7e3bf95cd4d0755bd4bbe8f39a0faed3b1a5ed9ae701674fafb7b756aeb963b8f8de9ae24b50a63b457bbde778beecedcfe83d8d77eabbfe1bd7b6b9e771fec92e82447fa672b8efcfb97af9bd7971bc56ab8c73afb70cfcfba55edbd9fefc6bdfee705aacabedfaac9cf9f55fb9e1bfecf48eb2f8dbeb7beff8bf1e86d9ab4d1db7f7dfbb56b0f7eb4d199e168bb5265dc838f983fc64b1af2670c9c56fb7cb9b4e5897f37b706c7abebbdeedffe8f3bada6cf51f7bb9edf3f7c8d9efcc4f57e9bf737
def card4759 : Panel := ⟨4759,793,ink4759⟩
theorem slab4759_0 : block 15 4759 (2^210) ink4759 0 4096=true := by decide +kernel
theorem slab4759_4096 : block 15 4759 (2^210) ink4759 4096 663=true := by decide +kernel

theorem safe4759 : Sound 16 card4759 := by
  have room : (4759:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4759 by norm_num, show 16<4759 by decide,
    show 2^793 ≡ 1 [MOD 4759] by decide +kernel, ?_⟩
  intro x hx
  change x < 4759 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4759_0 room (by omega) at0 hx
  exact read_block slab4759_4096 room (by omega) hx hx

def ink5857 : ℕ := 0xbf3bf7ed7b3d05bdfdcea1ff63fe5beb7830e9b5f59bfc773b53d873f77159f69ffceb4f7fd67779eaca7affcf4b7486bfbaf3db49cbfffcf8ff449fbf0b84fbb765de7bcaaf9ba0b7ee7effe9b514727fff6c56ff1cf96eafe37069d1acdec7dd152fca2ffeffbecf42fdadcb53f7e967e8fb94e39cf7d7fa3f3d93ca7e0399fdb1e80f09f4076eeef5c89fd6adbe2e3c1fa0ef445fd9fbe8f779e5cc7e958b59d7e1c6bd3eadb37fcc3bfbfe80ffc6adfebbb75f7be1f359c67b4d7512cb757c3eaa837bb96eaedeefabfc4116d3fbd79efb6bf33375a86dd6df2bd79de78ac9e7fc9499bf79bbdf0a75ffd8bff654cddea93dd1917f567671fbf8fc6eec5913af7fbd9793fabef9ff37fb6278f57bbe1f5dcf2bf7449ff99495977dbbf5be77bbb394bb9f87e52f66697d6f715ecbeedf9b27fb65afb393bed0df3bddcbb46e70a8efe52cdba75bfef373fb3e20afd01cb6f5afca683ef11532754ebefca25f5effe4d6fdd6085f95ade56a5cd6bb0c1ef9c7a75c7f7f966f61b314fd7a27723fa5fffd747aff8fe74fdab6b7bbcb37fc3fff8eedacdffcce4291bdfc561dbeffb7f36ffabbf05fabace9fdb376f776df76ec2b9296639fdf39e7b21d9cbdbe937cce356fbec66b2f27df4ffd7e4e7953ba7f42f0d35d79bf6ffb7ac3fff0d34de3d78fd762d02a5b7ccf87911fdd0dcd7aaeeafe3679bd2e4bd435e1dbc6fee8d428e27ed6c3dee14fd9f17a1cbf744c1d1a99d6565dfd84f98df55da7555edffae65cfa785fbbfbf1ef6454eb5fb5ff39eb1b6733fddefc7df23a1d3d0a5afa152dbddef1748cc16ddf7ff2855d5f3bd6fc3fca0e8fbbeaee4f6dd3d35fc9b9dbbbf65f9fa4caff1c5d6f9bdee9e3f63e958c8faf6ff9bfbaf8bbab7fe36b7ffca7625ca9b27befa3fbf534bfa12c9105d6fb7d3cbfdfda32fdcf697c6bb7c68d32fd2ff79b672f95f257bf6aebe6ffedfc7a3feedfe6736da5b3e79f37f3776fe51ef9bffc627df56fc6687e9cbedf9bd9767b6cdb4cf7a3b7
def card5857 : Panel := ⟨5857,2928,ink5857⟩
theorem slab5857_0 : block 15 5857 (2^210) ink5857 0 4096=true := by decide +kernel
theorem slab5857_4096 : block 15 5857 (2^210) ink5857 4096 1761=true := by decide +kernel

theorem safe5857 : Sound 16 card5857 := by
  have room : (5857:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 5857 by norm_num, show 16<5857 by decide,
    show 2^2928 ≡ 1 [MOD 5857] by decide +kernel, ?_⟩
  intro x hx
  change x < 5857 at hx
  by_cases at0 : x < 4096
  · exact read_block slab5857_0 room (by omega) at0 hx
  exact read_block slab5857_4096 room (by omega) hx hx

def ink6833 : ℕ := 0x7f8e581cb76d6fae7a9a356ff7531b7bbcd2fedaef298ffeb7b448db75fd2f3ba032ef62a0dd17fe87bf97050cee9bb8e5ffb67e7b86b5833c23ceb9b8bd9f451cf7f77edfc9fb7aad20eeb26ee33bf7a47e3ffffb8f17de27a43477fbf5771e847bb2b478b18e6ffffae6985c57752dddd727c5a3d659a2bdefac36be8cdef12aab9bbe0affedefefafa3e7f2c0ea306cdbef3b63f9ebff6cb3abfded5cbb73f65fdb4fae969b6fc3f09e5ca734b3f6e4d21a6a2fd275ffb4738e6b7ffa1d3bedda3e071f2abe0d2a216b7bed69bf78fdb2fad3c5b641d91e5eab0fd51f77bcca7eb17ee12c6bff99ea64699ab290796afdcfff429a87f2e7d4ef35313affea8176d5d33752bea1ddcfeb3ad7bfcbbcf7dfc5b23efff421fff956969daefeb3dfef9e4dedd459567cb6efbafbf6dafe3ac7d6723c63df1cbb70ff80ce3effacb34ab77c25eb1ab5cf8b69bf577e7dd9ed71ff7a6eefdc7852e5765cf79d7d7febeffe1d3f6553fbd8eff2ab929e2849dbbdeb5f7eee6fa63ebed5bfcbfceeb75fd73ba57af5c3d15afedb8b9ff21ba72d54e9778f0ff6f9eabdd1f56f11db23bb35f35f5ab68b9d9f781e7e4b7b433fbdd75b7fe57dd1cbd9eecb5e713db7cf5f5ef9a6f48f04f54dcb5d5ee3091d0077e543f5eb8ff91fdf5ac738ea4de5d7ddec67fb5ed9debf6d7e4a49b8121fae6bffce5f3fe967b332f5b347304fded7d735f55bb8867997a87566ebfcade36bfb4671822a2afeabfff2b5bfbf8fa9dfdaf0eeb6f65c9d8a55b7be6fa77dbeea6ab9fc2b1f16ab0474722f35ebd4791f76ea3dc19b2fe3c9db3032fb3038dff3f2da0d7bfab77d4a8fd3bf85d4fabfc36c32bcc1358393da9bcdca6b7f7de27b52c7ef783fb5ff3396bf4d9dd6befd7fcbf52ae733ab21eedea76e778b7f5bc24dfd6ebbf2f31f9b5fef7fffadaf575665ebbadb77d8bce1adafe77fb37077327bf2fbb7b737df7df939b7f3f2f21f9dcd2b4274cb70e7d5e6b6ce90bcde3ed8dd4e9eb3e77d7f10956e4cffa9fedfa6e839fb7be5dfe9fff19c957b6f466f3eacf4cf6fef17e72f6dbf369a7ff97eab2fa7f45e5598f7bfbc752ee6bb3bbbd06dfffba8fbfd3d37fce7c023def0af6bcfa1c88ad4649d5ffd2eadcd1a7277bfaf2674d3e8ef35ee9ff1129baf4f13b26bbc5fdeeb25c5f5d29e3e338dc1e93ae7dfff978ffe
def card6833 : Panel := ⟨6833,3416,ink6833⟩
theorem slab6833_0 : block 15 6833 (2^210) ink6833 0 4096=true := by decide +kernel
theorem slab6833_4096 : block 15 6833 (2^210) ink6833 4096 2737=true := by decide +kernel

theorem safe6833 : Sound 16 card6833 := by
  have room : (6833:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6833 by norm_num, show 16<6833 by decide,
    show 2^3416 ≡ 1 [MOD 6833] by decide +kernel, ?_⟩
  intro x hx
  change x < 6833 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6833_0 room (by omega) at0 hx
  exact read_block slab6833_4096 room (by omega) hx hx

def ink8053 : ℕ := 0xb10c9f3e94fdd4fba919bbbb1e9b77eb79bfb4ddb3cb4bb5fdd5efb3a2efafbbf72ea2fe932fe1fbb455ce69df9199897f7fe569b8e41fcfee0b5d466dd9a57ab5a7ffeebb6679f32fd5652adf550c930bf9de1cfff2bfc567e7cf7d592ffbdbece5ef92a57e909953f1fba93bcff7d93c05ff791421f6ed5f7dbe7b0e26f8fbb72f0add3976e2f7f94db90fe7fdbde32dfe69affeda2bfdf6e89bef58dfffecf1e9f5f37e4e9f77abbbead2ff73f8acedfab0fbf8fedb7dfbd5fafbfd3fe8f42fa5c1a80de30bd36cf7dc6b06ddf25518e709225fb5df9f2bdb9f7cf2b3dfa7bb23f5ade0d777c07a5bebdbf5dfa7babf4ddbed4ae96e25db5a3efbdff3ffa40f5ee338e532fdd17f5ff6e5f0a5b78ef735c79d71cdcb7599db7af5bf02bc36ea261d0c786d2ece06c0dbb5f7a596bbfbe3dfc45720adcef63ef3dcf3766e3d8ff9e4d3b9f3cd7af5ce135ff06ff4cbb2f77a3ae2915cc1d8abc7fd5fff1dbed35fb4acacbb3ff5d8972a630f9fa7d6f4d5fae6345d4cefdf5dd6cf50fdc7fd7bfe3fbef1257db94968efceaffd8fcb5aefd7f25c467b753f79222e27b5cf9f372ffbfdf79dedfbadbb54fdc0b3fc4ff69b9337433ceeb7f66acfd24fe293eae0ddbbcfc2f9fb6b4d39d7bef14fed1af9b9d1ad7b9eb1b912ef9f7be347ae599fdb4e4a9bf1aae687733d9c3cf6bdc6bef9ba6ff773d1efd9871ef5a7af2aaf5086e6bcfcaf1d91083f10f7a39bbef46b7d32bdf39ef7f6b9f7e62bce66dcc27e2d17e47f5fcd7ffd317b3bbdafd79db9b7c6dbf47ed3f99efb7bef533d74dbd86bede2e7deffad9eb79b99f6ace9c0dfab7b59b5d557cc7ff3fb1a31fcdf7d3dc1ff3abb9665af76efd81aee7eaf2fe3fbbece778a1fdaeb17ea9fcfb77428cec75adf2c6803fba44adabfe04f7ce87bd4767b9f502f75182fbeff27a976aff8fb9f6c4faf41c58cfffd7bbfcca58ffec1f8f94a9fb67f7f558ca5df9e565b975b5f7fde297c6ed3a1e9fcdc17ecdf9d1affbd3b33b031dc6cf6716ffcf6a7f637e3ecdfbddd36be0ba7fe9fef5b27f3e64f93833a1575e0ec76984c78b3fa2b379cbb26d577bb3f73b7c2bddb2eef4c7cedfedf7fdfe2dd2eba2c153bdf5f0a66bd3fffe47d13aadd39bddf66df2acd0af9acf557db507ff1873967dcf4b3c9f5e6fca2dcbd687d6fdac9f5bceddf378d0f9baf5fb627fabb87f39dce6727d7693eda71b7f8cbbb4b79ce1e7d752b52be734c77792d5359525ee7abbcfdf27f8d07b788eddf9db6efee6edf7af776b9c8b7ffe1ff74c665e6c74eb3f643cb63bfec777ffbb9b94ffc9f5ff3b77c82ab3dbdb5f0fbd6ebc66a55a3ccf46b7717e679d10b5d94f679debec5f6de7ed5f477f7c6edb07faff6f3cbd5ddefffffe402862ffdf8d0d167d9dac2fcbdf
def card8053 : Panel := ⟨8053,8052,ink8053⟩
theorem slab8053_0 : block 15 8053 (2^210) ink8053 0 4096=true := by decide +kernel
theorem slab8053_4096 : block 15 8053 (2^210) ink8053 4096 3957=true := by decide +kernel

theorem safe8053 : Sound 16 card8053 := by
  have room : (8053:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 8053 by norm_num, show 16<8053 by decide,
    show 2^8052 ≡ 1 [MOD 8053] by decide +kernel, ?_⟩
  intro x hx
  change x < 8053 at hx
  by_cases at0 : x < 4096
  · exact read_block slab8053_0 room (by omega) at0 hx
  exact read_block slab8053_4096 room (by omega) hx hx

def group8 := [card8053,card6833,card5857,card4759,card4027,card3539,card2441,card1709,card977,card733,card367]

theorem set8 : legal 16 group8 := (include_one safe8053 (include_one safe6833 (include_one safe5857 (include_one safe4759 (include_one safe4027 (include_one safe3539 (include_one safe2441 (include_one safe1709 (include_one safe977 (include_one safe733 (include_one safe367 (empty _))))))))))))

theorem paid8 : rejects group8 9690712164777231700912800 61 initial=true := by decide +kernel
theorem hop8 (before : Tight 9690712164777231700912800) : Tight 591133442051411133755680800 :=
  carry before (d:=61) (by decide) (by decide) set8 (by decide) (by decide +kernel) paid8

end Window.Hundred
