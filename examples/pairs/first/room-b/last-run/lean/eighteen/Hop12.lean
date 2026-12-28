import Hop11

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink293 : ℕ := 0xdab53fd57bd78df3aebeeefe45cd237e6ef5eb6af593ffdf6fcbe53abfca32e11c59b4b3e
def card293 : Panel := ⟨293,292,ink293⟩
theorem slab293_0 : block 15 293 (2^210) ink293 0 293=true := by decide +kernel

theorem safe293 : Sound 16 card293 := by
  have room : (293:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 293 by norm_num, show 16<293 by decide,
    show 2^292 ≡ 1 [MOD 293] by decide +kernel, ?_⟩
  intro x hx
  change x < 293 at hx
  exact read_block slab293_0 room (by omega) hx hx

def ink439 : ℕ := 0x71abb2c73eb4e7d5aef8055fb5ec000f4bdb1d6735ef79fb475719cb74d8fbb6fd21e3fc2f67d1bbaf7a96d35bded9772eedf7ed2dc75e
def card439 : Panel := ⟨439,73,ink439⟩
theorem slab439_0 : block 15 439 (2^210) ink439 0 439=true := by decide +kernel

theorem safe439 : Sound 16 card439 := by
  have room : (439:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 439 by norm_num, show 16<439 by decide,
    show 2^73 ≡ 1 [MOD 439] by decide +kernel, ?_⟩
  intro x hx
  change x < 439 at hx
  exact read_block slab439_0 room (by omega) hx hx

def ink877 : ℕ := 0x1d13a97f3ac3f0e2ed7dd7beaeaef9da866fefe8fefdc37e3fbcdb36b9ccc6e5b544b65fdbdc6fbdb58fd3f5fefdd819ea2f52ed9aefabfb7246e45ae3e1af2dd80dcd97ebb6cf3adbdfcdb2db9fed5be4df9a90f374bf9ef017fedf71b9b3f1397d5fffba8536ec2ae79dbff7df
def card877 : Panel := ⟨877,876,ink877⟩
theorem slab877_0 : block 15 877 (2^210) ink877 0 877=true := by decide +kernel

theorem safe877 : Sound 16 card877 := by
  have room : (877:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 877 by norm_num, show 16<877 by decide,
    show 2^876 ≡ 1 [MOD 877] by decide +kernel, ?_⟩
  intro x hx
  change x < 877 at hx
  exact read_block slab877_0 room (by omega) hx hx

def ink1607 : ℕ := 0x74eadf758a7ecbd7c5d8e9793c76e9b326b6eb57f0e6fe6d9aedb7aff53cf59a112aff5dd0ea3acd3dd9c2dfc3f0bd7643ff5e28eb2abcd27cc2ecb98fb4eab18b17ef7473b64c2fa73951fb66bfd2eeee383d6fcef68e3dfeef7dee6f16cc871e5d2d7ae9fcf3dd5e90bebb1e59f08b43ea7c75495f3eccb4bf958e29c32f3e4ab78fbf5be91deef3efebfffdfe3f97b606dec21deae5fee7e53376fb64ef5eb614edbf2bfaf77cb5776a9e346c8f3edc2b75fdceb35ddffd7ffe5e77bfd6af7b6e679bb10ef55bfe
def card1607 : Panel := ⟨1607,803,ink1607⟩
theorem slab1607_0 : block 15 1607 (2^210) ink1607 0 1607=true := by decide +kernel

theorem safe1607 : Sound 16 card1607 := by
  have room : (1607:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1607 by norm_num, show 16<1607 by decide,
    show 2^803 ≡ 1 [MOD 1607] by decide +kernel, ?_⟩
  intro x hx
  change x < 1607 at hx
  exact read_block slab1607_0 room (by omega) hx hx

def ink1753 : ℕ := 0xbfbf9ec78fc6f5df3d8562ffa7d9f4da48ad7fe6015acafdf7b6ebc3dbad977302ff2cb26c7a777e536ef9898bd5f9f8bc7ff8b0bec2e97a4be423397ef47f4c074e9feca733efb3e7bf7ceacbee7deeffef2dd92f557dd56d878f888ef69e563ddad8cf06bf119f4d76352c94fba87e75da842ca5f2e76cec6a29fbe3afdd7e4bcad9ffd2dfcafaa67bdbdb7c7df5983d7f56debffdf7fafc67fda1b6f19fbfea5f57c793515a9fe9975eebe6bcf56f8ef3a48b586ef8baef7bbfc1dedfd8e97b4fbb06c56c3be0b66ef5edf35ebaffd776df9ef4d1bdbecb3f7e
def card1753 : Panel := ⟨1753,146,ink1753⟩
theorem slab1753_0 : block 15 1753 (2^210) ink1753 0 1753=true := by decide +kernel

theorem safe1753 : Sound 16 card1753 := by
  have room : (1753:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1753 by norm_num, show 16<1753 by decide,
    show 2^146 ≡ 1 [MOD 1753] by decide +kernel, ?_⟩
  intro x hx
  change x < 1753 at hx
  exact read_block slab1753_0 room (by omega) hx hx

def ink3067 : ℕ := 0x2ec45ed67fc4db97c5744d2e1e27d92c7f0e0ecff3667af8a973adaefdfe97aff4a0fb666b1f6bbb733b3395acdd7f37dbe7af6db1cf7ed13bfdecdfb5fba6b78dd9a1bb96d7f6e14ffec7abdb4a8d6ab68ddb6ce32bd4c1fa5aedabd34fec4fb4b784be56e9e2868efdfa7fb29964572a18a7def5f57fbf1667b6f3e75decbcc9fd75ce68f3ceb847f33cf17d375edfb957d9be3cf6cbe05ae75395efd76abdbd5757f37e68e49cdfe3797874d2dfec97b1de6f9fb3920c76f30b70eb483e4afe6ba901d93fd43918940eee3e1b7efdcccd3fc934fee8ff28375ac76f58cf19f7361bf4f2557feecbfb7f77fd6f71258f3bbd86b56bfe3ee7ffed7c7bcfd77fdbbed3fef57dfdd5b3f276e9c3637d6fd98757393c7db7eab37fad0f47e13bdf6273bdf87d4fb09fb32ffaaf369fcf74a7370fbcfcaecede5fef7e9dbf1fb6f5debfefe5fab7f1fbd83ee49dff93b786fee4e5cdf75f5f1cdd8bf1df62e5e71df5584b57ddffb26bb39ecc4314b7effbb5fffcffad73475577fbb637d5f135e
def card3067 : Panel := ⟨3067,3066,ink3067⟩
theorem slab3067_0 : block 15 3067 (2^210) ink3067 0 3067=true := by decide +kernel

theorem safe3067 : Sound 16 card3067 := by
  have room : (3067:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3067 by norm_num, show 16<3067 by decide,
    show 2^3066 ≡ 1 [MOD 3067] by decide +kernel, ?_⟩
  intro x hx
  change x < 3067 at hx
  exact read_block slab3067_0 room (by omega) hx hx

def ink3797 : ℕ := 0x19fffbd38eb6f7354fb6cb27a7e2c9ffb5eab9cb49a4fb4afa7f6eca2afbe56ff8923f9c7fad5915fdeec78b87d6be8f1bfef3eb9ee14e35ef04bff82f2edbd997faf4cdbaceda71ab37bf71f6bf9579bb777df6db9ad71ae1b62b7a5f9f9fda62af91b6d2efd7fd96f5e5c5e7f216dbe35f4d9b97a53ffff6f853a6fd36c98e93bfb5f87d3fd7b51fb5db3fff45b4eeb5e603bf377ae02de187d7daaff05ff8d6fc8dd7690ecf7b1d7fe3ef8cbb756bffd18d3fcacf99be9fbf1d9eff59e75d596091c9cc93363fbce0bb3ddf893ebf2ae3df9f9bfdff8eec62ed67cd776d4bdf4fb5317fa6cb37f7fabf3dea9adbbd9674d43dbbfd66cae74f35b6e12388fc496ae7fed3e4ddbb9bc575f30d3f7b4f7dbff1a9c9c4af50d68b7cedfc73b6bdf75d9d7d61b32ddf55ff791fdecf9b767bbff7ee03c2e79c0edcd86edb51e15fbeffb21adb94924f5a891234f6feb4f67de4276ef2b98bdff64cd51bfbcf3ebc19c27fbb9feb7f969a5addadb7576a259b9ddb9f3e5f774defffba8784876aff87a7873fc9fbb4ffad2c9ad15e99a56cd5fef590bebaceaab9adad35bf53e0d6bf3f0acff1f55e485091ad0f237fa64ebf83edf776df746fdf9dadb994917fe4f19289e309a0feef7f9affefc6f5f79ff6f9e1a7ff59ed5defdfde
def card3797 : Panel := ⟨3797,3796,ink3797⟩
theorem slab3797_0 : block 15 3797 (2^210) ink3797 0 3797=true := by decide +kernel

theorem safe3797 : Sound 16 card3797 := by
  have room : (3797:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3797 by norm_num, show 16<3797 by decide,
    show 2^3796 ≡ 1 [MOD 3797] by decide +kernel, ?_⟩
  intro x hx
  change x < 3797 at hx
  exact read_block slab3797_0 room (by omega) hx hx

def ink5987 : ℕ := 0x11f7e2e0d916faffe3fdf6994a82f75f5211639bfa9fefdddaf79b9fc5d7e6653f95b863e42fd9aecdff763b98957de31e77d5931dfe4ffff3fd0fe719caea6556c27c763a957ff9da7a964d7bd573e3baa2f772af7377ffed32ef9f9d6c5bf52d5f5ea7ef9d73fb726fcdb7cdcdfe5fb68e9b4067ec3f47d7adfb3fe61bf73bedad9e165af936a5fbdfb6f61aea5ff7cdff1dffc57e3b6aa76bfdb7fcdbfed9efe5075d4aee35e5d77edd3fdef9fe151b93b768dedafb61df3d6f353aff5fe4db6f0b4fe751b7c4764a1a33aefabed6678ed685b8fb1baf9b00f9c7ad593b1db0edbb7dad66e3d0bfbedfe7ddfca9121ffec7d6bfa076f9ec3bffeef6b1eb55fccd3fe9ffffb59fb8ebf4baab6a39c264f0f4339e577c9fa37cddb5675ffd876577d1e7572427bace1b61df93a9eeafc437c37f7f66d1f1f7bffd2ffbdbf92de96dfecd7578a667951c9f129e33b9f3fa09eee7da7f7bfbf78b269f7ebd9bc0c373771cd53efbe7ee05f8d762a67995dd5b1f393e6b6f4dcf4ffee5df7b7cbd4fbfe3db99cff6f6cde9f5bcac1ab7acb30afa75b6d76deeb77901df7796eefafb68df3a7f0ec5b77677bbfedfeb3f412f777fbd98db327bdaec76f0aecfeebde724dba7cbfb09fffefc8b3f2fbc17f9651f9e529addefe9fbf6933b7ebf287fbd54931dd45fee8b997da277f4934b93d69737aabe5ee73effe80e6057fc2ddd37b7612be3536dfe7fe1ef9eeff3ebeb3fd9a4ebe46736fdd0bf3cbee57f8d83bbb8b38b12ee6efd23afb49897eff0ff7149bfd73b4fe90bda64c73dad5dbdfff8fad53abfe8fddba86cdf19bf16d545eadf68cd7bfa7fe93feae8a17bfb2fec7f6e773b11fea6d7f258ee187955449efe66bb84f1b63717e5b4dd6b2e78bf318e56be2fbff73b3ffdca414fbfb4fc2113d767a93f769d0adf7c9ef94900d59f75d60a5e1f6f1aabba07ff1535f1c74efcc9b5626ef6fcfd87d49c9df9753c925f9ad1af37756dee6ba2975ff5a0877f1bafd6e92e7ac6d3ccdd3dcb7f73aef4e86b3b8d3fd2ed65faa9befb6
def card5987 : Panel := ⟨5987,5986,ink5987⟩
theorem slab5987_0 : block 15 5987 (2^210) ink5987 0 4096=true := by decide +kernel
theorem slab5987_4096 : block 15 5987 (2^210) ink5987 4096 1891=true := by decide +kernel

theorem safe5987 : Sound 16 card5987 := by
  have room : (5987:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 5987 by norm_num, show 16<5987 by decide,
    show 2^5986 ≡ 1 [MOD 5987] by decide +kernel, ?_⟩
  intro x hx
  change x < 5987 at hx
  by_cases at0 : x < 4096
  · exact read_block slab5987_0 room (by omega) at0 hx
  exact read_block slab5987_4096 room (by omega) hx hx

def ink6863 : ℕ := 0x398d16bee4fa6b0766f2eafdf3fb6f2518d669dbfd6fadae2e6194f97f5ffc107f4d5cfa5f37eff8f86eeeb91f9f5bd4b1fa090beab896eadabbaff7cadd5dfb8a1af7d5f517d9e7630346fdf7dfa4971bfb1736765fffa66ffe9534b973d48787fee26f8c6ecbf9fedfca32aa5f667f9a7fc573c955b67bf617fef77f74fb2d0ed2f971f9d7da0c4d6df3fb7776c9439dd6d8f4ef6f394336eabffd177556dbb7fce7d550d7f9a3337fd1cecbce3ffe1facdde347dfe71dda3a7c1df5cfa7ac2df5e5af5fffd1b37677d7f8fcf3cba0ad2aaf7f8427d17dedfdf6fdb8fa0b1ddfaff220fa6f9b62674f8fb77ffcdeb79eecf63ddef439dd7dbbc77fffdfc97b2398fed5d9edffcdd77fd7f6f99fbc95eae73319e4bbc579ec9ea7b93ed7593fed8c46f3ff59eb3f4a103e9fe95e767d7e63e7ff8a72cd3dcfccf3c8be7ba999f927bf9a47c55f4bc2d7cf0d3fd7c819fc767a7ab3391fb7ff3b0ffe2e92f7a3c7e6488dff2fd5ecdf1df8b7a57b77f348b9a75e3f65b9f6efdb4f1a1a4fb7573fbde6d94dc7ffa7ffaac2a078a81a7efe7b7ee1d6df9b976d32d77e6dfe61cebe7a52ccdecceba5f7d17ba6d05259f9b44e83eea5f55aa67f65f53e3f767fd52374f62eed7c9dfbb92993b666fdffde3f3babf36743c5ff8ede46f77c877652fbd49f5f3564ba8fb37def6a3bef7fbd8ef3c7955319f6f3de7cec3db255566e3f9f7fdc9dd348f179577c5c253e5f7e9ed73de6a462d3e2f6ddfd7257164ee7aabd62e7b96fbecafd069be0d6f7dcb4d49bebb5759d78dcffd7daadcf9c7e9e785673caecf4f7cb1dfa7602bf8e4e17ed9292ad6a83602dc7ebb82bd83bafddfbf3dff7ffdefbddb93ba76f6c27cef493453eebb2a6ba78fd6fe825827ffbbe9cf19f16e16da85c31dfe989791786df02ae4fcd87c2fe9abb40ed6bfbf72bff4e5fa446709bb353f87fbb65f665cbfdc1abec2ef7f76fd77fbefdc6bd7f9d1dbfc80169f7e73df9dab3befcc9eef885edf44ba7b6f1b7ac73efddbce6bdc431c587377cd5ff679d8c6e8bf5b71ba0cc7773ea5d7b43e517d3e76e86bd3d89fe5edffb51babd7bcd7de7f199f59f27bc6df40723f45fb7df6c653f859ff197dddd4a35e75897dee2efcd76783c6fd46f0ab7df8b54dafff7fb0bd6357dba3ebba2ed55c9926b87f3ff9ff7977769cffa167feffb9ce767e31b5f
def card6863 : Panel := ⟨6863,3431,ink6863⟩
theorem slab6863_0 : block 15 6863 (2^210) ink6863 0 4096=true := by decide +kernel
theorem slab6863_4096 : block 15 6863 (2^210) ink6863 4096 2767=true := by decide +kernel

theorem safe6863 : Sound 16 card6863 := by
  have room : (6863:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6863 by norm_num, show 16<6863 by decide,
    show 2^3431 ≡ 1 [MOD 6863] by decide +kernel, ?_⟩
  intro x hx
  change x < 6863 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6863_0 room (by omega) at0 hx
  exact read_block slab6863_4096 room (by omega) hx hx

def ink8761 : ℕ := 0x1d17997477bbf96f8b5d93519749633a0edfabfbe92f2f68ea9fdcbb777b863b27aa0d5e9bebf2d6eb2db8f5ffdbbff7a6f7627cbb25dd66e984eadce46efb3ef95f9e4ec1fafdfbe5fdf9f7b927f7737eb885d25f5da4ce9a47ffcbebf438b27df4fcdb0ff9d37f7cf9e5d67dc9b6f5db7e28f7f6da5fbf248f0d2bff8f2fbfeeddb49f4aed96dbcd1dae9f573efb973ad65effe6ff1b106c7347fc5af0afb7b07adeaf7c3db27bddec6e3ab8597bf309abfdddedebda8d95dafea59219cfb8e7b2bbdc1b8dd9f3c5b46ffb7dab49afaafb8f6d9f7ae4dff2bd2e4f355b79a952e3cbf4e3556fbbeee7a37f03ab64fe46e6ecc73d7eae66bf777abf70ff705d37ffe74fdb9512ab807fdd87ffe0818e6d1dec8fe23bbdd1fb6fdf4bdf8d3bed8fde7ffa9127edfdc5c916b5e9e7a9f5dffe42d3ff57fd6db97f3d0fbf53ff3fbda4da8d96b4ffb67348f9fa7783d579ffb7db41757a66faef92a868fcdbce77d5b7cfa9ebfcf7fd6e2b635eee6edabcf9e67bcfdfa3ac70fd92ebe0ffb9773f19ea6779cdbd8191f1c531fcadaadbbf5e9f9ccbb750edf3f579f7e09337cfb75f8acfaffbd288e56756699eedf6fad0afefb2dfbefeca9e0fede6af77a0ffa99e96fc5bfc5bef6a0df4d577152e79a46efe8e1866b2a6db73b5ebd79d9158bb11e64a7a676b57777d73c3ed8cde1a555fccbb9b31336a7c7aa4972c16dffe3f7963fde7bdfedaf6ea69b7ef63ffb2ef7b8fbe7dd55d39fb3fe23dffbaf3cd15ff3fab33a2bcabd76e79dab6a83092ebfb7ba7bc2723be37f8f0de97fd3fd1e46bb93e74f1dd9efcf77d6f1db3295dba96ec6b38e5b679fc976e637ffcde1b268167b8fbba6ff6fd6971bb2ec7e2e47e4c2d6562fdf9a5b6b26e837b3ddfecfd9bfdfe7bc7bf4fd18e22fbabcecbff6bddc836578f27f48cdf82577fdef3cb5acf6ffa579ddbad5b49cfa3755fae75d7dd67a6cfee7357db9b5e7c117cbd73be7d23f7ef4cafedcbf4bd8c0fcf5b322ca7ffdc333f8ebff7be7cf34edfeafecdf7dfb19f979c88d7bb91d5d1bfccddb39dc91dba561f897a0a2f7ee9ff6cdd9f5c471f19f7c955bfed568dfcfbfceef9f6bbe7b6b37fe5abf9fa7dc74fffee7db2affd63b9cdf9dd4f77aabaf53411eb7addb713c4b3de2db4dd548ff0af8989c54fbf737bd75fff33d6df97fcfcadfb676b770dafdbea96924d72333e776f46f802bb486ff47d0557c66ca2379e3ff651b3c6aaff63ae9c31cf7c385e2f8f0fdeb77dc97eabe778b3f434ff6f6336efeddfb1fff7cc573f9dc3756516df19af1fe8f4393f787bfea9e660fe3beeedded6fbf76eb642cdd9affeed3fa8d5bead6efbff9cb6581ef29b32b3afafffcbfa6af8f5ce5927332cdf999fd1fae6b7bc3a0c8ff1bff693f245c59df396b6ff1e3fba777ffad46ab88ffcf9fb1235b6916f3bea8decaf7e79a548eb66f3bfce7b498f73dfd438dbf0db1bfbb67cd36fbecabb343572b3de57dc9ff94f076eee705e07bde5b077abdcb9bd9f13e5bdd6106948fb737d92ff7
def card8761 : Panel := ⟨8761,365,ink8761⟩
theorem slab8761_0 : block 15 8761 (2^210) ink8761 0 4096=true := by decide +kernel
theorem slab8761_4096 : block 15 8761 (2^210) ink8761 4096 4096=true := by decide +kernel
theorem slab8761_8192 : block 15 8761 (2^210) ink8761 8192 569=true := by decide +kernel

theorem safe8761 : Sound 16 card8761 := by
  have room : (8761:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 8761 by norm_num, show 16<8761 by decide,
    show 2^365 ≡ 1 [MOD 8761] by decide +kernel, ?_⟩
  intro x hx
  change x < 8761 at hx
  by_cases at0 : x < 4096
  · exact read_block slab8761_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab8761_4096 room (by omega) at4096 hx
  exact read_block slab8761_8192 room (by omega) hx hx

def ink9491 : ℕ := 0x7ad2647ccff7ca7e4b4fdf98a5aebd597e467ea37756d4db2dd049ecfdbd4e7aa3ffee545cffbc7da7d6ebfd32ff7f8d5b6dbefe7bf1ff42f92b9d51c287bf98f37faf7b6e2b7657fd9b42ee3884c7abb3deafbdce0bf8a14a76befccab0936662fb71ccad36bbd3f8bf8e87e57ed5fde77ef7dbb0c6d78fa7647dc9bfd33cd1feb99c70fe58ee6f6d9fc86ef7593bbbb6edf5f06bd6d749bbf7fe6ff92e39cfa795ddfb71959bdd7bdbe3b9696ea1cdd3791eca2b62fc5fff17fea71ec2efd377efe6f56fdee9936d8f3f5f1d667bef6fffcf63bcef27eff63b1ef8b374ed94e3d1bfd37e3f65f8f5ff79e7e374a3af93bffebfedd9ad371a626165f7ccf546d6db45c78d944e4bf7e4f7ef277cfed5e9de3a3c67a54fc88e1d255cdbbb3d43faac47ffbfff23b99ef84afe7f6c7c67fdea4f9367c5d8dee6ff7d8f42f7be7befefc76bdbdbef7bf451d79efb8a36d3a9bfcd2cb6d07dde53e96fd722f8dd577776db86fe5a258353f3a79fbaad5f798eefa41b17f727dffd86bf2c56fafc5e8f0effffeeeebf3ecf7bd9abf979e6bdf85c6ee939d9bacdea55fe27653ff6d6377f60dce39fdb67f18872ebeda5ee3f47ff6d396ba676296ba4ff3ebdfa723f74feedf6eb7fabbf6f95f2eb3b4f3575eeffe3ff7b7fc777e93d7ecf1729cfdb7a235d8b065be83ce7bbdebbfacbf3d6ef342ab02915ebb9edaf5af7ee65fbeeb7bfede5fdad5fd5dfa279fffdfa73d7ddfe7f11a49f6b9347efa70dffcdfff5fcdbf27b3ffeb8bd7bc9fb784d2e9fb1eb7e7d4956f594f595f4f3fb1f21b4bb6a35bf9ecbf6c2ef4c87ea727f4cfa77c9d9641ff2b4cefabb378682dc73c7f75ff10861067f7a6dcb166d9bfcfcfa7b5ffbe6b9e44af8f6fcff311e7f95dc55ec5d6fae271467f7672f2430c36bcb6c37bf49fff637eff2b7fdf2bd25e8dd22da391b4baddebe01f35c60ec4bf4e67a8b779e11ddad3d5dfcf8a6e7f91664d86c2ae3cd3f376bda6fc6fba13bfff98f4fefdd52ab3ba9c6fafa04cff7b2d4763b6d777f6b27efd1b7e671a75a4c86f8bf92f6b9feb56fe33b93deddd8efeef5bd7a96ddcd97eeba3fedd9c77dda77ead87a60ec5403f5af9ef7a714fc555f471f1d18da2e7f377afd7b8bcf1bfd51f82ea3d564593cff5b8dff7b6bf3ecb3af4fb860aeedf32ffe12a7665f3de2bd2de79bf779bee95f5fb1dbc39f71f779f77f67c7bc5fff7faa491d3ed3da7dfae9e3b9616d0961cadefc44deb39f9f7fcdfbefdecf5b9b7ac6d854fcf96fbd62f4fb6f9f4fbe7aca2e7fb5ef354f26213ddf77bdfc0aff76fbcb8c773ed3fb6df7cfadde59c7697ffb6bbf356badfbefcacbac6978ff76fdf1c7f50eb09bdf831df6e6c9afbe3bb44be4687bf9fae15ceababed5dbeffb8edafdfe66fb9133b9c58eaedf377b72fb9e36dfb797c2ebcdf71b367ffa9b4b73b7b7fdd63dd9ebb878fff9e48fbfda77d2e0bfe93fe6b8b373faf772ef7db61f4bf7f7e4abecf7791e6fe126cdd5b5f2d0757b67e0ebacd786d71275f7c9616fbbcc24b974a0649e953fe7edda3fff8afeb3cd35454d9f7ecb7fdedee5cfeaf3b51de0a9fa9dc7ca14ee2fa9f933d55bacff5fb48f77961fdfefde7d53fbff4b087e136ca759cb7960f16bf2ac9d3f63f8b1fb9fbfdfaabade1333f
def card9491 : Panel := ⟨9491,9490,ink9491⟩
theorem slab9491_0 : block 15 9491 (2^210) ink9491 0 4096=true := by decide +kernel
theorem slab9491_4096 : block 15 9491 (2^210) ink9491 4096 4096=true := by decide +kernel
theorem slab9491_8192 : block 15 9491 (2^210) ink9491 8192 1299=true := by decide +kernel

theorem safe9491 : Sound 16 card9491 := by
  have room : (9491:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 9491 by norm_num, show 16<9491 by decide,
    show 2^9490 ≡ 1 [MOD 9491] by decide +kernel, ?_⟩
  intro x hx
  change x < 9491 at hx
  by_cases at0 : x < 4096
  · exact read_block slab9491_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab9491_4096 room (by omega) at4096 hx
  exact read_block slab9491_8192 room (by omega) hx hx

def group12 := [card9491,card8761,card6863,card5987,card3797,card3067,card1753,card1607,card877,card439,card293]

theorem set12 : legal 16 group12 := (include_one safe9491 (include_one safe8761 (include_one safe6863 (include_one safe5987 (include_one safe3797 (include_one safe3067 (include_one safe1753 (include_one safe1607 (include_one safe877 (include_one safe439 (include_one safe293 (empty _))))))))))))

theorem paid12 : rejects group12 5624043567677125526551547131200 73 initial=true := by decide +kernel
theorem hop12 (before : Tight 5624043567677125526551547131200) : Tight 410555180440430163438262940577600 :=
  carry before (d:=73) (by decide) (by decide) set12 (by decide) (by decide +kernel) paid12

end Window.Hundred
