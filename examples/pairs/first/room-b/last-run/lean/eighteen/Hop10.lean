import Hop09

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink1609 : ℕ := 0x1f82bff9b90f337ff7f9932ffe7f7bf575b88f6dbb656cdfb6f7dff2bcdc87c7ff60b6f47b6fdd3a579befcf7ff46df8dfb3de9f42957377dff38bd7a8c85ee72f9efff0e85edf988b59dd5493f6beec0f95addef7a1dd576beb77cff967f66f6abb3dfdbee9e7ba59ef3cf5d4a5dd1fecd55e6cee5fbd3c7d1bf3555e5e367777f996dd6efbd6b3ddf3e7cbb9392f7152a6aba9fd67cbdaf13a06f012873d9fd718478dee39187aeddf7d597adf9525e71f9cb7bdffb4b6af58dacbf1eddbb53eda98c7a59dc2f6ffe
def card1609 : Panel := ⟨1609,201,ink1609⟩
theorem slab1609_0 : block 15 1609 (2^210) ink1609 0 1609=true := by decide +kernel

theorem safe1609 : Sound 16 card1609 := by
  have room : (1609:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1609 by norm_num, show 16<1609 by decide,
    show 2^201 ≡ 1 [MOD 1609] by decide +kernel, ?_⟩
  intro x hx
  change x < 1609 at hx
  exact read_block slab1609_0 room (by omega) hx hx

def ink1877 : ℕ := 0x2febee70d319d81d4554f8d967c4fe72d95bc6be09c79aff6ee7559eebcc69bd6ecf3c7bd51aa715bb00b5f35abff85cf443f8acb7ebfd6f605fbadfaae37cde65ddb6cd5e5be37f9cf9f85cb3f0922eee6d99abd5f9fddf4f7d63036ac7eafdfec2e67927b891fd8dcfd2eab13fbe2d30a2b3fd4c6dfbee087f547b9fbbedffdf19def7e795fbb6e623fedf7af2a8e5bf5d33b5c735cef9db4f1e97faae645dafe9dbc05b5e7ef3f3bdff7106a8b17dafffedd0cd377dd31b673ecab45d1cb7f7ffe3f37ff957f6ff7cbe0b389d69fe7f6ccc6cbbd516337c7f98ec6fe7b73ff125f708b73ab4da5f3bf
def card1877 : Panel := ⟨1877,1876,ink1877⟩
theorem slab1877_0 : block 15 1877 (2^210) ink1877 0 1877=true := by decide +kernel

theorem safe1877 : Sound 16 card1877 := by
  have room : (1877:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1877 by norm_num, show 16<1877 by decide,
    show 2^1876 ≡ 1 [MOD 1877] by decide +kernel, ?_⟩
  intro x hx
  change x < 1877 at hx
  exact read_block slab1877_0 room (by omega) hx hx

def ink2011 : ℕ := 0x6f5ae7799bfdc5aebbddf771d7db0d71ccb325f089b926beca97fb796b9aeaa54ebe8528ec65dffdee7d7f1cafd77e4fde16e9fbffb6f2f73ea5f3df3b93e3f17b765accc69effeef28680dad0ffbe5efdb774fdf9fe5dd7fe382b9a97df6fcbef0e6d29594b9f7b75f8ddf7f87f637540722eb395bdfbf92bf61f3f1296d26f737b0fdb8e616d31cf1ea7a1cbfb2c5b7cc1dddcd6b46f1e1fbd5331fb4bb5f7d66fc2e78e4dceebbeceee18b4e83f88751b6dbdbfc3e6daa2db6bbeee86595c9dc7a710f44b4e6f3d60a8ff3ef779ffffafefe79677dc9fa721db7ebab9fcb9ffd492eaa9327bc4ffc4f61431f24ff3f5f5d37c413fcf9bd9d5fde
def card2011 : Panel := ⟨2011,402,ink2011⟩
theorem slab2011_0 : block 15 2011 (2^210) ink2011 0 2011=true := by decide +kernel

theorem safe2011 : Sound 16 card2011 := by
  have room : (2011:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2011 by norm_num, show 16<2011 by decide,
    show 2^402 ≡ 1 [MOD 2011] by decide +kernel, ?_⟩
  intro x hx
  change x < 2011 at hx
  exact read_block slab2011_0 room (by omega) hx hx

def ink3083 : ℕ := 0x79277c74b8fe345adcc3597ef6fd7ff1f0efd4bffeebabbb7fa9cfa583e9fcb2773c3d69dda23bcfe45fdfbfdf77efee6fc657abb2deb9737e0f5dffb396d8def8ecd6c86acfef0f907de3cccfb33f9aff60eb9edfb07bedfa77cf4636fc769ce1cfa760f687b9b473a56e37a832c5f41ac07a7cfcfa07ab6ed6ffdf76aa3d7c1efbff12c9e77a9fffbddf78de1ee3ebff38e9f3dd7d76a204bd9243b87773fb43d4bb5e2e76ead9bd51d8ea867ff6e6ff8ac9bd3cbe9257ee54372bff4ba3e8b6be712ea6bfe33616cd0dbf86ffdd7d45ffdb39176d14cfbafde87dfee7dde83b96b8787fbc7db7adf2daf6ebd85d8f5aedbcd979353d9ec59596476edb8ce7df5edf3f51e52fb8f872f9bad7c76bb9bb7ba163ffb1b27eb7f3b1ee2fbfe5bfdc3cc954dfa0b1fddce997dfadffbb462f7d8dcbf5bcd27ab7597f9cfc7dc99f5c1f7b283dede1946d349403d0c7789257bc9d83f2e9c3fbffbecfc6ec5fdd797ffefef3904ed7efd2eea5cf7661d3e7dd3ed65410dd5ea4877fa38def96f17fbff
def card3083 : Panel := ⟨3083,3082,ink3083⟩
theorem slab3083_0 : block 15 3083 (2^210) ink3083 0 3083=true := by decide +kernel

theorem safe3083 : Sound 16 card3083 := by
  have room : (3083:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3083 by norm_num, show 16<3083 by decide,
    show 2^3082 ≡ 1 [MOD 3083] by decide +kernel, ?_⟩
  intro x hx
  change x < 3083 at hx
  exact read_block slab3083_0 room (by omega) hx hx

def ink4289 : ℕ := 0x876fc665c49d64f0e379bf556df395dea2dbf5dff5e18f57be61cf5dd6d774d0621bef2197ebab9fbd33ded7bcf44b5dab3c1af2d8e2dfd0dea3faeb7e9ec64ab29ce97fe0c3ef75fbbaddca3eeefb4b7b8dbb27f505dd2497eeeb3da5f3efdb66f6a7bf7ecbbfd676dcea0ec66bdb1be5a65ef57effef79fc7fe653c39fafaf1de2ecbb9559afeae563ff933d94bc9d5577a996ff33cdde95b59725f6ffc7f663ccd7fff6ff63e3afe67aff8d7ef577d77efddfd51ff3373f2c69f80ffeed5a1388fffe4bb7cccfb565e4b95f5d665bedc93ddf7f9ed9dc11bcbd874e99b28fdb6873be9c4b9fb3f27b7fe76fbd63d2bf1fbf31fbfdb6bf7353193bff9e66df3fe773eb8ff9baabbffb1bff7a3739fa5cbbfe7fe3ef363fc93f419f92fa5adee3aae3fd974284bdbf6efd795b6b55f75f3aa5f9f7ef0ae26b6cd66ffaf6ad0b9cb137d7cacb34c3368728674d32fc3e3d9d9cdf57da7c7cee89733b9e2ffca6f505c5fbde2f7a3bef633713d4be31c37a84a393873f9d5c87950fdecf32df63fc3719bb191c1af5d6fd3f55eebffdd5fe6ffa733ab7377bed74dc5706bd90dbfea3097572f32377377d8a77d1bd71fdf1eddf0efd77adddf087df663adebfa4d4fd86a8bbf6d97dfec3ae7fdddbd537dfaf8c89366bfa71b9fb676b9c7fc76f77960f3efcd94bff7efdade3fddd9f8f9f3bc89ee7b2f2d7bff3faf7fdb5e83fcfeb8e6d6f4c33d15efbb272ff1a0beff6df95f57f1ba7ff
def card4289 : Panel := ⟨4289,1072,ink4289⟩
theorem slab4289_0 : block 15 4289 (2^210) ink4289 0 4096=true := by decide +kernel
theorem slab4289_4096 : block 15 4289 (2^210) ink4289 4096 193=true := by decide +kernel

theorem safe4289 : Sound 16 card4289 := by
  have room : (4289:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4289 by norm_num, show 16<4289 by decide,
    show 2^1072 ≡ 1 [MOD 4289] by decide +kernel, ?_⟩
  intro x hx
  change x < 4289 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4289_0 room (by omega) at0 hx
  exact read_block slab4289_4096 room (by omega) hx hx

def ink4691 : ℕ := 0x7672eebfbbdabdb4fe89daf956ffba4e26e85eeb6eec2db695cf7ff4f70ae39dbaab4db5ddbf26ecf1c171b3cdde6fef7dfbc87cab682368e2defebd17d656abdfee55d4d7fea432df71f7a7f997d77ec1fcbd805b7eff33bc3877b6f4ee40bf4efdc8bc105ffb7a7f6dc6f5dbff33d8c9efe0bce3dc47e935f6cbfb1bf5edee687e377d57ddd1e2d305d67ebf36ef8425b5de9ff237715febbef5bdee7bf38cbd5f4e5b2b4e677eb95fbfc0ce21b3dcefef6756fd9cdfd9abf3db724a56ecbb953df5bf79ae06ed1eb9d8739aa8553bf6f8652777d6f7dded65fd6bfaa774eed6fdb0cdff199de2fedb9bb76e452c3d1aa91a6fdd6bff7c7bf6ebb3a71af56dd6b2eea7dbffd9d96c7d66bde5c7ed7fb072b468bde2bf5abeb5dfe5d2f33df73e6db27b1e52737bf1989bb3e1a1ff7fffa775fd9151eb307d7666c8565ef3ebfd73eedb8b3a73c9c8ba7fe75e66dcdbf2bacff49f76aab71b0035ab7f177d7fe21afb67bddfdcabbfe750c4399ebdf9fc835dfdc595bf98e34fc777d7dcde4fcb7beebddd4b1f6cbbb47dd3a5f5cd926eceeb32ecabfbf6dffcb79f88e2ac5b737fbdce5f6b2a7efd32005a7c17e6cdbdf9d89d6ec40bbb4ebbbebef3fe67e6dbacb56ebd4e46ceef0b567fdca6de8f43472afd942c6fffafa1676ff99b6f484fb81a16bc46ecbff9ca7b93bf37dcb7ebbdfbf735fd7bd263a75efc1b3bf759f67dbc96366bc8eeee365f7ebfd6fa98efff3efe7bf7e9f8f7bcbffeb427ee7bca76074eab4feb1776b37a59de3d7cf3e9eed72601e55ffb77fcf656ec3ef7d36bfd9bd9f77edfaaba39f
def card4691 : Panel := ⟨4691,4690,ink4691⟩
theorem slab4691_0 : block 15 4691 (2^210) ink4691 0 4096=true := by decide +kernel
theorem slab4691_4096 : block 15 4691 (2^210) ink4691 4096 595=true := by decide +kernel

theorem safe4691 : Sound 16 card4691 := by
  have room : (4691:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 4691 by norm_num, show 16<4691 by decide,
    show 2^4690 ≡ 1 [MOD 4691] by decide +kernel, ?_⟩
  intro x hx
  change x < 4691 at hx
  by_cases at0 : x < 4096
  · exact read_block slab4691_0 room (by omega) at0 hx
  exact read_block slab4691_4096 room (by omega) hx hx

def ink5227 : ℕ := 0x3ff42d5de6c29dbf11255a5b16f8e6d575eb36c5dea5b4ae259ef9913dcbe6e5cf33c52fafaddffdf67aff6d7df73ebbd030f171bbb27b74efafcc6faf78ba5d3a3373741dbdf55365dcc76283eebd76e7beb8dc4f5cb7f8e7de39eaef253d29f5fde41eb7ebefbe66bff7bbb28733990bbbfbfba51d53f7ffcfc7b037a7dbf6bdb81fdff03df00a2ddcb57f1df6ef8037febe1a1d77fdaf1b6ce76ff7dbe535758cfc95fb38ffa9406f20272fef6992b07f92afbef169edea9779f7ff05bb7dabf5fd0eda6f737fb5ffdbb44f31fe76c78daaed86e8dcfcbaeabf7db793ea76fdb9597cbffb0efe66cbf7feeb2e9f4b072e24dd7fd633b4fdc1d3e6e33bcae47f943b6edf2fcfca66bdbba6fbebcf7a7b2fba36bb88fde1adcdf73de07eff95ebdcef613aee1e1def70b3b5ed7ba69da77c786577c9f877cbbf4e71997bbf3598eadb977f94eecfd02afe39abe0e3db5859e66d3302ed3a07d28afbc9f37d03f47c1dad39fbbdbbcfbb3d677e484fcff6860adff713fbdfd9cf6afecadcfff957cfbae937c2f7ec8bc96bf30a7ddef768fe9a476e667af2f7bddc1f0814d1f43be337958b7779c7cb6bd06fdbeb2aeaac9ff73ef7fdae8b9d936c4fef7791eb2bcf7a6f3d3cd8fff7d5772ffffff123741b3afdff6fbe77f3fea97cafe7a7a5ff33f2949ad6e7dccea80b6c06beaec05badb6ebf7f5bf9e7fe5fcdcbcd868df6d37bc77f27ed76cbd73ac35ddddfdcf6c47ef9fbb76cd57b9ebef72877fbd481e51ff3f967ffbb6bff94f53ef38fb07d2f09cbca18efeddba92bee7b49bfe3ebadff25b7ee273deee785f7f8e1f37d17be7f56a77ae5f7adbe1facbfc5ed73e7c0323693f7efbf6fa9bee944db27ef887af6f3acfece65af65dcca54e7bda7a33debefc775435a0fbb7c33ffff
def card5227 : Panel := ⟨5227,5226,ink5227⟩
theorem slab5227_0 : block 15 5227 (2^210) ink5227 0 4096=true := by decide +kernel
theorem slab5227_4096 : block 15 5227 (2^210) ink5227 4096 1131=true := by decide +kernel

theorem safe5227 : Sound 16 card5227 := by
  have room : (5227:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 5227 by norm_num, show 16<5227 by decide,
    show 2^5226 ≡ 1 [MOD 5227] by decide +kernel, ?_⟩
  intro x hx
  change x < 5227 at hx
  by_cases at0 : x < 4096
  · exact read_block slab5227_0 room (by omega) at0 hx
  exact read_block slab5227_4096 room (by omega) hx hx

def ink6299 : ℕ := 0x343bbf3cd8b3121575f4f73badabb7feb067bfbadad81785df0e7e5aefbc8b70f4b75be76feb15ab67b959deddf7f6dcffe918df3399bff2c765b50855aa58bd572a885d3cde4ff2ff0feaae5cfbbf86ce43cd5dcfb1fc92317bdc3767625f1ad665812db6addfe74cfe45f6ee68e97b2339b78f5bd73615aa7ef95cb93cd4446935fecbe557e77e0fdab99af5c5d2d1ff6c19ffef9f76d913f68edf7bf957616331e89bcff1e0b70fbfaeb1ebf8672b89aeafbf265c9faffb3adfba707973f75b9dfd6fe36d3e73fb5cb9ed7f6736691f78ffff68a35f27570dfaeffb535ddcfaacf47af9f927db43fd21f3a477bbfe65f74ec4b8ef4da9deffd7ff73aafc8b575d5f97bc3d8f3c60cfbcfc3790563b1e17bfbe92a9ffabfdf4f5da2073e1f6b90a7bbbfd4efe2f9ef53ddff5be3bcc7bb1bfdd62ff6bfbb8d67199c3975b3dff4be1bddcbe63b1fff61e6ea3a7fdb3a1159bbdc2f9ff9bd16f2d83effb0f5eeaed2fc7b6de37d7b512977fbff05aa2eceb26cfa3ebf3d019e7143b2eef3ba4dee2cd67fb7eb7fd2de7a5e91c9f7d66b76757e33c9e03d7f3ffde24efc7fd0597ffed4d7f58c3a83bf7f93e337b77c90cacfdc7cd8c1bf5df204b83fe4ea72f66df67c77fc78e2df73f13446ff6e8eaeef6fbe93f70f6fdedb7ef363f1f63d5cba82b7ffaff15bd63f3cbdf4ecd6eebdc5f33ad79b9faeb2ffedfaf763f6becde57bf4df72e87353e07dba3ffadf5ff537e97fb683f3db1b4238ff6d851f4effc11f4f17edffbc79279fe475baf99ff266ff9db3e9fb3995f54f71f39c58fbe9be43bd3774bfe2f8b33f756eeffb537af66f41b2bf5e1cffebefe7cdfb7f2956ff6edb596f736f46e1f2fbebe33e03fcfbbd9b6f8fbcafcfb7a23fc8d3aeb747bd4bc9ed93f777f7ecfbaf7d9bf55b6214dfcdb6e0775d525eb9e73e75dc9c614999fac5a2cbbf9bbbfef547d630e66b64f7fb2be74ae2f0feffee9e17ec76ed407cafd63d9867f69bf7dfbba2d67bf7befffb7dfbee1df51e7a2c253cfa977f94baf7fb2d9917bfd2eab30bd7efe72f7f87c3dc5aedabfecb93f69ecb7fedba4b2db73fb7e7d6ff47f6d3f37eebfb75c77ff7
def card6299 : Panel := ⟨6299,6298,ink6299⟩
theorem slab6299_0 : block 15 6299 (2^210) ink6299 0 4096=true := by decide +kernel
theorem slab6299_4096 : block 15 6299 (2^210) ink6299 4096 2203=true := by decide +kernel

theorem safe6299 : Sound 16 card6299 := by
  have room : (6299:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6299 by norm_num, show 16<6299 by decide,
    show 2^6298 ≡ 1 [MOD 6299] by decide +kernel, ?_⟩
  intro x hx
  change x < 6299 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6299_0 room (by omega) at0 hx
  exact read_block slab6299_4096 room (by omega) hx hx

def ink6701 : ℕ := 0x1d6867ad67da6d88d4bf3b599984dfcf9f999efbd2f9492bfe58df8c1fda7f5adffae8e17d57ce3cf6cfcc644edf3f4ff3fe77dfcf93eaffe757fb79fdb691d1e1a5d9db49f573cf18fbfcc25d5666fb52d59507f24af4f6776877ebf7b7abbdefb0dbf78b718ad3d45ceacf6fcb706fe2ffd7db9d2f79f9535eabaf76fc3b8c7ecfe3d85b73f7e28f77dedef74771feb7f3efc324aa5b6ad8d0ef46faab6bdffbfedf4b7cfa40522de29ffa91b6eebf357ef779aeddf664eedeb3ad7ef94fbfbffb467dcaf46f2acf37e4ddafeb05ddf65bbb7fb73f37cb7e667bfd1dfadc54df6ed58cfc3edf8f26f2dafdb7ffaa72af4dfcfcae0f3c2ff5e2d0a5730cf37a2599b753d2a574f6a2728fa7fdbde476ebfbd375e353e2f9dfe715e0fff3e7d65c47fdce59861a8cba1728102fbbdbcfaffa66cf6355ef7f8f7626b42fad2c49efbbfdf9df8f2f3b229b7b3670ddf1d3e242bf8da865a77ea7b574b1d5fdf77792efb795cae55fedce81bef8ad574ed5cd62acdfa6ab85626e6ebc669abd71f31eef9c0d7fbdf8f779017fefbfd4edd7bf79fe8f7f3379fd1ce933fbefbf51c7f5d3ef6f7cd7bffffc1a553fbf31a0c17eafbe9dae1eeb5e9e7e4fa47c07b43fd75124f4fedff68ddf1edf3dbcdb9be5b754a12d9ff55feeffaf4ff18d6e5e6e2f4cfd1fa7bfda5ea4f9c2df86cfe9f82f158e83a6aaeecc3fabb3257dc9dfac94ef5978e5bbd9fb9f5fcd2f6b94e1bebf257fdaf113bffcdbee5b7af21b7bdcafdeaffb40a7dd383e71bfa337ef3eeb647e01dc4fc7be29f7c35f65e6b45f7d7acdfd09bbbdfdfeae9cfd2fde7863ea45f7d917ff5dfaff9f7b5395f5b3fbeef7bd679278f25bf8de0edb3df0a387c197a4bffdbde3c8bb737dcbb8fbe775a9dc9fbc2f2f87adff874b66eb7e57e38b5ed8faaeffccbddde53d9fbb2d0f95c7aeb6080ddbdceea6f901d0ffd596f3cff17f33aa9786fb6f172b1cefcf9a3fbba3cfc99cfefff37c8c7ed366fd5f5eb3cce1bea5b950995fcefd07b02b3fd7873ff7e65565f5278b823437ff0cfdb6216dff94f4bcf91dcd9afbffe2a7aff5f2b7bb8aec6a5bdefbfe607f749b03e57ff35f73bc7b3dbfc997efd67eb783b3ffdcbbf9f7edc5fbf0e1f6e0d6cbfff576ebeb647f56db78f935fc5fd6343fffcbfcfb1f175b9f
def card6701 : Panel := ⟨6701,6700,ink6701⟩
theorem slab6701_0 : block 15 6701 (2^210) ink6701 0 4096=true := by decide +kernel
theorem slab6701_4096 : block 15 6701 (2^210) ink6701 4096 2605=true := by decide +kernel

theorem safe6701 : Sound 16 card6701 := by
  have room : (6701:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6701 by norm_num, show 16<6701 by decide,
    show 2^6700 ≡ 1 [MOD 6701] by decide +kernel, ?_⟩
  intro x hx
  change x < 6701 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6701_0 room (by omega) at0 hx
  exact read_block slab6701_4096 room (by omega) hx hx

def ink8443 : ℕ := 0x1bf74d637f7f573ffa9dbfc6a8feb79729bbfb69ddfb7a6bde6fd7ec9ba6dfd8feb37f1d77e573ec3cbff5dde2757faed5b9bdc62ef6ef77e479d6ec82e7b29f687ebd3faffec45a5d154f7903798d1fd0afbfd1f7e8faa5dcb5c6769ff39c9b2ffe507fdefd6bfbf1fb9ebfb287f3cbcdfcd2aff87b7a9a17f771fcd4c9e67dfab4dabf31eb8fde9bf7adbdf9beee4b26febafb713bebacfe9c9c33a554fd8f38ff7ff1a1bbf7e0cf4df3903b277ff36c5be8ed2d5e5c53d3bbbdf6c7776b9bf76be0b835a1fcfee1f39c6f57f3bec4a56d7edeede25299fbfeff6f58efbc9ed6d955ff87fde9e9ff5b98cff2af5e2de7fb3aefee0bcf6b8b30a9ee8f987cfbfc90f3e7bfce2e3dd464cfff0ef5d506bad17eefa1b6360b576f46ff56ff37bee7f7f75693bb0be7e2327ddc2d5d95c730693266cd24deb3deedeb8bead8a3d87d76ae0d5b57f6fee56e5cfdffd7fdc837d5dff7f9877d3cf14da8236eee7f73c91dfbc7b955777bdf9cd6ef38be2e5feffcb4fe3efcabe4ce6be7f52706c9d5cfa9f5fefb27953e74bbbfe5677f9f7fb7d99bdbcf3eabda3bd79ff75ff7716d586dfee13e39ec3b8f499bffcbeff861bf5f8f90455d1d1ef4a9f5f4db3ffab16fd9d9e63b4abd3f4672ce1f6bf2dbb77ffb7c733704f33cf5cbdfffbffbffdf7f3d97d1c7e3bcbc6d49ffc7d0b445e66b82aefdcc6adddea93fa726d5d79ddbba76773ec15f3933f85f5fe3f9c76b8fbbae7d0d15f67ff52f37c60cccff3394cbfcbcd43db3e8e03ebad2cf779bb7e957e5e7b9aba1fcd3fdb8fe6edddf2ef7963ba2563c2fe3cf9ed7bb2fb0e5acaaa5dbf0394ef83ffdb0aeadadfd70dad78bcc2b1f99dae59ddc6837b83f7bc2debf3a63d77eda5ced0ddeec525e6ef73c8be93a7378835bd4e3dfcbcddd5f9d3ddd3696cb3b07beb763a3fbc3bdeeb56947fe36dc48dfc029a2fd7cd32fa44fa9bcd1beb7bfc9c6aed1f5aefe87ff7fef5fbf52e1b51d84a94ac23fb1fcefbc7efd79cee9ee591be8d2d3f95ea3f72fd047d4fef6fe9dcdb3bf2a79f7ffafd5ed9bb6adf0866bf3dbe7c74282dfd9dbe9f4fc07f64da667c333f69375335eeee7b76e7fc30f7bc18d865e850fae156bf0b57fee8fd2db9fa75ebf6fe21bededb579f7973d4b1df7f5dbe7de68afcf8ff2e2960d3939f2e5ba6f79353452f12277f465e5b338e1bb81d752fb698f66dbb1fcff5563f51cff9ef7795ed7d639f1bde554e25a5e754fb6c587c5f3807fbfd0e15e7cce77fbc59a23ffbf09bf3cfe82b1220e8aaddbbbda474dc60a33fff67d1f87c47deff5f54e5629cb735c8945aba47ee4b7ce7c2fbbb738fb411fb355d738b67a49ff1ff2fab73594bc3ffc8351f91f95ff281cb9e9faab7d8d6e77659370f9e3ebd87b2eacefeeeecfae5eb36eb2bfcff5a6f63ff236ba27daf76dfe7992dd7f963b956fbfeb1b76dbebf58a7c2db9ff2dfcff1ffbee576ffc73777be
def card8443 : Panel := ⟨8443,8442,ink8443⟩
theorem slab8443_0 : block 15 8443 (2^210) ink8443 0 4096=true := by decide +kernel
theorem slab8443_4096 : block 15 8443 (2^210) ink8443 4096 4096=true := by decide +kernel
theorem slab8443_8192 : block 15 8443 (2^210) ink8443 8192 251=true := by decide +kernel

theorem safe8443 : Sound 16 card8443 := by
  have room : (8443:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 8443 by norm_num, show 16<8443 by decide,
    show 2^8442 ≡ 1 [MOD 8443] by decide +kernel, ?_⟩
  intro x hx
  change x < 8443 at hx
  by_cases at0 : x < 4096
  · exact read_block slab8443_0 room (by omega) at0 hx
  by_cases at4096 : x < 8192
  · exact read_block slab8443_4096 room (by omega) at4096 hx
  exact read_block slab8443_8192 room (by omega) hx hx

def group10 := [card8443,card6701,card6299,card5227,card4691,card4289,card3083,card2011,card1877,card1609]

theorem set10 : legal 16 group10 := (include_one safe8443 (include_one safe6701 (include_one safe6299 (include_one safe5227 (include_one safe4691 (include_one safe4289 (include_one safe3083 (include_one safe2011 (include_one safe1877 (include_one safe1609 (empty _)))))))))))

theorem paid10 : rejects group10 1182266884102822267511361600 67 initial=true := by decide +kernel
theorem hop10 (before : Tight 1182266884102822267511361600) : Tight 79211881234889091923261227200 :=
  carry before (d:=67) (by decide) (by decide) set10 (by decide) (by decide +kernel) paid10

end Window.Hundred
