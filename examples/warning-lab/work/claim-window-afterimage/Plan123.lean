import BinaryCut
namespace Window.Spill

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 3000
set_option Elab.async false

def data123 : Plan := ⟨123,117,[
  0x8000000000000000000000000000000000000000000000000000000000f7,
  0x221b31858182acd0b589c94034631575e89f07b5e32d79cc2ac559fea5b17,
  0x22d0748449ea5ebc382bbcd408a21a73f91c4bd188c1a95c4b71c03008017,
  0x55fb6fc96734bf579b19137e57bd14d610000000000000000000000000077,
  0x80f4d0547b8deeb7f5821728a6d03dbf8da967e14a0502b5e000000000037,
  0x91564c09196dc43462f99b33ce6a6db8dc4ddd11dacc5ac50000000000033,
  0xa77be55fa063d52d889901cd08916e932437843ea00000000000000000057,
  0x21e2efdf45d37c1d11c42f4c672c4c740c3800000000000000000000000069,
  0x23285ec083f6f6378aa83aedf4ba53028fe166f07987a67800000000000038,
  0x3b553bd790fa474b089b860853735beea5a90bee26dcf82fd7fbe000000027,
  0x4bd36784af75fdbc3c88b6e119ef6498b9bea60e36af400000000000000047,
  0x556cd742ad03a0af5e979ab7f8150d894e260000000000000000000000006a,
  0x5825da8ff1c1f7936f06c043f7166644dc28257605bd53f16fc293f4d2e809,
  0x6010172ed470179ef913e5d71b0a3cc1d08de0000000000000000000000067,
  0x7171051a3e3a0336de9412d44ec44d04d46a1a63035ef9a61506000000002a,
  0x7761d1f2031701e163dfc50d9ed6a56800000000000000000000000000007b,
  0x92f17427f74da8eb7c297c2386df4d1367afa51434a7d95c6e248a7400001a,
  0x996bf15f94e268715989c4adb367f2c8dbe1bd25e1567e9ebe17b16b93e00f,
  0x9eb57907dc73edc42a82a3d081e9d248cd87ea069f8500000000000000004a,
  0xa214cd96bb4f3c9f7bc0fa35e6a47deb0df1c051bcd7748bc9027b5233480b,
  0xb3fa66540287bc22d8dd28199cc2950b386c191b7393eafc01a7c699000016,
  0xb7b57cfe268b155041a7bbc35c6e27fdec2ea62f04a000000000000000004f,
  0xcd4c7a287f886c9ee1f11e6dab826eb5800000000000000000000000000075,
  0xcf48f632c27bd433ee14885d7452944f7914b0cb52d83fefdaadd5a000001f,
  0xe0cf4a2d138226af4513d2e22c3afc3f0ea00000000000000000000000006f,
  0xeadffe989355479aba9affd381db04e28dd80b24db2fe06a08e0000000002f,
  0xeaeff7dd37cc8808fea08485178903cf5534a6e0000000000000000000005f,
  0xf939bf85e93f80b36ee86f8e5df77cf8eb68fa5cca311be00000000000003f,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x10804f4dbae072ee28028b43623cc6a148b2b8155fa05a37bce946000000023,
  0x12733dde6496156e56c74583e8397d90504f1b640c7c2de9c80000000000035,
  0x13130c5b2f83c2633ccc6a1241b4c4ce040d693fb178e0a780000000000003b,
  0x1660e7740cc424d056fabe44892db1b196c516bccc197a11c0000000000003a,
  0x16f8fe343358a65e493324c42beb27f7febf65ee8000000000000000000005b,
  0x195fbe16ebc01afa6edf8cb5fc13c060ec8974047699c989541230000000026,
  0x1ca131b429e00e3648a22634791c63151c799a0103546d958bd48000000002b,
  0x1dd73ee29cdcd86c53213bc4fe102ad5c775767e54f7dc79a12188000000024,
  0x1dee8dacf244ab0b17c1d6ff5ab2d4d6c55ac21dc9d0795a512e2cd3800001b,
  0x24aeec7e6bcea88f12bd82c442510a7b393222ffad000000000000000000053,
  0x24da1501a7f1422496fb87946a4a26082d5580000000000000000000000006b,
  0x25ba1b50130fe936a26fa5e9ce8d4eaeaf201770c000000000000000000005a,
  0x276159a118e87afd40de6769144a1d6ecc66fa872dd1800000000000000004b,
  0x28387b244555831ec8929b21b482a182400000000000000000000000000007a,
  0x29c7dd60678becae8dbdd8c49b96916b888e1270532d5400000000000000042,
  0x2bd301a02cd3abc13f5e40156f6b68c0b81d660d6e3c2098bd280c70c1e000e,
  0x30f1aee37f79e394577eb0db67edd971b531540f5fb0000000000000000004d,
  0x32b0778c65b3ebb77b9e50e28d818777c1cd4e600000000000000000000005c,
  0x3536f09420dff01e6f8eb2d2c4a0a7acf1c74ce9b42fd000000000000000046,
  0x358d6ec6a9d6aa883b8314a0986dd0f950eaf41a16c7f663912ae4f3a9c8e84,
  0x373c704656db4a7ab610401a9da582da7900000000000000000000000000072,
  0x38fefbebe840a7afb186da8e8fed467240ed900000000000000000000000066,
  0x3c29da94b1f7daa06a8172c442510a7b393222ffad000000000000000000051,
  0x3d2cd6f3de831f95aa19ab0001f8cce9c0e2d8865c13dda7bdae80000000029,
  0x420044adf7b682eaead5f96b41207b0e1e5b44aea3e338702ae6318e06fe785,
  0x4d419747fc26875a6d79226fc6276eb7879c90bb3d3d830e18bd424e1300011,
  0x4e09261e9035bb77007945b9d6d0cdb692a647809331869c634298000000025,
  0x52935edfc73cb70bab0cd325e9c618a488d000000000000000000000000006d,
  0x53f7fde01e80f73de91602cfa84ecd9d81b64be9c6f445c5800000000000039,
  0x54cc1cf9333066295d2da7b72cb998536b7dc75ff9c9f695180000000000034,
  0x59f10aa150f5b0c0c8bb190e0a7b2066e617f47e95000000000000000000050,
  0x667f5b83ae9c47c5f8e37ccae94fc2b77b65153512c43a274330ed165300013,
  0x6f768aab3848b6482ce315ef364c93cc319c7fde53a0f790b36bc5e18000019,
  0x7539765404a58fc2171fc417f379be175d24f35a9b000000000000000000052,
  0x75cffa3a44930e67de87ac2a36eec9ddabe000000000000000000000000006e,
  0x761fb898d294714895d245d9c678e1dc1b00000000000000000000000000073,
  0x785c17577ce16149426610840e6cb430f118c5d3cd7cb371a58baa6a0800015,
  0x826d6cec72560e85adcf37bbefdb6b89537669076b5de4f601eabafc4d00012,
  0x8b8bce1341534be056797f9ab28c59369a9a260000000000000000000000063,
  0x96d20131882adb29056ae831a96a7b6490acadcf472d52d28c987b72a65000d,
  0x98dccfeaee7f6130818e00ad148d3f6a026ea80330000000000000000000056,
  0xa8fa5b82544f590309b184830af0dbd5edf0432880000000000000000000059,
  0xaae1ef55674ccd3a2dd82c2b54d64af4208b6ce0d8000000000000000000055,
  0xac3e3ba733f2156fd06a18098ad959008aa804b004ddca033f0000000000032,
  0xaf1e78dac0e4edb67149aea40f7f625245bb83223546d525501f11a0000001d,
  0xb75d23022635b794a8003f652b62e96751c7aeaddd289d57405d271b8000018,
  0xbb555304d035db77e5d260f8ebdd3963be29d80000000000000000000000064,
  0xc5af3f7c2fabc36faedf7295968bacf08000000000000000000000000000079,
  0xc73a18b25a7a367151b3efa102fd4bf6037b080000000000000000000000065,
  0xc74cdd338d0a5c870645984d8d44184938adf723760e8f143b6a42dd440b306,
  0xc787141ec81bb6c86e69e595ba2b4aa136896f90650f8000000000000000049,
  0xce43b6a1328c38e56f80f6bb041bdc7bfc6dbee77adfb400000000000000043,
  0xcef6eb77df1243a0e2faadf425564aa88d2ee60000000000000000000000061,
  0xe293d23400c13709d821c1dbc7974764f238ad87a3e7e3e6900000000000036,
  0xe2d023914520fdda16fe7444ddd03eecb000000000000000000000000000076,
  0xf5608ed6edca2148c42f375ec5f35346f29278fa26e3b800000000000000045,
  0xfd6ee1cc64124eacd02aafd61779de774d9bd60bda058d96be200000000002e,
  0x10019772ce694bccf8e8b208d57f64a34d1c676e82a959d60250000000000031,
  0x1028938c24d6b763a758e5869b8479c1b6527ae7af58cb4daa7872060000001c,
  0x11fdd71fbdbf8d081e09392cc66c67d95c5db9849153789c9449880000000028,
  0x12b3f0d7301008b7f03d7562c16c2c217984bb0148f95112dcd736971ed50808,
  0x155015d2be0c196581ca9f61189ced297ac4248a848000000000000000000054,
  0x156c3c274c0588865d3bb8d25b3a7900021a7629ab3da59602f500000000002c,
  0x168e5d63570fad8d640b25ac3283a360125eab1b0a0b58000000000000000048,
  0x175e8c6758a24561a7e30dd84e865dadfd28c5fcd13f3a26b035fb6b85800014,
  0x17a9278bebeda0a226c6b096795d27f1c79fc0e0000000000000000000000062,
  0x18646f84cc1625042615fbea830f4df4b98c4ad9680000000000000000000058,
  0x18ccce1d639bbbc5694ff4227e9821ce3d711800000000000000000000000068,
  0x19d42b8ec2c268ff9121ef01aa7a0c47e108ec821decc9a01f3300000000002d,
  0x1a51ff8354434c67d3b9a33cf11c23a268000000000000000000000000000078,
  0x1aab31416ca30edb3957c4f698ada639dafc73120c8ea95574f7966000000020,
  0x1c49c22e8d1371f8dfa97b4ef661b3fe88d0eafd5fc62dbd9a1edfe000000022,
  0x1dd2bf207f609b289e0e2e8a33b3a4a490263ae3e99024800000000000000044,
  0x1ddaf6d334fd5bb746b751675ccfb86f1c3e566c00000000000000000000005e,
  0x1de80f379435cf025997e4d646a7b986a36f2abe163686f5e612086000000021,
  0x1eb0c0ebc4318f7c0abe24713c89bc0ba4800000000000000000000000000074,
  0x1f1a0fdec03cc4f8638ce330a8fad8456c6b000000000000000000000000006c,
  0x1f1b7f59997c25d38af7da2013d33eda1fb00000000000000000000000000071,
  0x1f1f27b005a4d23737271a0bea44454d04300000000000000000000000000070,
  0x1fb435f31e1358a4a3b4490b8799f16056df1881e5020000000000000000004e,
  0x24e62e7c2fbd46e03b8e0d393020b2ba8fbbb860000000000000000000000060,
  0x259d4a2328e084aa798890f885aee0db1028333fe901a54d0778de56a4b00010,
  0x296c5710b7e5266882fb2f5661b81b59a8889a23f82b7f34000000000000003c,
  0x35058c2e79c87bb1521db6f3357dcba394deba7a00000000000000000000005d,
  0x376c3bc1494bc11bca86ed391b5f4b47f2472aebe60ae8fb27b700ec0000001e,
  0x39194d97975455fe934c12e85f9c6c5dc841fee5d3339d0b1fad9803aaa3000c,
  0x3c264125fbad7ed31ac8ad532b62918620c24a05921cc8eccbd0000000000030,
  0x3e9d3b48450b7ae8d5b11e52f79095bc45783f1c5bdd0000000000000000004c,
  0x4811712341a448f58326b379b31e7ba560b80eee57e940e8000000000000003e,
  0x6a3fe6daaec7e1e23f6c4bcefa040b73d727c0ab14530b400000000000000041,
  0x71f80e575f56c616b01a2170790479049a759f261f6d53400000000000000040,
  0x7d45e34f4f5b9f98c7a4eac56f1548f037e896d0e08b684c000000000000003d],28265328485562014618557680346123354316268,40583087343449579783339496251092231787620,16,242⟩

def node123 (j : ℕ) := data123.xs[j]?.getD 0

def tree123 : Tree :=
  (Tree.branch
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node123 119) 0 2 2)
              (Tree.branch
                (Tree.live (node123 99) 2 2 2)
                (Tree.live (node123 109) 2 2 2)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 110) 3 2 2)
                (Tree.live (node123 59) 3 2 2))
              (Tree.branch
                (Tree.live (node123 115) 3 2 2)
                (Tree.live (node123 107) 3 2 2))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 89) 4 2 2)
                (Tree.live (node123 92) 4 2 2))
              (Tree.branch
                (Tree.live (node123 88) 4 2 2)
                (Tree.live (node123 96) 4 2 2)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 74) 4 2 2)
                (Tree.live (node123 95) 4 2 2))
              (Tree.branch
                (Tree.live (node123 8) 4 2 2)
                (Tree.live (node123 98) 4 2 2)))))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 48) 4 2 2)
                (Tree.live (node123 101) 4 2 2))
              (Tree.branch
                (Tree.live (node123 36) 4 2 2)
                (Tree.live (node123 75) 4 2 2)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 93) 4 2 2)
                (Tree.live (node123 90) 4 2 2))
              (Tree.branch
                (Tree.live (node123 58) 4 2 2)
                (Tree.live (node123 104) 4 2 2))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 114) 3 2 2)
                (Tree.live (node123 116) 3 2 2))
              (Tree.branch
                (Tree.live (node123 91) 3 2 2)
                (Tree.live (node123 105) 3 2 2)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 87) 2 2 2)
                (Tree.live (node123 46) 2 2 2))
              (Tree.live (node123 111) 0 2 2)))))
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node123 43) 2 6 4)
              (Tree.branch
                (Tree.live (node123 100) 4 6 4)
                (Tree.live (node123 94) 4 6 4)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 66) 5 6 4)
                (Tree.live (node123 62) 5 6 4))
              (Tree.branch
                (Tree.live (node123 72) 5 6 4)
                (Tree.live (node123 49) 5 6 4))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.fixed 10 14 8)
                  (Tree.fixed 11 15 8))
                (Tree.live (node123 18) 9 12 7))
              (Tree.branch
                (Tree.live (node123 14) 8 10 6)
                (Tree.live (node123 11) 8 10 6)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 16) 7 8 5)
                (Tree.live (node123 40) 7 8 5))
              (Tree.branch
                (Tree.live (node123 32) 7 8 5)
                (Tree.live (node123 42) 7 8 5)))))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 78) 5 4 3)
                (Tree.live (node123 47) 5 4 3))
              (Tree.branch
                (Tree.live (node123 34) 5 4 3)
                (Tree.live (node123 50) 5 4 3)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 20) 5 4 3)
                (Tree.live (node123 69) 5 4 3))
              (Tree.branch
                (Tree.live (node123 82) 5 4 3)
                (Tree.live (node123 83) 5 4 3))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 44) 4 4 3)
                (Tree.live (node123 108) 4 4 3))
              (Tree.branch
                (Tree.live (node123 85) 4 4 3)
                (Tree.live (node123 63) 4 4 3)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 113) 3 4 3)
                (Tree.live (node123 102) 3 4 3))
              (Tree.live (node123 117) 1 4 3))))))
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node123 118) 1 0 1)
              (Tree.branch
                (Tree.live (node123 103) 3 0 1)
                (Tree.live (node123 81) 3 0 1)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 54) 4 0 1)
                (Tree.live (node123 51) 4 0 1))
              (Tree.branch
                (Tree.live (node123 86) 4 0 1)
                (Tree.live (node123 106) 4 0 1))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 12) 5 0 1)
                (Tree.live (node123 79) 5 0 1))
              (Tree.branch
                (Tree.live (node123 52) 5 0 1)
                (Tree.live (node123 7) 5 0 1)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 61) 5 0 1)
                (Tree.live (node123 70) 5 0 1))
              (Tree.branch
                (Tree.live (node123 57) 5 0 1)
                (Tree.live (node123 76) 5 0 1)))))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 53) 5 0 1)
                (Tree.live (node123 84) 5 0 1))
              (Tree.branch
                (Tree.live (node123 55) 5 0 1)
                (Tree.live (node123 77) 5 0 1)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 65) 5 0 1)
                (Tree.live (node123 71) 5 0 1))
              (Tree.branch
                (Tree.live (node123 30) 5 0 1)
                (Tree.live (node123 22) 5 0 1))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 68) 4 0 1)
                (Tree.live (node123 45) 4 0 1))
              (Tree.branch
                (Tree.live (node123 97) 4 0 1)
                (Tree.live (node123 56) 4 0 1)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 73) 3 0 1)
                (Tree.live (node123 112) 3 0 1))
              (Tree.live (node123 120) 1 0 1)))))
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node123 80) 3 0 1)
              (Tree.branch
                (Tree.live (node123 29) 5 0 1)
                (Tree.live (node123 67) 5 0 1)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 60) 6 0 1)
                (Tree.live (node123 38) 6 0 1))
              (Tree.branch
                (Tree.live (node123 5) 6 0 1)
                (Tree.live (node123 64) 6 0 1))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 19) 7 0 1)
                (Tree.live (node123 41) 7 0 1))
              (Tree.branch
                (Tree.live (node123 35) 7 0 1)
                (Tree.live (node123 39) 7 0 1)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 37) 7 0 1)
                (Tree.live (node123 33) 7 0 1))
              (Tree.branch
                (Tree.live (node123 31) 7 0 1)
                (Tree.live (node123 15) 7 0 1)))))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node123 10) 7 0 1)
              (Tree.branch
                (Tree.live (node123 9) 9 0 1)
                (Tree.live (node123 13) 9 0 1)))
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.branch
                    (Tree.live (node123 2) 17 0 1)
                    (Tree.live (node123 1) 17 0 1))
                  (Tree.fixed 14 0 1))
                (Tree.live (node123 6) 13 0 1))
              (Tree.branch
                (Tree.live (node123 4) 13 0 1)
                (Tree.branch
                  (Tree.live (node123 3) 15 0 1)
                  (Tree.live (node123 0) 15 0 1)))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 17) 9 0 1)
                (Tree.live (node123 21) 9 0 1))
              (Tree.branch
                (Tree.live (node123 25) 9 0 1)
                (Tree.live (node123 24) 9 0 1)))
            (Tree.branch
              (Tree.branch
                (Tree.live (node123 23) 9 0 1)
                (Tree.live (node123 26) 9 0 1))
              (Tree.branch
                (Tree.live (node123 27) 9 0 1)
                (Tree.live (node123 28) 9 0 1))))))))

theorem samples123 : Proof data123 250 125 118 := by decide +kernel
theorem table123 : accepts data123 tree123 0 0=true := by decide +kernel
theorem verified123 : Valid 123 tree123 0 0 := by
  obtain ⟨_,_,law⟩ := samples123.fits
  exact verify law _ _ _ table123

end Window.Spill
