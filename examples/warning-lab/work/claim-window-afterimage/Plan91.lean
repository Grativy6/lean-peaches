import BinaryCut
namespace Window.Spill

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 3000
set_option Elab.async false

def data91 : Plan := ⟨91,86,[
  0x3cc45c2b3c5f90d252fb882a000000000000000004f,
  0x1000000000000000000000000000000000000000000b7,
  0x22f8fed612d83dafce30ee06e00000000000000000057,
  0x26a92171aa5ccf293ed279ed72407d61c03dfe1fc3b17,
  0x3657463446deab8beac2ee267cbaa633b50cad0a08017,
  0xa4ab3e59ec6bd712a3d174b2643475ed6000000000037,
  0x1b1f14a07e9d90949248815d75ef2f200000000000003f,
  0x6f3040b52f1a133e0654faa1484100000000000000004a,
  0x73ba1760787460ff4f6133e743ddb3238b51374ff8200f,
  0x9ee5ceeff4f0426f3ed4e47f696fc086934c000000002a,
  0xc7dca989fdae69e95c1aef1c71b4215a0d40000000002f,
  0xe1a23620a7122df6416a515d248800000000000000004b,
  0xe5ad7cae8061985d03c030aefc7adddb76312bc4d00013,
  0xffffffffffffffffffffffffffffffffffffffffffffff,
  0x1102aba485752a3412ea5e93a003636f21f39c000000027,
  0x16371aa7ea673dd9cb05c2e7006025453e7c0c34000001f,
  0x16b4cfbd66a43677130d1457b3652c00000000000000047,
  0x16fe74d7a0b8a3340227573670000000000000000000056,
  0x1964a198a07367d02cedcf608000000000000000000005b,
  0x1a4efaaeb08e8cc5b469007c80bc4cb4dc4fd73dc00001a,
  0x1b326255d13dc419ee52782ef8000000000000000000055,
  0x1bba0fbb5aa82cb89b48b7b6e3f04e4ba82568d8663280b,
  0x1c563ffd3b79458d644add0a0a00630f40b8894fb000016,
  0x1d51becd577cb63a5d05022d857c512ea58ac39e800001b,
  0x25e283f4070b18ec8bdd423c7b59b1a6f1ed00000000028,
  0x2659c79b9290f471c707c6347299471f926b581c3e4e808,
  0x30b4e88d1f40679d2c20a1f11d000000000000000000053,
  0x359ce64ac3a297873e2d9f41c000000000000000000005a,
  0x3bf199873a85c5753ffb765cba11c8b5e00000000000036,
  0x431a82b3f78bff70f26b83d3e88db67cd3048ba381dff06,
  0x44d3f1abf7631cce541548f4431a47f100000000000003b,
  0x4bd6fdc4f6d5af67dbb67ff880000000000000000000058,
  0x548cc8b69bc24817a4d2959bdb0a4f2cf00000000000035,
  0x56b8c97efdac1d0e69b113a9ff45b459792c545b00f4809,
  0x6827cca55aa674ec867a8bf8cb000000000000000000052,
  0x6bdb5f5bb2e42e1d5eb6f030eafaf723724783580800014,
  0x7024302ccb3fb9babd013534f1b0de8080000000000003a,
  0x733f332663382b63e9de57135d000000000000000000051,
  0x75383d30cea9e215d87e086b527de8d5ff250000000002b,
  0x776be017c75066db832c149cd7251800000000000000044,
  0x776c20e6d6d335d0325183a5713de47b42e00000000002c,
  0x80808eee01d8414813708a4fa8000000000000000000054,
  0x91b3c68ba4d41c513437c28b15db3974cbc24c000000023,
  0x9c528008cf1b734d53a72f7022d6fade6e0000000000030,
  0x9fe3dd9fd95c11fab81b003280000000000000000000059,
  0xa10de7e942071850d5e0ce2cb1c28000000000000000049,
  0xb69d249fb67396750f9979fb190afb861e0000000000033,
  0xc029a5bb5574ae4214cdcee5b4fbe27253b35c2badd8d85,
  0xce961f993f429f5e40a5f1ce29896800000000000000045,
  0xcf06ce5a5d9dbcc9978f60fcc5d8ba528512ab468000018,
  0xe0e084096e786b6fd71747a220687000a2d05652b300012,
  0xe0f4c907cff57fdd2d8d0ec8b0ddd4d98308f222252000e,
  0xe268d71f7267e4e7802883caa3bccb939bd8f014d53000d,
  0xe67ed2114f2419c9f2f3573eaf7598673f2e8b688000019,
  0xf5d6f96c409ca4b8e1e8538740e80ad7aab13bfb1800015,
  0xf627298ef3dc00909631e7cbb3ea892b9271e0000000026,
  0xff406edc3f0a7d4d038e84f9e44d7000000000000000046,
  0x115493482d4b1aba46b7c8d9a5b33558761ebf0000000025,
  0x11750a0ef74df08c37eb8cc5eb4b7c85b8e900aa9cd00011,
  0x14b65dc38b192bdfeb40770ec29aab7d5000000000000039,
  0x199c2c96b0ae4e7ef579cc44f3f6ed59f3a0000000000032,
  0x1a14fd8299da7032442923389d45979b3eb014710b848084,
  0x1a4d51002492663587b5365b96f50000000000000000004c,
  0x1a7344e4e5ed514746ff9769b9b235191000000000000038,
  0x1afb4dae20cc6b4cd3d9982e366355dee19e900000000029,
  0x1c8360a3b18af45751bca5e885e295b0b500000000000034,
  0x1cd164aaa02d43a138d07c015a630000000000000000004d,
  0x1d3da4428c822ed9cb10bbbb390848000000000000000048,
  0x1d54079a6e92c25f089c6e96ea3e88c00000000000000042,
  0x1e8725541401817941ef0222630e12c00000000000000043,
  0x1f074b07bccca4293fe66b148c920000000000000000004e,
  0x1ff65739901c3711216faf6f156e42c00000000000000041,
  0x269880b00e45fb26ec6f7319ec5000000000000000000050,
  0x2bddf685687ee2e51f734902367627f4000000000000003d,
  0x2c7a83955096772b48c3dc08d6df167dcde0000000000031,
  0x2cdcb47c3f10f2f40edc75cdd29a8ee18cd2dbc000000022,
  0x3052f3f3108b77b839c3e1d25ed011e9106c00000000002e,
  0x328523eea323277139e7db5b2451778c000000000000003c,
  0x35253c62b2d0ab01e0d7b7d9afecbf46ddc200000000002d,
  0x35d0585e01c549c9e804b09db192547a2a8dd9dfb9500010,
  0x38fd34c103dfad4155b0add021a0cdad9192750000000024,
  0x3997862ebba4dce9c1c3975f0cbf5c5a955760b078a5000c,
  0x4c55e93b54626b9820f61a74ebe5faf0648d6cc000000021,
  0x61b45bc2229b2d8c92610bd529c76fac404021940000001d,
  0x66f5457bbb3e8efa8a40780b79aaa018000000000000003e,
  0x6937622e3d617d2cc5dae0227c825dd20aa5c8c000000020,
  0x76650040326a8a0e9fc96306bd757288b7e8ca980000001e,
  0xdb83a59442104eafff2a01f38bcfbac00000000000000040,
  0xf602640d404e0b2e0c128fa82cbf6bee3795a9ac0000001c],5769861894226804319944686584172,10037725249234546323842186850660,15,178⟩

def node91 (j : ℕ) := data91.xs[j]?.getD 0

def tree91 : Tree :=
  (Tree.branch
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node91 87) 0 2 2)
              (Tree.live (node91 85) 0 2 2))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 79) 3 2 2)
                (Tree.live (node91 72) 3 2 2))
              (Tree.live (node91 43) 1 2 2)))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 25) 4 2 2)
                (Tree.live (node91 67) 4 2 2))
              (Tree.live (node91 24) 2 2 2))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 49) 4 2 2)
                (Tree.live (node91 31) 4 2 2))
              (Tree.live (node91 63) 2 2 2))))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 61) 4 2 2)
                (Tree.live (node91 39) 4 2 2))
              (Tree.live (node91 80) 2 2 2))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 35) 4 2 2)
                (Tree.live (node91 41) 4 2 2))
              (Tree.live (node91 65) 2 2 2)))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 81) 3 2 2)
                (Tree.live (node91 62) 3 2 2))
              (Tree.live (node91 40) 1 2 2))
            (Tree.branch
              (Tree.live (node91 88) 0 2 2)
              (Tree.live (node91 77) 0 2 2)))))
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node91 68) 2 6 4)
              (Tree.live (node91 75) 2 6 4))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 50) 5 6 4)
                (Tree.live (node91 34) 5 6 4))
              (Tree.live (node91 60) 3 6 4)))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.fixed 10 14 7)
                  (Tree.fixed 10 14 7))
                (Tree.live (node91 7) 9 12 7))
              (Tree.live (node91 9) 6 10 6))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 19) 7 8 5)
                (Tree.live (node91 27) 7 8 5))
              (Tree.live (node91 36) 5 8 5))))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 29) 5 4 3)
                (Tree.live (node91 56) 5 4 3))
              (Tree.live (node91 55) 3 4 3))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 22) 5 4 3)
                (Tree.live (node91 17) 5 4 3))
              (Tree.live (node91 28) 3 4 3)))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 51) 4 4 3)
                (Tree.live (node91 70) 4 4 3))
              (Tree.live (node91 76) 2 4 3))
            (Tree.branch
              (Tree.live (node91 86) 1 4 3)
              (Tree.live (node91 84) 1 4 3))))))
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node91 71) 1 0 1)
              (Tree.live (node91 82) 1 0 1))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 58) 4 0 1)
                (Tree.live (node91 37) 4 0 1))
              (Tree.live (node91 74) 2 0 1)))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 33) 5 0 1)
                (Tree.live (node91 45) 5 0 1))
              (Tree.live (node91 64) 3 0 1))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 53) 5 0 1)
                (Tree.live (node91 44) 5 0 1))
              (Tree.live (node91 59) 3 0 1))))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 47) 5 0 1)
                (Tree.live (node91 48) 5 0 1))
              (Tree.live (node91 57) 3 0 1))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 54) 5 0 1)
                (Tree.live (node91 20) 5 0 1))
              (Tree.live (node91 32) 3 0 1)))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 52) 4 0 1)
                (Tree.live (node91 66) 4 0 1))
              (Tree.live (node91 78) 2 0 1))
            (Tree.branch
              (Tree.live (node91 83) 1 0 1)
              (Tree.live (node91 73) 1 0 1)))))
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node91 69) 3 0 1)
              (Tree.live (node91 42) 3 0 1))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 12) 6 0 1)
                (Tree.live (node91 26) 6 0 1))
              (Tree.live (node91 46) 4 0 1)))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 21) 7 0 1)
                (Tree.live (node91 11) 7 0 1))
              (Tree.live (node91 38) 5 0 1))
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 23) 7 0 1)
                (Tree.live (node91 18) 7 0 1))
              (Tree.live (node91 30) 5 0 1))))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node91 16) 7 0 1)
              (Tree.live (node91 14) 7 0 1))
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.branch
                    (Tree.live (node91 4) 17 0 1)
                    (Tree.live (node91 3) 17 0 1))
                  (Tree.fixed 14 0 1))
                (Tree.live (node91 2) 13 0 1))
              (Tree.branch
                (Tree.branch
                  (Tree.live (node91 5) 14 0 1)
                  (Tree.live (node91 1) 14 0 1))
                (Tree.fixed 11 0 1))))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.live (node91 8) 9 0 1)
                (Tree.live (node91 0) 9 0 1))
              (Tree.live (node91 10) 7 0 1))
            (Tree.branch
              (Tree.live (node91 15) 7 0 1)
              (Tree.branch
                (Tree.live (node91 6) 9 0 1)
                (Tree.live (node91 13) 9 0 1))))))))

theorem samples91 : Proof data91 186 94 87 := by decide +kernel
theorem table91 : accepts data91 tree91 0 0=true := by decide +kernel
theorem verified91 : Valid 91 tree91 0 0 := by
  obtain ⟨_,_,law⟩ := samples91.fits
  exact verify law _ _ _ table91

end Window.Spill
