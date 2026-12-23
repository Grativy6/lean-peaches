import BinaryCut
namespace Window.Spill

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 3000
set_option Elab.async false

def data46 : Plan := ⟨46,42,[
  0xdeb6fe7889e347c1800001d,
  0x131d7d4e2b22bdc6147d2286,
  0x14000000000000000000005d,
  0x16dd362dde9de8fba0278325,
  0x1d434f21acde3d5400000025,
  0x30c821c238bab7a990bb300d,
  0x35deee2beeb190f83ca8600b,
  0x39232b0374fb1e578000001c,
  0x40532b774fc490000000002d,
  0x419b3c793542ee000000002a,
  0x4dfbb418ec7f303cf2992d63,
  0x6e3ec048dc5733f7caaaa407,
  0x722c129a863e77c5d205800e,
  0x793c285b5b4e20d3c000001b,
  0x7aea9ef3ecd425c780e00011,
  0x8792889d15fa2a14bb2ac00c,
  0x87f9c26b05da65fd6ba00012,
  0x913051abf1b3780000000029,
  0x10fccdf50c82f44d000000023,
  0x15cbdd8a22a7d6e7bb9400015,
  0x1641e9e0e21938086c1000016,
  0x16696a2add58dc0000000002c,
  0x18567c800db1d5e8000000026,
  0x19537b3e4c17799b08800001a,
  0x1cf985178887fb0e000000022,
  0x1de60f8f17b63e0000000002b,
  0x1f61b64972bc780000000002e,
  0x20493b45b3221d64000000024,
  0x22230e234c6fc1dfb0000001e,
  0x30156708675ae080000000028,
  0x341fc2e0be0f673cd073df9c4,
  0x3609936f4b3840fb4e6e23809,
  0x3cb7aa43505e381c2a9350808,
  0x4c6ad69e251a4a5b00000001f,
  0x5890d02437f2fb52df1800014,
  0x5ecd5d78cc491f5f110000019,
  0x6080d050515555b44d2400013,
  0x67d8f7f22fd1f240000000027,
  0x6b7e5ca9134689f6000000020,
  0x8d06423d22eab3d6a30000018,
  0xbabce5971e348d5fd58000017,
  0xf1c80b4e966b38a6000000021,
  0x114e06bf730457869035600010,
  0x1ea0d75d88bb3719ac65b0000f],80172048393011564,426680167816376676,15,93⟩

def node46 (j : ℕ) := data46.xs[j]?.getD 0

def tree46 : Tree :=
  (Tree.branch
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.live (node46 38) 0 2 2)
            (Tree.live (node46 42) 0 2 2))
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 32) 3 2 2)
              (Tree.live (node46 29) 3 2 2))
            (Tree.live (node46 39) 1 2 2)))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 30) 4 2 2)
              (Tree.live (node46 27) 4 2 2))
            (Tree.live (node46 34) 2 2 2))
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 15) 4 2 2)
              (Tree.live (node46 21) 4 2 2))
            (Tree.live (node46 7) 2 2 2))))
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.live (node46 24) 2 6 4)
            (Tree.live (node46 16) 2 6 4))
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.fixed 10 14 7)
                  (Tree.fixed 10 14 7))
                (Tree.fixed 8 12 7))
              (Tree.live (node46 9) 7 10 6))
            (Tree.live (node46 23) 4 8 5)))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 1) 5 4 3)
              (Tree.live (node46 22) 5 4 3))
            (Tree.live (node46 20) 3 4 3))
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 12) 5 4 3)
              (Tree.live (node46 26) 5 4 3))
            (Tree.live (node46 28) 3 4 3)))))
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.live (node46 41) 1 0 1)
            (Tree.live (node46 14) 1 0 1))
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 31) 4 0 1)
              (Tree.live (node46 17) 4 0 1))
            (Tree.live (node46 35) 2 0 1)))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.fixed 5 0 1)
              (Tree.branch
                (Tree.branch
                  (Tree.branch
                    (Tree.live (node46 4) 12 0 1)
                    (Tree.live (node46 3) 12 0 1))
                  (Tree.fixed 9 0 1))
                (Tree.fixed 7 0 1)))
            (Tree.live (node46 19) 4 0 1))
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 5) 7 0 1)
              (Tree.live (node46 8) 7 0 1))
            (Tree.branch
              (Tree.branch
                (Tree.live (node46 0) 9 0 1)
                (Tree.live (node46 2) 9 0 1))
              (Tree.fixed 6 0 1)))))
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.fixed 3 0 1)
              (Tree.branch
                (Tree.live (node46 18) 6 0 1)
                (Tree.live (node46 10) 6 0 1)))
            (Tree.live (node46 36) 2 0 1))
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 6) 4 0 1)
              (Tree.live (node46 25) 4 0 1))
            (Tree.live (node46 13) 2 0 1)))
        (Tree.branch
          (Tree.branch
            (Tree.branch
              (Tree.live (node46 11) 3 0 1)
              (Tree.live (node46 37) 3 0 1))
            (Tree.live (node46 40) 1 0 1))
          (Tree.branch
            (Tree.live (node46 43) 0 0 1)
            (Tree.live (node46 33) 0 0 1))))))

theorem samples46 : Proof data46 96 45 43 := by decide +kernel
theorem table46 : accepts data46 tree46 0 0=true := by decide +kernel
theorem verified46 : Valid 46 tree46 0 0 := by
  obtain ⟨_,_,law⟩ := samples46.fits
  exact verify law _ _ _ table46

end Window.Spill
