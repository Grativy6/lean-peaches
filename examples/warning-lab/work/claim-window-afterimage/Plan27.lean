import BinaryCut
namespace Window.Spill

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 3000
set_option Elab.async false

def data27 : Plan := ⟨27,23,[
  0xb4f206408017,
  0x3cc7ce1149b17,
  0x16000000000037,
  0x2664fce656a808,
  0x3d105de36aa00f,
  0x4da1534800001b,
  0xffffffffffffff,
  0x186137201209706,
  0x1976423cd100013,
  0x253ed699f000016,
  0x2ae56bbc64ce80b,
  0x2c8af5f2c00001a,
  0x37212ac3d5d9985,
  0x48e2ff2e6f00012,
  0x5b1ca8397b20809,
  0x5e18428e6800014,
  0x6d2cf23cd100011,
  0x8ce648223800015,
  0xb4991c0289a000e,
  0xf014bdb68000019,
  0x118ba66dc8000018,
  0x1651b1071b3f000d,
  0x17263501d509a484,
  0x34a7ab709e19000c,
  0x354af05d83900010],40100636780,820943563620,15,50⟩

def node27 (j : ℕ) := data27.xs[j]?.getD 0

def tree27 : Tree :=
  (Tree.branch
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.live (node27 24) 0 2 2)
          (Tree.branch
            (Tree.live (node27 3) 2 2 2)
            (Tree.live (node27 20) 2 2 2)))
        (Tree.branch
          (Tree.branch
            (Tree.live (node27 22) 2 2 2)
            (Tree.live (node27 15) 2 2 2))
          (Tree.live (node27 23) 0 2 2)))
      (Tree.branch
        (Tree.branch
          (Tree.live (node27 13) 2 6 4)
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.fixed 10 14 7)
                  (Tree.fixed 10 14 7))
                (Tree.fixed 8 12 7))
              (Tree.fixed 6 10 6))
            (Tree.live (node27 11) 5 8 5)))
        (Tree.branch
          (Tree.branch
            (Tree.live (node27 7) 3 4 3)
            (Tree.live (node27 9) 3 4 3))
          (Tree.live (node27 18) 1 4 3))))
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.live (node27 16) 1 0 1)
          (Tree.branch
            (Tree.live (node27 14) 3 0 1)
            (Tree.live (node27 19) 3 0 1)))
        (Tree.branch
          (Tree.branch
            (Tree.live (node27 12) 3 0 1)
            (Tree.live (node27 17) 3 0 1))
          (Tree.live (node27 21) 1 0 1)))
      (Tree.branch
        (Tree.branch
          (Tree.live (node27 8) 3 0 1)
          (Tree.branch
            (Tree.live (node27 10) 5 0 1)
            (Tree.live (node27 5) 5 0 1)))
        (Tree.branch
          (Tree.branch
            (Tree.fixed 7 0 1)
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.branch
                    (Tree.live (node27 0) 17 0 1)
                    (Tree.live (node27 1) 17 0 1))
                  (Tree.fixed 14 0 1))
                (Tree.fixed 12 0 1))
              (Tree.live (node27 2) 11 0 1)))
          (Tree.branch
            (Tree.live (node27 4) 7 0 1)
            (Tree.live (node27 6) 7 0 1))))))

theorem samples27 : Proof data27 58 31 24 := by decide +kernel
theorem table27 : accepts data27 tree27 0 0=true := by decide +kernel
theorem verified27 : Valid 27 tree27 0 0 := by
  obtain ⟨_,_,law⟩ := samples27.fits
  exact verify law _ _ _ table27

end Window.Spill
