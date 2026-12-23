import BinaryCut
namespace Window.Spill

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 3000
set_option Elab.async false

def data29 : Plan := ⟨29,25,[
  0x17d30eb200001b,
  0x278aac5c000001d,
  0x2ca7667c8800017,
  0x90000000000003b,
  0xd24988113400015,
  0x17e98d703d84fd87,
  0x1c08c5772c7f6c0b,
  0x209a35151172400d,
  0x2fd26830fd36800f,
  0x3fffffffffffffff,
  0x4dd50228f000001a,
  0x5770e7f3d8000019,
  0x5aabb5191da723c5,
  0x6437c9ddc214000e,
  0x659031e092700013,
  0x6a9da4e49934c00c,
  0x71fc23a4ab93d444,
  0x8315cd4a70c00014,
  0x8433a7c54000001c,
  0xa10913a7f7d00011,
  0xddc06da5c01cd809,
  0xe320487a0b29d00a,
  0x116cee2fb2ce1be06,
  0x11a3ba83a38000018,
  0x15e1b4a34ef500010,
  0x17566a2e4ce000016,
  0x1ab65f36d70c4f808],6626740678836188,6899550048452932,26,60⟩

def node29 (j : ℕ) := data29.xs[j]?.getD 0

def tree29 : Tree :=
  (Tree.branch
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.live (node29 24) 0 2 2)
          (Tree.branch
            (Tree.live (node29 26) 2 2 2)
            (Tree.live (node29 23) 2 2 2)))
        (Tree.branch
          (Tree.branch
            (Tree.live (node29 16) 3 2 2)
            (Tree.live (node29 17) 3 2 2))
          (Tree.branch
            (Tree.live (node29 15) 3 2 2)
            (Tree.live (node29 18) 3 2 2))))
      (Tree.branch
        (Tree.branch
          (Tree.branch
            (Tree.fixed 2 8 5)
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.branch
                    (Tree.branch
                      (Tree.branch
                        (Tree.branch
                          (Tree.branch
                            (Tree.fixed 18 24 13)
                            (Tree.fixed 19 25 13))
                          (Tree.fixed 16 22 12))
                        (Tree.fixed 14 20 11))
                      (Tree.fixed 12 18 10))
                    (Tree.fixed 10 16 9))
                  (Tree.fixed 8 14 8))
                (Tree.fixed 6 12 7))
              (Tree.fixed 4 10 6)))
          (Tree.branch
            (Tree.live (node29 21) 3 6 4)
            (Tree.live (node29 10) 3 6 4)))
        (Tree.branch
          (Tree.branch
            (Tree.live (node29 22) 2 4 3)
            (Tree.live (node29 25) 2 4 3))
          (Tree.live (node29 13) 0 4 3))))
    (Tree.branch
      (Tree.branch
        (Tree.branch
          (Tree.live (node29 19) 1 0 1)
          (Tree.branch
            (Tree.live (node29 20) 3 0 1)
            (Tree.live (node29 11) 3 0 1)))
        (Tree.branch
          (Tree.branch
            (Tree.live (node29 12) 4 0 1)
            (Tree.live (node29 4) 4 0 1))
          (Tree.branch
            (Tree.live (node29 7) 4 0 1)
            (Tree.live (node29 1) 4 0 1))))
      (Tree.branch
        (Tree.branch
          (Tree.live (node29 14) 3 0 1)
          (Tree.branch
            (Tree.live (node29 6) 6 0 1)
            (Tree.branch
              (Tree.live (node29 0) 8 0 1)
              (Tree.live (node29 3) 8 0 1))))
        (Tree.branch
          (Tree.branch
            (Tree.live (node29 5) 5 0 1)
            (Tree.live (node29 2) 5 0 1))
          (Tree.branch
            (Tree.live (node29 8) 5 0 1)
            (Tree.live (node29 9) 5 0 1))))))

theorem samples29 : Proof data29 62 27 26 := by decide +kernel
theorem table29 : accepts data29 tree29 0 0=true := by decide +kernel
theorem verified29 : Valid 29 tree29 0 0 := by
  obtain ⟨_,_,law⟩ := samples29.fits
  exact verify law _ _ _ table29

end Window.Spill
