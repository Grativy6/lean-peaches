import BinaryCut
namespace Window.Spill

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 3000
set_option Elab.async false

def data14 : Plan := ⟨14,11,[
  0x1800001d,
  0x1d37800e,
  0x2ac4ebc4,
  0x6883a808,
  0x7d25300d,
  0x89c6e686,
  0xb9bd5b25,
  0x16d2fc00c,
  0x21f553263,
  0x256179809,
  0x32a42e00b,
  0x7d27c7407],142959596,99899492,16,31⟩

def node14 (j : ℕ) := data14.xs[j]?.getD 0

def tree14 : Tree :=
  (Tree.branch
    (Tree.branch
      (Tree.branch
        (Tree.live (node14 3) 0 2 2)
        (Tree.branch
          (Tree.live (node14 2) 2 2 2)
          (Tree.live (node14 7) 2 2 2)))
      (Tree.branch
        (Tree.branch
          (Tree.fixed 2 6 4)
          (Tree.branch
            (Tree.branch
              (Tree.branch
                (Tree.branch
                  (Tree.fixed 10 14 8)
                  (Tree.fixed 11 15 8))
                (Tree.fixed 8 12 7))
              (Tree.fixed 6 10 6))
            (Tree.fixed 4 8 5)))
        (Tree.branch
          (Tree.live (node14 5) 3 4 3)
          (Tree.live (node14 1) 3 4 3))))
    (Tree.branch
      (Tree.branch
        (Tree.live (node14 9) 1 0 1)
        (Tree.branch
          (Tree.live (node14 6) 4 0 1)
          (Tree.branch
            (Tree.live (node14 4) 6 0 1)
            (Tree.live (node14 0) 6 0 1))))
      (Tree.branch
        (Tree.branch
          (Tree.live (node14 8) 2 0 1)
          (Tree.live (node14 10) 2 0 1))
        (Tree.live (node14 11) 0 0 1))))

theorem samples14 : Proof data14 32 12 12 := by decide +kernel
theorem table14 : accepts data14 tree14 0 0=true := by decide +kernel
theorem verified14 : Valid 14 tree14 0 0 := by
  obtain ⟨_,_,law⟩ := samples14.fits
  exact verify law _ _ _ table14

end Window.Spill
