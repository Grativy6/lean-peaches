namespace WallCount
abbrev Zed := Int
def below (a b : Int) := a < b
def weak (a b : Int) := a ≤ b
def bothI (a b : Prop) := a ∧ b
def equalI (a b : Int) := a=b

def xStart : Int :=
  1688076732

def xStop : Int :=
  1690286444

def yStart : Int :=
  -173241302

def yStop : Int :=
  -172337454

def numX : Int :=
  2209712

def numY : Int :=
  903848

def total : Int :=
  3113560

def slotX (n : Int) :=
  bothI (weak 0 n) (below n numX)

def slotY (n : Int) :=
  bothI (weak numX n) (below n total)

def available (n : Int) :=
  bothI (weak 0 n) (below n total)

def xCut (n : Int) :=
  xStart + 1 + n

def yCut (n : Int) :=
  yStart + 1 + (n-numX)

def xRank (i : Int) :=
  i - xStart - 1

def yRank (i : Int) :=
  i - yStart - 1 + numX

def xInside (i : Int) :=
  bothI (below (2000000*16389537) (i*19418)) (below (i*239698092) (2000000*202579217873))

def yInside (i : Int) :=
  bothI (below (2000000*(-8409999)) (i*97090)) (below (i*239698092) (2000000*(-20654479409)))

def dimensions : Prop :=
  bothI (equalI (xStop-xStart) numX) (bothI (equalI (yStop-yStart) numY) (equalI (numX+numY) total))

theorem count_law : dimensions := by
  unfold dimensions bothI equalI total numX numY xStart xStop yStart yStop
  omega

theorem x_law (i : Int) : xInside i ↔ xStart<i ∧ i≤xStop := by
  unfold xInside bothI below xStart xStop
  omega

theorem y_law (i : Int) : yInside i ↔ yStart<i ∧ i≤yStop := by
  unfold yInside bothI below yStart yStop
  omega

theorem split_law (n : Int) : available n ↔ slotX n ∨ slotY n := by
  unfold available slotX slotY bothI weak below numX total
  omega

theorem disjoint_law (n : Int) : slotX n → slotY n → False := by
  unfold slotX slotY bothI weak below
  omega

theorem x_forward (n : Int) : slotX n → xInside (xCut n) ∧ xRank (xCut n)=n := by
  unfold slotX xInside xCut xRank xStart numX bothI weak below
  omega

theorem y_forward (n : Int) : slotY n → yInside (yCut n) ∧ yRank (yCut n)=n := by
  unfold slotY yInside yCut yRank yStart numX total bothI weak below
  omega

theorem x_backward (i : Int) : xInside i → slotX (xRank i) ∧ xCut (xRank i)=i := by
  unfold slotX xInside xCut xRank xStart numX bothI weak below
  omega

theorem y_backward (i : Int) : yInside i → slotY (yRank i) ∧ yCut (yRank i)=i := by
  unfold slotY yInside yCut yRank yStart numX total bothI weak below
  omega
end WallCount
