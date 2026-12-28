import CutPairs

namespace Cases7
open SevenDesk SevenDesk.Site CutPairs
def porch : Row := shape ⟨17,7,47,0,0,0,0⟩
def dust : Row := shape ⟨16,6,47,0,1,0,0⟩
def equalQ : Row := shape ⟨17,7,45,0,0,0,0⟩
def received : Row := packet 22 64 17 54 7 47 71
def rival (b : Bool) : Row := if b then dust else porch
def answer (b : Bool) (y : Row) := SevenDesk.read (protocol b) y
def displayed (x : Row) (q : ℤ) (b : Bool) (y : Row) := x=y ∧ q=answer b y

theorem vectors : realized porch ∧ realized dust ∧ realized equalQ := by
  exact ⟨⟨⟨17,7,47,0,0,0,0⟩,by unfold sound;decide,rfl⟩,
         ⟨⟨16,6,47,0,1,0,0⟩,by unfold sound;decide,rfl⟩,
         ⟨⟨17,7,45,0,0,0,0⟩,by unfold sound;decide,rfl⟩⟩

theorem figures :
    porch=packet 24 64 17 54 7 47 71 ∧ dust=packet 22 64 17 54 7 47 73 ∧
    equalQ=packet 24 62 17 52 7 45 69 ∧
    answer false porch=797 ∧ answer true dust=797 ∧ answer true porch=783 ∧
    answer false equalQ=765 ∧ answer true equalQ=765 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem allowed (b : Bool) : possible received 797 b (rival b) := by
  cases b
  · refine ⟨balanced _, Or.inr ⟨rfl,ab,?_⟩⟩
    intro s ne
    cases s <;> first | rfl | contradiction
  · refine ⟨balanced _, Or.inr ⟨rfl,p,?_⟩⟩
    intro s ne
    cases s <;> first | rfl | contradiction

theorem exactly (b : Bool) (y : Row) : possible received 797 b y ↔ y=rival b :=
  ⟨fun h => unique h (allowed b),fun e => e.symm ▸ allowed b⟩

def agreementAt (k : ℤ) := ∀ b c y z,
  possible received 797 b y → possible received 797 c z → (y ab≤k ↔ z ab≤k)

theorem cutoff (k : ℤ) : agreementAt k ↔ k<22 ∨ 24≤k := by
  constructor
  · intro h
    have e : (24:ℤ)≤k ↔ 22≤k := h _ _ _ _ (allowed false) (allowed true)
    omega
  · intro h b c y z left right
    rw [(exactly _ _).mp left,(exactly _ _).mp right]
    have abVal (u : Bool) : rival u ab=if u then 22 else 24 := by cases u <;> rfl
    rw [abVal,abVal]
    split_ifs <;> omega

end Cases7
