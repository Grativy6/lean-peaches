import SevenExactly
noncomputable section
namespace HighClocks
open Guard DialSets ArcBox EverySquare SevenExactly
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
abbrev K := ℝ
def centerI (x y : Int) : Report := (x,y)
def twice (p : Report) : Report := (2*p.1,2*p.2)
def secure := BandCases.passes
def ratio (x y : Int) : K := (x:K)/(y:K)

def p100 : Report :=
  centerI 8440447670511 (-866180301128)

def p101 : Report :=
  centerI 8442286561037 (-865427474060)

def p102 : Report :=
  centerI 8446163200735 (-863841281942)

def p103 : Report :=
  centerI 8449531104290 (-862464207746)

def p104 : Report :=
  centerI 8451368066375 (-861713483130)

def p110 : Report :=
  centerI 84403836646411 (-8662065094242)

def p111 : Report :=
  centerI 84417632971072 (-8656416669761)

def p112 : Report :=
  centerI 84452859794477 (-8642001081360)

def p113 : Report :=
  centerI 84495299985709 (-8624646597074)

def p114 : Report :=
  centerI 84514322238744 (-8616872682074)

def p120 : Report :=
  centerI 422019183232053 (-43310325471212)

def p121 : Report :=
  centerI 422088164855358 (-43282083348803)

def p122 : Report :=
  centerI 422264298972387 (-43210005406802)

def p123 : Report :=
  centerI 422476499928543 (-43123232985368)

def p124 : Report :=
  centerI 422571611193718 (-43084363410369)

def t100 : K :=
  ratio 58 10000

def t101 : K :=
  ratio 1724 10000

def t102 : K :=
  ratio 5234 10000

def t103 : K :=
  ratio 8281 10000

def t104 : K :=
  ratio 9942 10000

def t110 : K :=
  ratio 0 1000

def t111 : K :=
  ratio 125 1000

def t112 : K :=
  ratio 444 1000

def t113 : K :=
  ratio 828 1000

def t114 : K :=
  ratio 1000 1000

theorem tens_law : secure (twice p100) (twice p101) (twice p102) (twice p103) (twice p104) := by
  unfold secure BandCases.passes BandCases.convex BandCases.positiveT BandCases.steps
    BandCases.increases BandCases.bothI BandCases.sideI
  decide

theorem elevens_law : secure (twice p110) (twice p111) (twice p112) (twice p113) (twice p114) := by
  unfold secure BandCases.passes BandCases.convex BandCases.positiveT BandCases.steps
    BandCases.increases BandCases.bothI BandCases.sideI
  decide

theorem fine_law : secure p120 p121 p122 p123 p124 := by
  unfold secure BandCases.passes BandCases.convex BandCases.positiveT BandCases.steps
    BandCases.increases BandCases.bothI BandCases.sideI
  decide

theorem apply_law {p q r s t : Report}
    (h : secure (twice p) (twice q) (twice r) (twice s) (twice t)) : OnlyHyperbolas p q r s t := by
  intro a b c d e g nz hp hq hr hs ht
  obtain ⟨p0,h1,h2⟩ := hp
  obtain ⟨q0,i1,i2⟩ := hq
  obtain ⟨r0,j1,j2⟩ := hr
  obtain ⟨s0,k1,k2⟩ := hs
  obtain ⟨t0,l1,l2⟩ := ht
  have cert : Certified p0 q0 r0 s0 t0 := BandCases.box_law h h1 i1 j1 k1 l1
  exact OneEllipse.anchor_law _ _ _ _ _ _ _ _ _ _ _ cert nz h2 i2 j2 k2 l2

theorem eight_law : Possible 8 := by
  refine ⟨(atTick s80),(atTick s81),(atTick s82),(atTick s83),(atTick s84),(coarse s80),(coarse s81),(coarse s82),(coarse s83),(coarse s84),?_,?_,?_,?_,?_,?_,?_,?_,?_,apply_law (p:=coarse s80) (q:=coarse s81) (r:=coarse s82) (s:=coarse s83) (t:=coarse s84) (eight_corner.1)⟩
  all_goals norm_num [Correct,SevenExactly.scale,InCell,posX,posY,numerX,numerY,denom,atTick,s80,s81,s82,s83,s84,mark,moment,coarse,step]

theorem nine_law : Possible 9 := by
  refine ⟨(atTick s90),(atTick s91),(atTick s92),(atTick s93),(atTick s94),(coarse s90),(coarse s91),(coarse s92),(coarse s93),(coarse s94),?_,?_,?_,?_,?_,?_,?_,?_,?_,apply_law (p:=coarse s90) (q:=coarse s91) (r:=coarse s92) (s:=coarse s93) (t:=coarse s94) (nine_corner.1)⟩
  all_goals norm_num [Correct,SevenExactly.scale,InCell,posX,posY,numerX,numerY,denom,atTick,s90,s91,s92,s93,s94,mark,moment,coarse,step]

theorem ten_law : Possible 10 := by
  refine ⟨t100,t101,t102,t103,t104,p100,p101,p102,p103,p104,?_,?_,?_,?_,?_,?_,?_,?_,?_,apply_law  tens_law⟩
  all_goals norm_num [Correct,SevenExactly.scale,InCell,posX,posY,numerX,numerY,denom,t100,t101,t102,t103,t104,ratio,p100,p101,p102,p103,p104,centerI]

theorem eleven_law : Possible 11 := by
  refine ⟨t110,t111,t112,t113,t114,p110,p111,p112,p113,p114,?_,?_,?_,?_,?_,?_,?_,?_,?_,apply_law  elevens_law⟩
  all_goals norm_num [Correct,SevenExactly.scale,InCell,posX,posY,numerX,numerY,denom,t110,t111,t112,t113,t114,ratio,p110,p111,p112,p113,p114,centerI]
end HighClocks
