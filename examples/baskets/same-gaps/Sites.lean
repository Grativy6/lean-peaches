import FineGrid

namespace SameGaps
open SunflowerGaps OneBend


set_option maxRecDepth 8192
set_option maxHeartbeats 36000000
def sixtyTwo : Nat :=
plus two (prod (plus two yesN) (prod (plus two two) (plus (plus two two) yesN)))

def twentyThree : Nat :=
plus (plus two yesN) (prod (plus two two) (plus (plus two two) yesN))

def Field62 : Field :=
first (pt (-202) (-67))
  (first (pt (-236) (-150))
  (first (pt (-249) 168)
  (first (pt (-336) (-208))
  (first (pt (-145) (-160))
  (first (pt (-306) 234)
  (first (pt (-253) (-241))
  (first (pt (-175) 220)
  (first (pt (-551) (-70))
  (first (pt (-408) 246)
  (first (pt (-238) 293)
  (first (pt (-510) 228)
  (first (pt (-92) 242)
  (first (pt (-349) 321)
  (first (pt 14 85)
  (first (pt (-177) (-330))
  (first (pt 34 (-94))
  (first (pt 47 (-196))
  (first (pt 79 158)
  (first (pt (-645) (-238))
  (first (pt (-332) (-426))
  (first (pt 24 (-288))
  (first (pt 131 80)
  (first (pt (-168) (-434))
  (first (pt 132 (-186))
  (first (pt 112 (-289))
  (first (pt (-546) (-437))
  (first (pt (-383) (-513))
  (first (pt 114 327)
  (first (pt (-203) (-533))
  (first (pt 99 426)
  (first (pt (-378) 578)
  (first (pt (-262) 625)
  (first (pt 325 16)
  (first (pt (-238) (-622))
  (first (pt (-468) 598)
  (first (pt 292 242)
  (first (pt 165 (-458))
  (first (pt (-349) 661)
  (first (pt 369 199)
  (first (pt 385 (-190))
  (first (pt (-179) (-721))
  (first (pt 115 615)
  (first (pt 367 307)
  (first (pt 69 (-650))
  (first (pt 441 (-100))
  (first (pt 482 (-180))
  (first (pt 276 (-586))
  (first (pt 150 (-711))
  (first (pt (-6) (-797))
  (first (pt 569 34)
  (first (pt 528 336)
  (first (pt (-74) 850)
  (first (pt 356 615)
  (first (pt 363 (-621))
  (first (pt (-71) (-887))
  (first (pt 239 (-758))
  (first (pt 623 (-35))
  (first (pt 647 88)
  (first (pt 660 (-118))
  (first (pt 398 690)
  (first (pt 635 (-320))
  (bare))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def Peaks : Field :=
first (pt (-336) (-208))
  (first (pt (-253) (-241))
  (first (pt (-177) (-330))
  (first (pt 47 (-196))
  (first (pt (-645) (-238))
  (first (pt (-332) (-426))
  (first (pt 24 (-288))
  (first (pt (-168) (-434))
  (first (pt 112 (-289))
  (first (pt (-546) (-437))
  (first (pt (-383) (-513))
  (first (pt (-203) (-533))
  (first (pt (-238) (-622))
  (first (pt 165 (-458))
  (first (pt (-179) (-721))
  (first (pt 69 (-650))
  (first (pt 276 (-586))
  (first (pt 150 (-711))
  (first (pt (-6) (-797))
  (first (pt 363 (-621))
  (first (pt (-71) (-887))
  (first (pt 239 (-758))
  (first (pt 635 (-320))
  (bare)))))))))))))))))))))))

def West : Spot :=
pt (-236) (-150)

def East : Spot :=
pt 132 (-186)

def Inner : Spot :=
pt (-145) (-160)

def DecoyA : Spot :=
pt 165 (-458)

def DecoyC : Spot :=
pt 69 (-650)

def DecoyP : Spot :=
pt (-6) (-797)

def SamePoint : Spot → Spot → Bool :=
fun a b => andB (SameZ (xx a) (xx b)) (SameZ (yy a) (yy b))

def SameThree : Spot → Spot → Spot → Spot → Spot → Spot → Bool :=
fun a c p r s t => andB (SamePoint a r) (andB (SamePoint c s) (SamePoint p t))

def Needle : Spot → Spot → Spot → Bool :=
fun c a p => andB (Live (Area c a p)) (SameZ (Area c a p) (Length1 c a))

def Keep : Spot → Spot → Spot → Bool :=
fun a b p => andB (Live (Area a b p)) (smaller (Length1 a b) (Area a b p))

def Options : Spot → Spot → Spot → Mask :=
fun c a p b => andB (Keep a b p) (Keep b c p)

def AllNeedles : Bool :=
every Field62 (fun c => every Field62 (fun a => every Field62 (fun p =>
  orB (notB (Needle c a p)) (orB (SameThree c a p East West Inner)
    (SameThree c a p DecoyC DecoyA DecoyP)))))

def NeedlesLaw : Prop :=
yes AllNeedles

def EnoughLaw : Prop :=
both (yes (Needle East West Inner)) (yes (Needle DecoyC DecoyA DecoyP))

def MaskLaw : Prop :=
yes (every Field62 (fun b => notB (Options DecoyC DecoyA DecoyP b)))

def ListLaw : Prop :=
both (yes (every Field62 (fun b =>
    orB (andB (Options East West Inner b) (inMask Peaks b)) (andB (notB (Options East West Inner b)) (notB (inMask Peaks b))))))
   (both (yes (every Peaks (inMask Field62))) (both (same (lengthOf Field62) sixtyTwo) (same (lengthOf Peaks) twentyThree)))

theorem enough_law : EnoughLaw := by exact ⟨rfl,rfl⟩

theorem list_law : ListLaw := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem mask_law : MaskLaw := by rfl

/- Each row is checked independently. On this field a translation by 1000 puts
   both coordinates in Nat. Check equivalence before using that faster determinant. -/
def hx (p : Spot) := (xx p+1000).toNat
def hy (p : Spot) := (yy p+1000).toNat
def inBox (p : Spot) := smaller (-1000) (xx p) && smaller (-1000) (yy p)
def cheap (a b c : Spot) :=
  let n := sizeZ (Xdiff a b) + sizeZ (Ydiff a b)
  let x := (hx a*hy b+hx b*hy c)+hx c*hy a
  let y := (hy a*hx b+hy b*hx c)+hy c*hx a
  andB (leb 1 n) (eqb x (y+n))
def cleanRow (c : Spot) := every Field62 (fun a => every Field62 (fun p =>
  orB (notB (cheap c a p)) (orB (SameThree c a p East West Inner)
    (SameThree c a p DecoyC DecoyA DecoyP))))

theorem grid_minimum : yes (every Field62 inBox) := by rfl

theorem bound_box {p : Spot} (h : p∈Field62) :
    ((hx p:Int)=xx p+1000) ∧ ((hy p:Int)=yy p+1000) := by
  have y := List.all_eq_true.mp (show Field62.all inBox=true from grid_minimum) _ h
  simp only [inBox,smaller,Bool.and_eq_true,decide_eq_true_eq] at y
  exact ⟨Int.toNat_of_nonneg (by grind),Int.toNat_of_nonneg (by grind)⟩

theorem fast_test (a b c : Spot) (u : a∈Field62) (v : b∈Field62) (w : c∈Field62)
    (e : yes (Needle a b c)) : cheap a b c=true := by
  have eu := bound_box u
  have ev := bound_box v
  have ew := bound_box w
  have f : 0<Area a b c ∧ Area a b c=Length1 a b := by
    simp only [yes,Needle,Live,SameZ,andB,notB,smaller,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,zz] at e
    grind only
  simp only [cheap,andB,leb,eqb,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · have g : (0:Int)<((sizeZ (Xdiff a b) + sizeZ (Ydiff a b):Nat):Int) := by
      rw [Int.natCast_add]
      have k := f.1
      rw [f.2] at k
      exact k
    exact Int.ofNat_lt.mp g
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,eu.1,eu.2,ev.1,ev.2,ew.1,ew.2]
    have z := f.2
    unfold Area Length1 Norm addZ subZ mulZ mag at z
    unfold sizeZ
    unfold Xdiff Ydiff subZ at z ⊢
    grind

theorem push_row {a : Spot} {t : Field} (h : yes (cleanRow a)) (g : yes (every t cleanRow)) :
    yes (every (first a t) cleanRow) :=
  Bool.and_eq_true _ _ |>.mpr ⟨h,g⟩

theorem row0 : yes (cleanRow (pt (-202) (-67))) := by rfl
theorem row1 : yes (cleanRow (pt (-236) (-150))) := by rfl
theorem row2 : yes (cleanRow (pt (-249) 168)) := by rfl
theorem row3 : yes (cleanRow (pt (-336) (-208))) := by rfl
theorem row4 : yes (cleanRow (pt (-145) (-160))) := by rfl
theorem row5 : yes (cleanRow (pt (-306) 234)) := by rfl
theorem row6 : yes (cleanRow (pt (-253) (-241))) := by rfl
theorem row7 : yes (cleanRow (pt (-175) 220)) := by rfl
theorem row8 : yes (cleanRow (pt (-551) (-70))) := by rfl
theorem row9 : yes (cleanRow (pt (-408) 246)) := by rfl
theorem row10 : yes (cleanRow (pt (-238) 293)) := by rfl
theorem row11 : yes (cleanRow (pt (-510) 228)) := by rfl
theorem row12 : yes (cleanRow (pt (-92) 242)) := by rfl
theorem row13 : yes (cleanRow (pt (-349) 321)) := by rfl
theorem row14 : yes (cleanRow (pt 14 85)) := by rfl
theorem row15 : yes (cleanRow (pt (-177) (-330))) := by rfl
theorem row16 : yes (cleanRow (pt 34 (-94))) := by rfl
theorem row17 : yes (cleanRow (pt 47 (-196))) := by rfl
theorem row18 : yes (cleanRow (pt 79 158)) := by rfl
theorem row19 : yes (cleanRow (pt (-645) (-238))) := by rfl
theorem row20 : yes (cleanRow (pt (-332) (-426))) := by rfl
theorem row21 : yes (cleanRow (pt 24 (-288))) := by rfl
theorem row22 : yes (cleanRow (pt 131 80)) := by rfl
theorem row23 : yes (cleanRow (pt (-168) (-434))) := by rfl
theorem row24 : yes (cleanRow (pt 132 (-186))) := by rfl
theorem row25 : yes (cleanRow (pt 112 (-289))) := by rfl
theorem row26 : yes (cleanRow (pt (-546) (-437))) := by rfl
theorem row27 : yes (cleanRow (pt (-383) (-513))) := by rfl
theorem row28 : yes (cleanRow (pt 114 327)) := by rfl
theorem row29 : yes (cleanRow (pt (-203) (-533))) := by rfl
theorem row30 : yes (cleanRow (pt 99 426)) := by rfl
theorem row31 : yes (cleanRow (pt (-378) 578)) := by rfl
theorem row32 : yes (cleanRow (pt (-262) 625)) := by rfl
theorem row33 : yes (cleanRow (pt 325 16)) := by rfl
theorem row34 : yes (cleanRow (pt (-238) (-622))) := by rfl
theorem row35 : yes (cleanRow (pt (-468) 598)) := by rfl
theorem row36 : yes (cleanRow (pt 292 242)) := by rfl
theorem row37 : yes (cleanRow (pt 165 (-458))) := by rfl
theorem row38 : yes (cleanRow (pt (-349) 661)) := by rfl
theorem row39 : yes (cleanRow (pt 369 199)) := by rfl
theorem row40 : yes (cleanRow (pt 385 (-190))) := by rfl
theorem row41 : yes (cleanRow (pt (-179) (-721))) := by rfl
theorem row42 : yes (cleanRow (pt 115 615)) := by rfl
theorem row43 : yes (cleanRow (pt 367 307)) := by rfl
theorem row44 : yes (cleanRow (pt 69 (-650))) := by rfl
theorem row45 : yes (cleanRow (pt 441 (-100))) := by rfl
theorem row46 : yes (cleanRow (pt 482 (-180))) := by rfl
theorem row47 : yes (cleanRow (pt 276 (-586))) := by rfl
theorem row48 : yes (cleanRow (pt 150 (-711))) := by rfl
theorem row49 : yes (cleanRow (pt (-6) (-797))) := by rfl
theorem row50 : yes (cleanRow (pt 569 34)) := by rfl
theorem row51 : yes (cleanRow (pt 528 336)) := by rfl
theorem row52 : yes (cleanRow (pt (-74) 850)) := by rfl
theorem row53 : yes (cleanRow (pt 356 615)) := by rfl
theorem row54 : yes (cleanRow (pt 363 (-621))) := by rfl
theorem row55 : yes (cleanRow (pt (-71) (-887))) := by rfl
theorem row56 : yes (cleanRow (pt 239 (-758))) := by rfl
theorem row57 : yes (cleanRow (pt 623 (-35))) := by rfl
theorem row58 : yes (cleanRow (pt 647 88)) := by rfl
theorem row59 : yes (cleanRow (pt 660 (-118))) := by rfl
theorem row60 : yes (cleanRow (pt 398 690)) := by rfl
theorem row61 : yes (cleanRow (pt 635 (-320))) := by rfl

theorem all_rows : yes (every Field62 cleanRow) := by
  exact push_row row0 (
    push_row row1 (
    push_row row2 (
    push_row row3 (
    push_row row4 (
    push_row row5 (
    push_row row6 (
    push_row row7 (
    push_row row8 (
    push_row row9 (
    push_row row10 (
    push_row row11 (
    push_row row12 (
    push_row row13 (
    push_row row14 (
    push_row row15 (
    push_row row16 (
    push_row row17 (
    push_row row18 (
    push_row row19 (
    push_row row20 (
    push_row row21 (
    push_row row22 (
    push_row row23 (
    push_row row24 (
    push_row row25 (
    push_row row26 (
    push_row row27 (
    push_row row28 (
    push_row row29 (
    push_row row30 (
    push_row row31 (
    push_row row32 (
    push_row row33 (
    push_row row34 (
    push_row row35 (
    push_row row36 (
    push_row row37 (
    push_row row38 (
    push_row row39 (
    push_row row40 (
    push_row row41 (
    push_row row42 (
    push_row row43 (
    push_row row44 (
    push_row row45 (
    push_row row46 (
    push_row row47 (
    push_row row48 (
    push_row row49 (
    push_row row50 (
    push_row row51 (
    push_row row52 (
    push_row row53 (
    push_row row54 (
    push_row row55 (
    push_row row56 (
    push_row row57 (
    push_row row58 (
    push_row row59 (
    push_row row60 (
    push_row row61 (
    show yes (every bare cleanRow) from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem needles_law : NeedlesLaw := by
  unfold NeedlesLaw yes AllNeedles every
  refine List.all_eq_true.mpr (fun c hc => List.all_eq_true.mpr (fun a ha =>
    List.all_eq_true.mpr (fun p hp => ?_)))
  have f := List.all_eq_true.mp (List.all_eq_true.mp (show Field62.all
    (fun a => every Field62 (fun p => orB (notB (cheap c a p))
      (orB (SameThree c a p East West Inner) (SameThree c a p DecoyC DecoyA DecoyP))))=true from
      (List.all_eq_true.mp (show Field62.all cleanRow=true from all_rows) _ hc)) _ ha) _ hp
  by_cases e : Needle c a p=true
  · have k := fast_test _ _ _ hc ha hp e
    rw [k] at f
    rw [e]
    exact f
  · simp [orB,notB,e]

end SameGaps
