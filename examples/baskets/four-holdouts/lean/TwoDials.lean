import Precision
namespace TwoDials
open Guard Reports
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

abbrev Ticks := List Zed
def eqB (a b : Zed) : Bool := a == b
def ltB (a b : Zed) : Bool := decide (a < b)
def andB (a b : Bool) := a && b
def chooseZ (p : Bool) (x y : Zed) := if p then x else y
def eachB (g : Zed → Bool) (L : Ticks) := L.all g
def nilT : Ticks := []
def tickT (i : Zed) (L : Ticks) := i::L

def thirteen : Ticks :=
  tickT 0 (tickT 4 (tickT 8 (tickT 12 (tickT 16 (tickT 20 (tickT 24 (tickT 28 (tickT 32 (tickT 36 (tickT 40 (tickT 44 (tickT 48 (nilT)))))))))))))

def seventeen : Ticks :=
  tickT 0 (tickT 3 (tickT 6 (tickT 9 (tickT 12 (tickT 15 (tickT 18 (tickT 21 (tickT 24 (tickT 27 (tickT 30 (tickT 33 (tickT 36 (tickT 39 (tickT 42 (tickT 45 (tickT 48 (nilT)))))))))))))))))

def pooled : Ticks :=
  tickT 0 (tickT 3 (tickT 4 (tickT 6 (tickT 8 (tickT 9 (tickT 12 (tickT 15 (tickT 16 (tickT 18 (tickT 20 (tickT 21 (tickT 24 (tickT 27 (tickT 28 (tickT 30 (tickT 32 (tickT 33 (tickT 36 (tickT 39 (tickT 40 (tickT 42 (tickT 44 (tickT 45 (tickT 48 (nilT)))))))))))))))))))))))))

def longRetained (i : Zed) :=
  67008 - 497*i

def longARun (i : Zed) :=
  641*67008 - longRetained i

def longARise (i : Zed) :=
  148*67008 + longRetained i

def longBRun (i : Zed) :=
  396*67008 - longRetained i

def longBRise (i : Zed) :=
  438*67008 + longRetained i

def longLevelA (i : Zed) :=
  308*longARun i - 379*longARise i

def longLevelB (i : Zed) :=
  874*longBRise i + 1078*longBRun i

def longRawX (i : Zed) :=
  longBRun i * longLevelA i + longARun i * longLevelB i

def longRawY (i : Zed) :=
  longBRise i * longLevelA i - longARise i * longLevelB i

def longDen (i : Zed) :=
  2 * (longARun i * longBRise i + longARise i * longBRun i)

def ovalA : Zed :=
  -34842526563720703125000000000

def ovalB : Zed :=
  -130257568359375000000000000000

def ovalC : Zed :=
  -3105468750000000000000000000000

def ovalD : Zed :=
  679324645299836401367187500000000

def ovalE : Zed :=
  -1971002281335449218750000000000000

def ovalF : Zed :=
  -705506244956354464552591371888110387

def baseX : Zed :=
  844590465733440

def baseY : Zed :=
  -86394703248041

def stride : Zed :=
  10000000000000000

def slope (i : Zed) :=
  chooseZ (eqB i 0) 4092519351809986
   (chooseZ (eqB i 3) 4092247458297005
   (chooseZ (eqB i 4) 4092156832578926
   (chooseZ (eqB i 6) 4091975589320112
   (chooseZ (eqB i 8) 4091794356962344
   (chooseZ (eqB i 9) 4091703744870487
   (chooseZ (eqB i 12) 4091431924939423
   (chooseZ (eqB i 15) 4091160129518117
   (chooseZ (eqB i 16) 4091069536489471
   (chooseZ (eqB i 18) 4090888358597860
   (chooseZ (eqB i 20) 4090707191591675
   (chooseZ (eqB i 21) 4090616612169835
   (chooseZ (eqB i 27) 4090073192755570
   (chooseZ (eqB i 28) 4089982632369663
   (chooseZ (eqB i 30) 4089801519751836
   (chooseZ (eqB i 32) 4089620418003962
   (chooseZ (eqB i 33) 4089529871205402
   (chooseZ (eqB i 36) 4089258247107470
   (chooseZ (eqB i 39) 4088986647449391
   (chooseZ (eqB i 40) 4088896119659556
   (chooseZ (eqB i 42) 4088715072222320
   (chooseZ (eqB i 44) 4088534035639488
   (chooseZ (eqB i 45) 4088443521417631
   (chooseZ (eqB i 48) 4088171995026531
   (0))))))))))))))))))))))))

def grad (i : Zed) :=
  (2*ovalA*baseX + ovalB*baseY + ovalD*trillion)*stride +
   (ovalB*baseX + 2*ovalC*baseY + ovalE*trillion)*slope i

def quad (i : Zed) :=
  ovalA*stride*stride + ovalB*stride*slope i + ovalC*slope i*slope i

def secondX (i : Zed) :=
  chooseZ (eqB i 24) baseX (stride*grad i - baseX*quad i)

def secondY (i : Zed) :=
  chooseZ (eqB i 24) baseY (slope i*grad i - baseY*quad i)

def secondD (i : Zed) :=
  chooseZ (eqB i 24) trillion (0-trillion*quad i)

def hom (a b c d e f x y z : Zed) :=
  (a*x+b*y+d*z)*x + (c*y+e*z)*y + f*z*z

def disc (a b c : Zed) :=
  b*b - 4*a*c

def det4 (a b c d e f : Zed) :=
  4*a*c*f + b*d*e - a*e*e - c*d*d - b*b*f

def blue (x y z : Zed) :=
  hom 290 (-1623) (-245) (-198825) 274110 (-131857839) x y z

def gold (x y z : Zed) :=
  hom ovalA ovalB ovalC ovalD ovalE ovalF x y z

def fitsB (i : Zed) :=
  andB (ltB 0 (longDen i)) (andB (ltB 0 (secondD i))
    (andB (eqB (blue (longRawX i) (longRawY i) (longDen i)) 0)
          (eqB (gold (secondX i) (secondY i) (secondD i)) 0)))

def closeB (n d k : Zed) :=
  ltB (2 * absI (n-k*d)) d

def printedB (s a d x z : Zed) :=
  andB (closeB (s*a) d (nearest (s*a) d))
       (closeB (s*x) z (nearest (s*a) d))

def sharedB (s i : Zed) :=
  andB (printedB s (longRawX i) (longDen i) (secondX i) (secondD i))
       (printedB s (longRawY i) (longDen i) (secondY i) (secondD i))

def sameSlip (s a d x z : Zed) :=
  bothI (strictRound (s*a) d (nearest (s*a) d))
        (strictRound (s*x) z (nearest (s*a) d))

def shared (s i : Zed) :=
  bothI (sameSlip s (longRawX i) (longDen i) (secondX i) (secondD i))
        (sameSlip s (longRawY i) (longDen i) (secondY i) (secondD i))

def incidence (i : Zed) :=
  bothI (strictI 0 (longDen i)) (bothI (strictI 0 (secondD i))
    (bothI (eqI (blue (longRawX i) (longRawY i) (longDen i)) 0)
           (eqI (gold (secondX i) (secondY i) (secondD i)) 0)))

def Opposite : Prop :=
  bothI (strictI 0 (disc 290 (-1623) (-245)))
   (bothI (strictI (disc ovalA ovalB ovalC) 0)
   (bothI (strictI 0 (absI (det4 290 (-1623) (-245) (-198825) 274110 (-131857839))))
          (strictI 0 (absI (det4 ovalA ovalB ovalC ovalD ovalE ovalF)))))

theorem opposite_law : Opposite := by
  unfold Opposite bothI strictI
  decide

theorem incidence_law : eachB fitsB pooled = true := by rfl
theorem eleven_law : eachB (sharedB (tenPow 11)) pooled = true := by rfl

def Plan (s : Ticks) := s = thirteen ∨ s = seventeen ∨ s = pooled
def Anchors (s : Ticks) := 0 ∈ s ∧ 12 ∈ s ∧ 24 ∈ s ∧ 36 ∈ s ∧ 48 ∈ s
def Duel (s : Ticks) (n : Nat) :=
  Opposite ∧ ∀ i ∈ s, incidence i ∧ shared (tenPow n) i

theorem clocks_law : thirteen.length = 13 ∧ seventeen.length = 17 ∧ pooled.length = 25 := by
  decide

theorem anchors_law (s : Ticks) (h : Plan s) : Anchors s := by
  rcases h with rfl|rfl|rfl <;> unfold Anchors <;> decide

theorem union_law (i : Zed) : i ∈ pooled ↔ i ∈ thirteen ∨ i ∈ seventeen := by
  simp only [pooled, thirteen, seventeen, tickT, nilT, List.mem_cons, List.not_mem_nil]
  grind

theorem incidence_spec (i : Zed) : fitsB i = true ↔ incidence i := by
  simp [fitsB, incidence, ltB, eqB, bothI, strictI, eqI, andB]

theorem shared_spec (s i : Zed) : sharedB s i = true ↔ shared s i := by
  simp [sharedB, shared, printedB, sameSlip, strictRound, closeB, ltB, andB, bothI, strictI]

theorem all_slips_law (n : Nat) (hn : n < 12) : eachB (sharedB (tenPow n)) pooled = true := by
  by_cases h0 : n = 0
  · subst n; rfl
  by_cases h1 : n = 1
  · subst n; rfl
  by_cases h2 : n = 2
  · subst n; rfl
  by_cases h3 : n = 3
  · subst n; rfl
  by_cases h4 : n = 4
  · subst n; rfl
  by_cases h5 : n = 5
  · subst n; rfl
  by_cases h6 : n = 6
  · subst n; rfl
  by_cases h7 : n = 7
  · subst n; rfl
  by_cases h8 : n = 8
  · subst n; rfl
  by_cases h9 : n = 9
  · subst n; rfl
  by_cases h10 : n = 10
  · subst n; rfl
  have hf : n = 11 := by omega
  subst n; exact eleven_law

theorem rivals_law (s : Ticks) (p : Plan s) (n : Nat) (hn : n < 12) : Duel s n := by
  refine ⟨opposite_law, ?_⟩
  intro i hi
  have mem : i ∈ pooled := by
    rcases p with rfl|rfl|rfl
    · exact (union_law i).mpr (.inl hi)
    · exact (union_law i).mpr (.inr hi)
    · exact hi
  exact ⟨(incidence_spec i).mp (List.all_eq_true.mp incidence_law i mem),
    (shared_spec _ i).mp (List.all_eq_true.mp (all_slips_law n hn) i mem)⟩

theorem quarters_law (j : Zed) :
    longRawX (12*j) = 144 * rawX j ∧ longRawY (12*j) = 144 * rawY j ∧
    longDen (12*j) = 144 * den j := by
  unfold longRawX longRawY longDen longLevelA longLevelB longARun longARise longBRun longBRise longRetained
    rawX rawY den levelA levelB aRun aRise bRun bRise retained
  constructor
  · grind
  constructor <;> grind

theorem cancel_law (g a d k : Zed) :
    reported g (trillion*(144*a)) (144*d) k ↔ reported g (trillion*a) d k := by
  unfold reported absI weakI
  rw [show g*(trillion*(144*a))-k*(144*d) = 144*(g*(trillion*a)-k*d) by grind, Int.natAbs_mul]
  change 2*((144 * (g*(trillion*a)-k*d).natAbs : Nat) : Int) ≤ 144*d ↔ _
  rw [Int.natCast_mul]
  generalize (g*(trillion*a)-k*d).natAbs = t
  change 2 * (144 * (t:Int)) ≤ 144*d ↔ 2 * (t:Int) ≤ d
  omega

theorem nearest_law (u z : Int) (h : 0 < z) :
    2 * absI (u - nearest u z*z) ≤ z := by
  have lo := Int.emod_nonneg (2*u+z) (show 2*z≠0 by omega)
  have hi := Int.emod_lt_of_pos (2*u+z) (show 0 < 2*z by omega)
  have eq : 2*u+z = 2*(nearest u z*z)+(2*u+z)%(2*z) := by
    have r := Int.ediv_mul_add_emod (2*u+z) (2*z)
    unfold nearest divI
    grind
  change 2 * ((u-nearest u z*z).natAbs : Int) ≤ z
  omega

theorem parent_law (s : Ticks) (p : Plan s) (i : Zed) (hi : i ∈ s) (scale : Zed) :
    0 < longDen i ∧ blue (longRawX i) (longRawY i) (longDen i) = 0 ∧
    ∃ u v : Zed, reported scale (longRawX i) (longDen i) u ∧ reported scale (longRawY i) (longDen i) v := by
  obtain ⟨pos,_,hit,_⟩ := ((rivals_law s p 0 (by decide)).2 i hi).1
  exact ⟨pos, hit, _, _, nearest_law _ _ pos, nearest_law _ _ pos⟩
end TwoDials
