import SortedGap

namespace SplitTicket
open Window.Prefix Window.K
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

def smallPrimes : List ℕ := [19,23,37,47,53,59,67,79,17,31]
def otherPrimes : List ℕ := [29,41,43,61,71,73]

def allowed (p : ℕ) :=
  (List.range p).filter (fun x => countAt x%p == 2^4200%p)

def extend (p : ℕ) (start : ℕ × List ℕ) :=
  let ok := allowed p
  let a := start.1
  (a*p,start.2.flatMap (fun x => ((List.range p).map (fun k => x+a*k)).filter
    (fun y => ok.contains (y%p))))

def combine : List ℕ → ℕ × List ℕ
  | [] => (1,[0])
  | p::ps => extend p (combine ps)

def verified (ps : List ℕ) := ∀ p ∈ ps, Nat.Prime p ∧ 16 < p ∧ p≤82

theorem extension {n p : ℕ} {s : ℕ × List ℕ} (old : n%s.1 ∈ s.2)
    (h : Fits 82 16 n 4200) (ok : Nat.Prime p ∧ 16 < p ∧ p≤82) :
    n%(extend p s).1 ∈ (extend p s).2 := by
  have pos := ok.1.pos
  have rel := (Window.Inside.row_digit ok.1 (Nat.mod_modEq n p) ok.2.1).trans
    (h ok.1 ok.2.1 ok.2.2)
  have mem : n%p ∈ allowed p := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt n pos),?_⟩
    rw [countAt_eq,beq_iff_eq]
    exact rel
  simp only [extend,List.mem_flatMap]
  refine ⟨n%s.1,old,List.mem_filter.mpr ⟨?_,?_⟩⟩
  · exact List.mem_map.mpr ⟨n/s.1%p,List.mem_range.mpr (Nat.mod_lt _ pos),Nat.mod_mul.symm⟩
  · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left p s.1),List.contains_iff_mem]
    exact mem

theorem assembled {n : ℕ} {ps : List ℕ} (h : Fits 82 16 n 4200)
    (ok : verified ps) : n%(combine ps).1 ∈ (combine ps).2 := by
  induction ps with
  | nil => simp [combine]; omega
  | cons p ps ih =>
    exact extension (ih (fun _ m => ok _ (List.mem_cons_of_mem _ m))) h (ok p (by simp))

-- Cache these short tables only after equating them to the full enumeration.
def first : ℕ × List ℕ := (6628593847892771,[
    6248579428725783,5858662143555620,5468744858385457,1619883914447719,2399718484788045,2009801199617882,5179451388743078,
    4789534103572915,4399616818402752,1330590444805340,940673159635177,550755874465014,3041195308777668,2651278023607505,
    2261360738437342])
def last : ℕ × List ℕ := (16164465701,[
    3936293888,4493689257,4330549149,4887944518,7337891605,7895286974,6943636344,
    7501031713,2826877921,3384273290,2432622660,2990018029,10345234061,10902629430,
    9950978800,10508374169,11842742702,12400138071,11448487441,12005882810,7331729018,
    7889124387,6937473757,7494869126,14850085158,15407480527,14455829897,15013225266,
    8441144985,8998540354,8835400246,9392795615,10690338933,11247734302,10296083672,
    10853479041,13697681389,14255076758,13303426128,13860821497,9186667705,9744063074,
    8792412444,9349807813,146302883,703698252,540558144,1097953513,2052995869,
    2610391238,1658740608,2216135977,13706447886,14263843255,13312192625,13869587994,
    5060338325,5617733694,4666083064,5223478433,15210119114,15767514483,14815863853,
    15373259222,900592100,1457987469,506336839,1063732208,3907934556,4465329925,
    3513679295,4071074664,15167131312,15724526681,15561386573,16118781942,6915277012,
    7472672381,6521021751,7078417120,10705268017,11262663386,10311012756,10868408125,
    13712610473,14270005842,13318355212,13875750581,9201596789,9758992158,8807341528,
    9364736897,161231967,718627336,555487228,1112882597,15133540873,15690936242,
    15527796134,16085191503,6881686573,7439081942,6487431312,7044826681,867001661,
    1424397030,472746400,1030141769,3480088856,4037484225,3874344117,4431739486,
    2327685087,2885080456,2721940348,3279335717,5729282804,6286678173,5335027543,
    5892422912,1218269120,1775664489,824013859,1381409228,8736625260,9294020629,
    8342369999,8899765368,12526616265,13084011634,12132361004,12689756373,15139703460,
    15697098829,15533958721,16091354090,10628689776,11186085145,11022945037,11580340406,
    2376835476,2934230845,1982580215,2539975584,14594432816,15151828185,14988688077,
    15546083446,1831564832,2388960201,1437309571,1994704940,13485016849,14042412218,
    13090761588,13648156957,4838907288,5396302657,4444652027,5002047396,3686503519,
    4243898888,3292248258,3849643627,15339955536,15897350905,14945700275,15503095644,
    6693845975,7251241344,6299590714,6856986083,679161063,1236556432,284905802,
    842301171,10089581719,10646977088,10483836980,11041232349,13491179436,14048574805,
    13096924175,13654319544,8980165752,9537561121,8585910491,9143305860,334056191,
    891451560,497196299,16104266631,12305185228,12862580597,11910929967,12468325336,
    15312527684,15869923053,14918272423,15475667792,10801514000,11358909369,10407258739,
    10964654108,1761149178,2318544547,2155404439,2712799808,645570624,1202965993,
    251315363,808710732,3652913080,4210308449,3258657819,3816053188,15306365097,
    15863760466,14912109836,15469505205,6266000275,6823395644,6660255536,7217650905,
    5113596506,5670991875,5507851767,6065247136,602582822,1159978191,996838083,
    1554233452,8515194223,9072589592,8120938962,8678334331,2500509311,3057904680,
    2106254050,2663649419,6716042720,7273438089,7110297981,7667693350,14628654121,
    15186049490,14234398860,14791794229,8613969209,9171364578,8219713948,8777109317,
    11227056404,11784451773,11621311665,12178707034,10074652635,10632048004,10468907896,
    11026303265,13476250352,14033645721,13081995091,13639390460,8965236668,9522632037,
    8570981407,9128376776,319127107,876522476,482267215,16089337547,4109118112,
    4666513481,3714862851,4272258220,6722205307,7279600676,7116460568,7673855937,
    2605446884,3162842253,2211191623,2768586992,10123803024,10681198393,9729547763,
    10286943132])

theorem left_list : first = combine smallPrimes := by decide +kernel
theorem right_list : last = combine otherPrimes := by decide +kernel

theorem two_lists : first.2.length=15 ∧ last.2.length=288 ∧
    first.1*last.1=107147677900122307955347471 := by decide +kernel

def edge : ℕ := 71270956347639663183344833733737206947259898953258040765409527664537244849863498

structure Model where
  d : ℕ
  thru : ℕ
  h : ℕ
  row : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def modulus (d : ℕ) := 2^(4+d)*first.1*last.1

def key (m : Model) :=
  let P := modulus m.d
  decide (P∣m.a*2^(4+m.d)) && decide (P∣m.b*first.1) && decide (P∣m.c*last.1) &&
    decide ((m.a+m.b+m.c)%P=1%P)

def A (m : Model) (roots : List ℕ) :=
  let P := modulus m.d
  roots.flatMap (fun r => first.2.map (fun x =>
    (edge+(P-(m.a*r+m.b*x)%P))%P))
def B (m : Model) := last.2.map (fun y => m.c*y%modulus m.d)

theorem combineKey {P d a n r : ℕ} (h : P∣a*d) (e : n%d=r%d) :
    a*n ≡ a*r [MOD P] := Nat.ModEq.of_dvd h ((Nat.ModEq.mul_left' a) e)

theorem distance {n r : ℕ} {m : Model} {roots : List ℕ} (h : Fits 82 16 n 4200)
    (low : edge≤n) (hit : r ∈ roots) (bin : n%2^(4+m.d)=r%2^(4+m.d))
    (check : key m = true)
    (gap : apart (modulus m.d) (m.row-edge) (A m roots) (B m) = true) : m.row ≤ n := by
  have f := assembled (ps:=smallPrimes) h (by unfold verified;decide +kernel)
  have g := assembled (ps:=otherPrimes) h (by unfold verified;decide +kernel)
  rw [←left_list] at f
  rw [←right_list] at g
  let P := modulus m.d
  have po : P>0 := by
    have l : 0<first.1 := by decide +kernel
    have u : 0<last.1 := by decide +kernel
    unfold P modulus; positivity
  let x := n%first.1
  let y := n%last.1
  let u := m.a*r+m.b*x
  let alpha := (edge+(P-u%P))%P
  let beta := m.c*y%P
  have l : alpha ∈ A m roots :=
    List.mem_flatMap.mpr ⟨r,hit,List.mem_map.mpr ⟨x,f,rfl⟩⟩
  have q : beta ∈ B m := List.mem_map.mpr ⟨y,g,rfl⟩
  simp only [key,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨v,w⟩,t⟩,e⟩ := check
  have mult : n ≡ u+beta [MOD P] := by
    have eq : 1 ≡ m.a+m.b+m.c [MOD P] := e.symm
    have one := eq.mul_right n
    rw [one_mul,Nat.add_mul,Nat.add_mul] at one
    exact one.trans (((combineKey v bin).add
      (combineKey w (Nat.mod_mod n first.1).symm)).add
      ((combineKey t (Nat.mod_mod n last.1).symm).trans (Nat.mod_modEq _ P).symm))
  have undo : u+alpha ≡ edge [MOD P] := by
    have k := (Nat.mod_modEq u P).symm.add (Nat.mod_modEq (edge+(P-u%P)) P)
    refine k.trans ?_
    rw [show u%P+(edge+(P-u%P))=edge+P by have := Nat.mod_lt u po;omega]
    exact Nat.add_mod_right edge P
  have rel : alpha+(n-edge) ≡ beta [MOD P] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl u)
    rw [←Nat.add_assoc]
    have k := undo.add_right (n-edge)
    rw [Nat.add_sub_of_le low] at k
    exact k.trans mult
  have bound := below gap l q (Nat.mod_lt _ po) rel
  omega

end SplitTicket
