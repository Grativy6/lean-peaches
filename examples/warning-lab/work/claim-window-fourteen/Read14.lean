import Combine14
import Independent14
noncomputable section
namespace Fourteen
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open Polynomial Finset


def elsewhere (i : H) (k : L) : H :=
  if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val+1,by omega⟩

abbrev M := ZMod (2^4097)
def rescale : ℤ := 1805853367438191741729443311440173800143557230627963065764907419773524535053465486233844455769085725215888290340099212145261052907931837835204368007988498268956289629282986388664709881777336503413519012062828165221057042310662288493575232671131274638084427643201357939103151466287146886024381667405713417351244929405528932531467982856858080822158426271861622803006503303690961319445607303051687860523944684978679964326607408203371394352909507513114219301919268670438391273522515452967256626243796694594954969267887014971025501107787665622664513589477455165603845944244407954655099768489813514686206858552508196829859153259960045849829889755567262595225942890156087871812253670026334246462718965736076141702911160108945922836357987330520224211321581973836647448665145050903719261262341988783729677616258894604110661186927321985591418376157589617517288067938361869371547887018856074989030755179122719438239101723815201024061631145214205453494040797976202026515889151080779567724736790113875519928757354218996986187389865129327821576403336589580732814835520078833119823887795883542377879575370097342300626489278686202347222320953005875507822105266667204258587835056236619458215221201848813956655209055407350936054453308881934623020049745
def sample (g : Poly) (s : ℤ) : ℤ := ((num g).ev s : ℤ)*rescale

theorem ev_residue (w : Poly) (x : D) (s : ℤ) (h : rz 4097 x = (s:M)) :
    rz 4097 (see x w) = (sample w s:M) := by
  have eq : rz 4097 ((num w).ev x) = (((num w).ev s:ℤ):M) := by
    simp only [E.ev,map_add,map_mul,map_pow,map_intCast,h]
    push_cast
    rfl
  rw [←unscale,map_mul,map_ofNat] at eq
  unfold sample
  rw [Int.cast_mul,←eq,mul_comm (945:M),mul_assoc,
    show (945:M)*(rescale:M)=1 by decide +kernel, mul_one]

structure Reading where
  v : ℕ
  e : ℕ
  c : ℕ

def Sees (x : D) (v e : ℕ) : Prop :=
  ∃ u : Dˣ, x = (u:D)*2^v ∧ rz 27 ((u:D)^2) = 25^e

theorem sees_mul {x y : D} {v e v' e' : ℕ} (a : Sees x v e) (b : Sees y v' e') :
    Sees (x*y) (v+v') (e+e') := by
  obtain ⟨u,hu,qu⟩ := a
  obtain ⟨w,hw,qw⟩ := b
  refine ⟨u*w,?_,?_⟩
  · rw [hu,hw,pow_add,Units.val_mul];ring
  · rw [Units.val_mul,mul_pow,map_mul,qu,qw,pow_add]

def Good (a : ℤ) (r : Reading) : Prop :=
  r.v ≤ 4070 ∧ a % ((2:ℤ)^(r.v+27)) = (r.c:ℤ)*2^r.v ∧
  r.c%2=1 ∧ (r.c:U)^2 = 25^r.e

instance (a : ℤ) (r : Reading) : Decidable (Good a r) := by unfold Good;infer_instance

theorem local_cert (x : D) (a : ℤ) (r : Reading)
    (p : rz 4097 x = (a:M)) (h : Good a r) : Sees x r.v r.e := by
  rcases r with ⟨v,e,c⟩
  change Sees x v e
  change v ≤ 4070 ∧ a % ((2:ℤ)^(v+27)) = (c:ℤ)*2^v ∧ c%2=1 ∧ (c:U)^2 = 25^e at h
  obtain ⟨bound,low,odd,sig⟩ := h
  have high : (2:D)^(v+27) ∣ x - (a:D) := by
    have eq : rz 4097 x = rz 4097 (a:D) := by simpa using p
    exact dvd_trans (pow_dvd_pow _ (by omega : v+27≤4097)) (equal_mod.mp eq)
  have low' : (2:ℤ)^(v+27) ∣ a - (c:ℤ)*2^v := by
    have r := Int.emod_add_mul_ediv a ((2:ℤ)^(v+27))
    rw [low] at r
    exact ⟨a / ((2:ℤ)^(v+27)),by linarith only [r]⟩
  have cast : (2:D)^(v+27) ∣ (a:D)-(c:D)*2^v := by
    have d := Int.cast_dvd_cast (α:=D) _ _ low'
    push_cast at d
    exact d
  obtain ⟨t,ht⟩ : (2:D)^(v+27) ∣ x-(c:D)*2^v := by
    have both := dvd_add high cast
    rwa [sub_add_sub_cancel] at both
  let w : D := c + 2^27*t
  have wlow : ∀ m : ℕ, m ≤ 27 → rz m w = (c : ZMod (2^m)) := by
    intro m le
    have e : rz m w = rz m (c:D) := by
      rw [equal_mod]
      unfold w
      rw [add_sub_cancel_left]
      exact dvd_trans (pow_dvd_pow _ le) (dvd_mul_right _ _)
    simpa using e
  have unit : IsUnit w := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    intro lt
    have d := (PadicInt.norm_lt_one_iff_dvd w).mp lt
    have ze : rz 1 w = 0 := rz_dvd.mpr (by simpa using d)
    rw [wlow _ (by decide)] at ze
    have z : (c:ZMod 2)=((0:ℕ):ZMod 2) := by simpa using ze
    rw [ZMod.natCast_eq_natCast_iff] at z
    change c % 2 = 0 % 2 at z
    omega
  refine ⟨unit.unit, ?_, ?_⟩
  · change x=w*2^v
    rw [sub_eq_iff_eq_add.mp ht,pow_add]
    unfold w
    ring
  · change rz 27 (w^2) = 25^e
    rw [map_pow,wlow _ (by decide)]
    exact sig

def magic : ℤ := 441259324379170393919098313425436833706224069632641609585475149168907012836803016301907161185009937195079467622735470552093435088946244515130526964586956815131102620784905855362542918640006648818447767595464124427864633245777536593154359069280688524932896857149842287632714809612404135383157953133295065055269257268497412598492642515825896853822447672884859412668211888924744238147927636292277793531334390840039866288133259516481115423333199454852763506281685352992386914595564425529167730771726079598942490978400623965476303935633840409841366497972782005348147291926087908473203593016435491947399742536222421395466597779127295460536430385548643233536992848907803713723206390500087441475756083916897431839323330932372817975946710985350959989514514733928393420504199392314235152231082401493563660768085095365842053712319353366254443095765926318338462103995044139959827725698318194887942443893715956872356790940287630353795966730951343796334266411501584581984802116528397527035134151506176529901628116960028864004599069176615833531441614092560832970688930153886537761201192752042945895205256568465937969151746571705055933538605861368645147487329307784584726222724386380669107710212699196484590081866700636777438858786922157837865407085

def delta (i : H) (k : L) : ℤ := (seed i - seed (elsewhere i k))*magic

theorem divide_42567525 (n : ℤ) (i : H) (k : L) (z : D)
    (hi : n ≡ seed i [ZMOD (2:ℤ)^4097]) (hz : rz 4097 z = (seed (elsewhere i k):M)) :
    ∃ y : D, 42567525*y = n-z ∧ rz 4097 y = (delta i k:M) := by
  have up : IsUnit (42567525:D) := by
    rw [PadicInt.isUnit_iff]
    have h : ‖((42567525:ℤ):D)‖ = 1 := by
      apply PadicInt.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply Int.prime_two.coprime_iff_not_dvd.mpr
      decide
    exact_mod_cast h
  obtain ⟨y,eq⟩ := (show (42567525:D) ∣ (n:D)-z from up.dvd)
  refine ⟨y,eq.symm,?_⟩
  have en : (n:M) = (seed i:M) := (ZMod.intCast_eq_intCast_iff _ _ (2^4097)).mpr hi
  have ex := congrArg (rz 4097) eq
  rw [map_sub,map_intCast,en,hz,map_mul,map_ofNat] at ex
  unfold delta
  push_cast
  have ok : (42567525:M)*(magic:M) = 1 := by decide +kernel
  rw [ex,mul_comm (42567525:M),mul_assoc,ok,mul_one]

end Fourteen
