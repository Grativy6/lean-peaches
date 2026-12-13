import PairDelay
import CollatzMarks.Beyond.Logarithm
import CleanPeaches.Translation.Permits

/-! Correctness of both pure readers. An out-of-scope input
is distinct from a checked absence up to a stated time. -/
namespace PairDelayProof
open CollatzMarks Beyond
open CleanPeaches.Layer CleanPeaches.CorpusReceipt
variable {n k t m d e : ℕ}

theorem power_eq (e m : ℕ) : PairDelay.power e m = 3^e%m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [PairDelay.power]
    split
    · subst e;rfl
    rename_i pos
    rw [ih _ (Nat.div_lt_self (by omega) (by decide))]
    have forward := ((Nat.mod_modEq (3^(e/2)) m).pow 2).mul_right (3^(e%2))
    rw [←pow_mul,←pow_add,show e/2*2+e%2=e by omega] at forward
    exact forward

theorem power_read (k d : ℕ) : PairDelay.powered k d=PairDelay.read k (3^d+6) := by
  have same := (Nat.mod_modEq (3^d) (PairDelay.modulus k)).add_right 6
  have eq := (((same.mul_left 115).add_right 227).mul_left (243^k))
  unfold Nat.ModEq at eq
  rw [PairDelay.powered,power_eq,PairDelay.read,PairDelay.read]
  rw [eq]

private theorem chosen (a b c : ℕ) :
    ((if a=b then some true else if a=c then some false else none)=some true ↔ a=b) ∧
    ((if a=b then some true else if a=c then some false else none)=some false → a=c) := by
  by_cases one : a=b <;> by_cases two : a=c <;> simp [one,two]

theorem yes :
    PairDelay.read k n=some true ↔ ∃ x, Chain n (pairs k) x ∧ x%32=21 := by
  rw [←(show Label k 5 21 n ↔ ∃ x, Chain n (pairs k) x ∧ x%32=21 from
    label_iff (by decide : 21%2=1) (by decide : 0<5))]
  simp only [PairDelay.read,PairDelay.modulus,Label,code,Nat.ModEq]
  exact (chosen _ _ _).1

theorem no :
    PairDelay.read k n=some false ↔ ∃ x, Chain n (pairs k) x ∧ x%32=5 := by
  have neg : PairDelay.read k n=some false → Label k 5 5 n := by
    simp only [PairDelay.read,PairDelay.modulus,Label,code,Nat.ModEq]
    exact (chosen _ _ _).2
  constructor
  · intro found
    exact (label_iff (by decide : 5%2=1) (by decide : 0<5)).mp (neg found)
  rintro ⟨x,chain,eq⟩
  have good : Label k 5 5 n :=
    (label_iff (by decide : 5%2=1) (by decide : 0<5)).mpr ⟨x,chain,eq⟩
  have bad : PairDelay.read k n≠some true := by
    intro hit
    obtain ⟨y,b,rem⟩ := yes.mp hit
    have same := (scaled chain).1.symm.trans (scaled b).1
    omega
  unfold PairDelay.read
  dsimp only
  split
  · exact (bad (by rw [PairDelay.read];rw [if_pos (by assumption)])).elim
  unfold Label code Nat.ModEq at good
  unfold PairDelay.modulus;rw [if_pos good]

theorem ordinary (ok : PairDelay.read (t+3) n=some true) (tag : n%3^d≤1) :
    (∀ j, Clear n d j ↔ j<12*t+41) ∧
    (∀ j≤12*t+41, n≤(collatzStep^[j]) n) ∧
    0<PairDelay.visitor n ∧ PairDelay.visitor n<n ∧
    (collatzStep^[12*t+12]) (PairDelay.visitor n)=(collatzStep^[12*t+41]) n := by
  obtain ⟨x,chain,held⟩ := yes.mp ok
  have clock : firstTime (t+3)=12*t+41 := by unfold firstTime;omega
  have cert := schedule chain held
  dsimp only at cert
  rw [clock,show 12*t+41-29=12*t+12 by omega] at cert
  obtain ⟨lo,hi,_,go,_⟩ := cert
  exact ⟨fun j => by rw [←clock];exact first_hit chain tag held j,
    fun j low => no_drop chain (by omega) (by omega),lo,hi,go⟩

theorem wait_more {x : ℕ} (chain : Chain n (pairs (t+3)) x)
    (band : Band n n d 8 8) (held : x%32=5) :
    Clear n d (12*t+41) := by
  have rem : x%16=5 := by omega
  have step : (collatzStep^[12*(t+3)+4]) n=2*((3*x+1)/16) := by
    rw [show 12*(t+3)+4=12*(t+3)+1+3 by omega,(original chain rem 3 (by decide)).1]
    omega
  have large := (tall chain).1
  rw [show 12*t+41=12*(t+3)+4+1 by omega]
  exact (even_next step (by omega) (.inl (by omega))).mpr (four_band chain band rem)

theorem later (ok : PairDelay.read (t+3) n=some false) (tag : n%3^d≤1) :
    Clear n d (12*t+41) := by
  obtain ⟨x,chain,held⟩ := no.mp ok
  exact wait_more chain (initial chain.head tag (by decide)) held

theorem power_yes (high : 2≤d) (ok : PairDelay.powered (t+3) d=some true) :
    ∀ j, Clear (3^d+6) d j ↔ j<12*t+41 := by
  rw [power_read] at ok
  obtain ⟨x,chain,held⟩ := yes.mp ok
  have flag := full_price high chain held
  rw [price high,show firstTime (t+3)=12*t+41 by unfold firstTime;omega] at flag
  exact flag

theorem power_no (high : 2≤d) (ok : PairDelay.powered (t+3) d=some false) :
    Clear (3^d+6) d (12*t+41) := by
  rw [power_read] at ok
  obtain ⟨x,chain,held⟩ := no.mp ok
  have div : 3∣3^d+6 := dvd_add (dvd_pow_self _ (by omega : d≠0)) (by decide)
  exact wait_more chain (six.start (q:=1) (by rw [Nat.mul_one]) chain.head div) held

abbrev Card (k d : ℕ) := {x : ℕ // Beyond.Window x k d}
def slip (a : ℕ) (x : Card k d) := x.val%2^a
def tag (x : Card k d) := x.val%3^d
def answer (x : Card k d) := ¬Clear x.val d (firstTime k)

theorem one_bit (t d : ℕ) :
    Decodes (slip (k:=t+3) (d:=d) (7*(t+3)+5)) answer tag := by
  apply (decodes_iff ..).mpr
  exact fun x y same _ => propext (x.property.read y.property same)

theorem missing (x : Card (t+3) d) :
    OpenAt (slip (7*(t+3)+4)) tag answer x := by
  obtain ⟨v,_,h,bits,rem,_,flip⟩ := x.property.flip (by decide : 0<1) x.val
  let y : Card (t+3) d := ⟨v,h⟩
  have diff : answer y ↔ ¬answer x := by
    unfold answer
    rw [not_not]
    exact flip
  exact ⟨fun allow => diff.mp (allow y bits rem) (allow x rfl rfl),
    fun deny => deny y bits rem (diff.mpr (deny x rfl rfl))⟩

set_option maxRecDepth 5000 in
theorem compact : PairDelay.powered 7 2281555240181866=some true := by decide +kernel

theorem at89 :
    ∀ j, Clear (3^2281555240181866+6) 2281555240181866 j ↔ j<89 :=
  power_yes (t:=4) (by decide) compact

/- Here 137 labels the first contact tick. The seven-letter
experiment uses 137 as a value at the end of a different path. -/
set_option maxRecDepth 4000 in
theorem at137 :
    (∀ j, Clear 4317967655710512465309231 0 j ↔ j<137) ∧
    PairDelay.visitor 4317967655710512465309231=2917919221138573271530663 ∧
    (collatzStep^[137]) 4317967655710512465309231=934630609852123220262825466 ∧
    (collatzStep^[108]) 2917919221138573271530663=934630609852123220262825466 := by
  have meeting := ordinary (t:=8) (n:=4317967655710512465309231) (d:=0)
    (by decide +kernel) (by decide)
  exact ⟨meeting.1,by decide +kernel,by decide +kernel,by decide +kernel⟩

end PairDelayProof
