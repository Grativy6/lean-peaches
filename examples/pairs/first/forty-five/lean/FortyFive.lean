import Windows46
import Overlap46

namespace FortyFive
open Window.K Window.Warning Window.Roots
def allI (p : Nat → Prop) := ∀ n,p n
def leI (x y : Nat) := x≤y
def works := Overlap46.works
def either (a b : Prop) := a ∨ b
def allN (p : Nat → Prop) := ∀ n, p n
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def given (p q : Prop) := p → q
def deny (p : Prop) := ¬p
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def eqN (a b : Nat) := a=b
def addN (a b : Nat) := a+b
def subN (a b : Nat) := a-b
def times (a b : Nat) := a*b
def order (x : Nat) := x.log2
def low (x b : Nat) := x%2^b
def zeros (x d : Nat) := 2^d ∣ ways x 46
def hit (n : Nat) := 46<n ∧ ∃ b : Nat, ways n 46=2^b
def held := Windows46.held
def live := Windows46.live
def narrow := Tight46.qualifies
def endAt := ThreeWords.top
def route := ThreeWords.route
def sheet := ThreeWords.sheet
def samples := Windows46.samples
def pair := Tight46.pair
def universal := Fare46.universal
def pinch := Fare46.pinch
def separated := Window.FalseRows.separate
def limited := Windows46.familyBound
def complete := Windows46.account

def WarningLaw : Prop :=
  allN (fun n => iffP (held n) (hit n))

def KnownLaw : Prop :=
  held 93

def ScheduleLaw : Prop :=
  route 16 377

def LeastLaw : Prop :=
  allN (fun a => allN (fun b => given (route a b) (both (leN 16 a) (leN 377 b))))

def TwoLaw : Prop :=
  allN (fun a => given (leN (addN a 3) 92) (ltN (times 46 (subN a 7)) (addN endAt 3)))

def EarlyLaw : Prop :=
  given sheet (allN (fun x => given (held x) (given (ltN (order x) endAt) (eqN x 93))))

def CloseLaw : Prop :=
  allN (fun d => allN (fun x => allN (fun y => given (leN 16 d)
    (given (zeros x d) (given (zeros y d) (given (eqN (low x 9) (low y 9))
      (eqN (low x (subN d 3)) (low y (subN d 3)))))))))

def SharpLaw : Prop :=
  allN (fun d => given (leN 16 d) (pair d))

def PriceLaw : Prop :=
  allN (fun c => iffP (universal c) (leN 3805 c))

def LimitLaw : Prop :=
  pinch 3804

def CatchLaw : Prop :=
  allN (fun x => given (held x) (given (leN endAt (order x)) (narrow x)))

def RegisterLaw : Prop :=
  given sheet (allN (fun x => given (held x) (live x)))

def UniqueLaw : Prop :=
  given samples (allN (fun x => allN (fun y => given (narrow x) (given (narrow y)
    (given (eqN (low x 9) (low y 9)) (eqN x y))))))

def SeparateLaw : Prop :=
  given sheet (given samples separated)

def ReserveLaw : Prop :=
  given samples (limited live 45)

def CapLaw : Prop :=
  given sheet (given samples (limited held 45))

def DiscountLaw : Prop :=
  given sheet (given samples (allN (fun x => given (narrow x)
    (given (deny (held x)) (limited held 44)))))

def WholeLaw : Prop :=
  given sheet (given samples (both (held 93) (complete held 45)))

def GapLaw : Prop :=
  allI (fun v => given (leI 645993 v) (iffP (works v) (either (leI v 675061) (leI 676788 v))))

theorem warning_law : WarningLaw := by
  intro n
  exact power_iff n 46

theorem known_law : KnownLaw := by
  exact Windows46.known

theorem schedule_law : ScheduleLaw := by
  exact ThreeWords.short

theorem least_law : LeastLaw := by
  exact fun _ _ => ThreeWords.least

theorem two_law : TwoLaw := by
  exact fun _ => ThreeWords.two

theorem early_law : EarlyLaw := by
  exact fun s _ h l => ThreeWords.earlier s h l

theorem close_law : CloseLaw := by
  exact fun _ _ _ lim a b eq => Tight46.core lim a b eq

theorem sharp_law : SharpLaw := by
  exact fun _ => Tight46.sharp

theorem price_law : PriceLaw := by
  exact Fare46.price

theorem limit_law : LimitLaw := by
  exact Fare46.lower le_rfl

theorem catch_law : CatchLaw := by
  exact fun _ => Tight46.catches

theorem register_law : RegisterLaw := by
  exact fun input _ => Windows46.register input

theorem unique_law : UniqueLaw := by
  exact fun b _ _ hx hy e => Windows46.one b hx hy e

theorem separate_law : SeparateLaw := by
  exact Windows46.sep

theorem reserve_law : ReserveLaw := by
  exact Windows46.reserve

theorem cap_law : CapLaw := by
  exact Windows46.hit_limit

theorem discount_law : DiscountLaw := by
  exact fun a b _ ok bad => Windows46.fewer a b ok bad

theorem whole_law : WholeLaw := by
  exact Windows46.census

theorem gap_law : GapLaw := by
  exact Overlap46.gap

theorem supplied : sheet ∧ samples := by
  exact ⟨ThreeWords.supplied, Windows46.supplied⟩

theorem original : (hitSet 46).Finite ∧ 93∈hitSet 46 ∧ (hitSet 46).ncard≤45 := by
  exact Window.Roots.forty_six

theorem recovered : (hitSet 46).Finite ∧ 93∈hitSet 46 ∧ (hitSet 46).ncard≤45 := by
  have eq : hitSet 46 = {n | held n} := Set.ext fun n => membership n 46
  rw [eq]
  obtain ⟨small,pay⟩ := Windows46.as_set (cap_law supplied.1 supplied.2)
  exact ⟨small,known_law,pay⟩

theorem simultaneous : (∀ n, held n → live n) ∧
    {n | live n}.Finite ∧ {n | live n}.ncard≤45 := by
  exact ⟨register_law supplied.1, Windows46.as_set (reserve_law supplied.2)⟩

end FortyFive
