import StopCode
import TenTicks
import Examples
import SevenLamps
import PublicCounter

namespace BranchWalk
open Window.K Window.Warning Window.Binary
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def allN (p : Nat → Prop) := ∀ n, p n
def someN (p : Nat → Prop) := ∃ n, p n
def allL (p : OneLamp.Lamp → Prop) := ∀ f, p f
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬p
def eqN (a b : Nat) := a=b
def leN (a b : Nat) := a≤b
def ltN (a b : Nat) := a<b
def addN (a b : Nat) := a+b
def subN (a b : Nat) := a-b
def nextN (a : Nat) := a+1
def pow (d : Nat) := 2^d
def lengthAt := span
def catalogue (k u d n : Nat) := n ∈ periodRows k u d
def passes (k d n : Nat) := 2^d ∣ ways n k
def price := WalkPrice.size
def warns (k n : Nat) := Extra n k
def step := jump
def readout (k u v : Nat) := jump k u=v
def route := walk
def earlier := Lift.jump
def finish := Odd.bound
def band := WalkPrice.budget
def clipped := WalkPrice.bounded
def answer := WalkPrice.answer
def sensitive := OneLamp.sensitive
def exactLight (f : OneLamp.Lamp) (k b : Nat) :=
  OneLamp.faithful (OneLamp.signal f k b) (span k b)
def lightWindow (f : OneLamp.Lamp) (k b t : Nat) :=
  OneLamp.recovers (OneLamp.signal f k b) (span k b) t
def spots (k b t n m : Nat) := OneLamp.window (OneLamp.signal OneLamp.zeroLamp k b) t n m
def remembered := PublicCounter.agrees
def zeroLamp := OneLamp.zeroLamp
def minN (u v : Nat) := min u v

def valid : Nat → Nat → Prop :=
  fun k u => both (ltN 0 k) (ltN k u)

def odd : Nat → Nat :=
  fun m => nextN (addN m m)

def found : Nat → Nat → Nat → Prop :=
  fun k u z => someN (fun n => both (leN u n) (both (leN n z) (warns k n)))

def visits : Nat → Nat → Nat → Nat → Prop :=
  fun k u t n => both (eqN (route k u t) n)
    (allN (fun i => given (ltN i t) (deny (eqN (route k u i) n))))

def leastHit : Nat → Nat → Nat → Prop :=
  fun k u v => both (leN u v) (both (warns k v)
    (allN (fun n => given (leN u n) (given (warns k n) (leN v n)))))

def code : Nat → Nat → Nat → Nat → Nat :=
  fun k u z t => minN (nextN z) (clipped k u z t)

def flat : Nat → Nat → Nat → Nat → Prop :=
  fun k u z t => eqN (code k u z t) (code k u z (nextN t))

def stops : Nat → Nat → Nat → Nat → Prop :=
  fun k u z t => both (flat k u z t)
    (allN (fun i => given (ltN i t) (deny (flat k u z i))))

def CatalogueLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun d => allN (fun n => given (ltN 0 k) (given (leN k u)
      (iffP (catalogue k u d n)
    (both (leN u n) (both (ltN n (addN u (lengthAt k d))) (passes k d n)))))))))

def StepLaw : Prop :=
  allN (fun k => allN (fun u => given (valid k u) (both (leN u (step k u))
    (both (ltN (step k u) (addN u (lengthAt k (price u k))))
      (both (passes k (price u k) (step k u))
        (allN (fun n => given (leN u n) (given (passes k (price u k) n) (leN (step k u) n)))))))))

def SafeLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun n => given (valid k u) (given (leN u n) (given
      (warns k n) (leN (step k u) n))))))

def FixedLaw : Prop :=
  allN (fun k => allN (fun u => given (valid k u) (iffP (eqN (step k u) u) (warns k u))))

def LanesLaw : Prop :=
  allN (fun m => allN (fun u => given (ltN (pow m) u) (eqN (step (pow m) u) (earlier m u))))

def ProgressLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun t => given (valid k u) (both (leN u (route k u t))
    (either (warns k (route k u t)) (leN (addN u t) (route k u t)))))))

def CompleteLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun z => given (valid k u) (given (leN u z) (iffP (found k u z)
    (leN (route k u (addN (subN z u) 1)) z))))))

def StopLaw : Prop :=
  allN (fun m => allN (fun u => given (ltN 0 m) (given (ltN (odd m) u) (given (leN (finish m)
      (step (odd m) u)) (allN (fun n => given (leN u n) (deny (warns (odd m) n))))))))

def MergeLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => given (valid k u) (given (leN u v) (both (leN (step k u) (step k v))
    (iffP (eqN (step k v) (step k u)) (both (leN v (step k u)) (passes k (price v k) (step k u)))))))))

def BetweenLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => allN (fun t => given (valid k u) (given (leN u
      v) (given (leN v (step k u)) (both
    (leN (route k u t) (route k v t)) (leN (route k v t) (route k u (nextN t))))))))))

def ArrivalLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => allN (fun t => allN (fun r => allN (fun n =>
      given (valid k u) (given (leN u v) (given (leN v (step k u)) (given (visits k u t n) (given (visits k v r n) (both (leN r t) (leN t (nextN r)))))))))))))

def GrowthLaw : Prop :=
  allN (fun k => allN (fun u => given (valid k u) (given (deny (warns k (step k u))) (leN
      (addN (price u k) 2) (price (step k u) k)))))

def SpaceLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun z => allN (fun t => given (valid k u) (given (leN u
      z) (ltN (clipped k u z t) (addN z (lengthAt k (price z k)))))))))

def BudgetLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun z => given (valid k u) (both (iffP (found k u z) (leN (answer k u z) z))
    (given (leN (answer k u z) z) (leastHit k u (answer k u z)))))))

def LightLaw : Prop :=
  allN (fun k => allN (fun b => given (ltN 0 k) (allL (fun f =>
    iffP (exactLight f k (nextN b)) (sensitive f b)))))

def WindowLaw : Prop :=
  allN (fun k => allN (fun b => given (ltN 0 k) (allL (fun f =>
    iffP (lightWindow f k (nextN b) (subN (lengthAt k (nextN b)) 1)) (sensitive f b)))))

def SharpLaw : Prop :=
  allN (fun b => deny (lightWindow zeroLamp 1 (nextN b) (subN (lengthAt 1 (nextN b)) 2)))

def ZeroLaw : Prop :=
  allN (fun k => allN (fun b => given (ltN 0 k) (lightWindow zeroLamp k (nextN b) (subN (lengthAt k (nextN b)) 1))))

def CounterLaw : Prop :=
  allN (fun b => allN (fun n => allN (fun m => iffP (spots 16 (nextN b) (subN (lengthAt 16 (nextN b)) 1) n m)
    (remembered (nextN b) n m))))

def RouteLaw : Prop :=
  both (both (eqN (step 2 6) 26) (both (eqN (step 2 26) 90) (eqN (step 2 90) 90)))
    (both (both (eqN (step 2 8) 37) (eqN (step 2 37) 90))
      (both (eqN (step 2 11) 90) (both (eqN (step 3 8) 23) (eqN (step 3 23) 23))))

def LargeLaw : Prop :=
  both (readout 14 30 134217757) (readout 16 34 2881672198)

def StopOrderLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => allN (fun z => allN (fun t =>
    given (valid k u) (given (leN u v) (given (leN v (step k u))
      (both (leN (code k u z t) (code k v z t)) (leN (code k v z t) (code k u z (nextN t)))))))))))

def StopTimeLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun v => allN (fun z => allN (fun t => allN (fun r =>
    given (valid k u) (given (leN u v) (given (leN v (step k u))
      (given (stops k u z t) (given (stops k v z r) (both (leN r t) (leN t (nextN r)))))))))))))

def SettledLaw : Prop :=
  allN (fun k => allN (fun u => allN (fun z => given (valid k u) (flat k u z (band k u z)))))

def OvershootLaw : Prop :=
  both (eqN (clipped 2 6 20 2) 26) (both (eqN (clipped 2 8 20 1) 37)
    (both (eqN (code 2 6 20 2) 21) (eqN (code 2 8 20 1) 21)))

def TenLaw : Prop :=
  allN (fun t => iffP (lightWindow zeroLamp 2 3 t) (leN 10 t))

theorem ten_law : TenLaw := by
  exact TenTicks.shortest

theorem catalogue_law : CatalogueLaw := by
  intro k u d n _ l
  exact periodRows_iff k u d n l

theorem step_law : StepLaw := by
  intro k u h
  have s := jump_spec k u h.1 h.2
  exact ⟨s.1,WalkPrice.right_bound h.1 h.2,s.2.2⟩

theorem safe_law : SafeLaw := by
  intro k u n a
  exact no_skip k u n a.1 a.2

theorem fixed_law : FixedLaw := by
  intro k u a
  exact fixed_iff k u a.1 a.2

theorem lanes_law : LanesLaw := by
  exact agree

theorem progress_law : ProgressLaw := by
  intro k u t a
  exact walk_progress k u t a.1 a.2

theorem complete_law : CompleteLaw := by
  intro k u z a e
  exact complete_interval k u z a.1 a.2 e

theorem stop_law : StopLaw := by
  intro m u p
  rw [show odd m=2*m+1 by unfold odd nextN addN; omega]
  exact stop_odd m u p

theorem merge_law : MergeLaw := by
  intro k u v a l
  exact ⟨WalkPrice.monotone a.1 a.2 l,WalkPrice.same a.1 a.2 l⟩

theorem between_law : BetweenLaw := by
  intro k u v t a l e
  exact WalkPrice.between a.1 a.2 l e t

theorem arrival_law : ArrivalLaw := by
  intro k u v t r n a l e j h
  exact WalkPrice.arrival a.1 a.2 l e j h

theorem growth_law : GrowthLaw := by
  intro k u a h
  exact WalkPrice.two_bits a.1 a.2 h

theorem space_law : SpaceLaw := by
  intro k u z t a l
  exact WalkPrice.limited a.1 a.2 l t

theorem budget_law : BudgetLaw := by
  intro k u z a
  exact ⟨WalkPrice.search a.1 a.2,WalkPrice.access a.1 a.2⟩

theorem light_law : LightLaw := by
  intro k b p f
  exact OneLamp.test_iff k b f p

theorem window_law : WindowLaw := by
  intro k b p f
  exact OneLamp.one_short k b f p

theorem sharp_law : SharpLaw := by
  exact OneLamp.sharp

theorem zero_law : ZeroLaw := by
  intro k b p
  exact (window_law k b p zeroLamp).mpr (OneLamp.zero_on b)

theorem counter_law : CounterLaw := by
  intro b n m
  have r := zero_law 16 b (show 0<16 by decide) n m
  exact r.trans (PublicCounter.period_law b n m).symm

theorem route_law : RouteLaw := by
  unfold RouteLaw both eqN step
  exact ⟨two_controls,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,three_controls⟩

theorem large_law : LargeLaw := by
  exact ⟨fourteen_step,sixteen_step⟩

theorem stop_order_law : StopOrderLaw := by
  intro k u v z t a l h
  exact StopCode.order a.1 a.2 l h z t

theorem stop_time_law : StopTimeLaw := by
  intro k u v z t r a l h x y
  exact StopCode.difference a.1 a.2 l h x y

theorem settled_law : SettledLaw := by
  intro k u z a
  exact StopCode.done a.1 a.2 z

theorem overshoot_law : OvershootLaw := by
  unfold OvershootLaw code minN clipped both eqN nextN
  decide +kernel

end BranchWalk
