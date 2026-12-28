import OneEdge.Fixed
import PrivatePair
namespace ReaderChoice
open Window.Readers
noncomputable section
structure Game where
  W : Type
  O : Type
  D : Type
  T : OneEdge.Task W O D
structure Labels where
  V : Type
  fin : Fintype V
  eqV : DecidableEq V
instance (L : Labels) : Fintype L.V := L.fin
instance (L : Labels) : DecidableEq L.V := L.eqV
def graph (L : Labels) (R : Nat) : Game :=
  ⟨OneEdge.World L.V,L.V,OneEdge.Reading L.V,OneEdge.problem L.V R⟩
def leaf (L : Labels) : OneEdge.World L.V → Bool := OneEdge.leafBit
def degree (L : Labels) : Decoder L.V (OneEdge.Reading L.V) := OneEdge.byDegree
def flexible (L : Labels) (x : OneEdge.World L.V) := OneEdge.Flexible x
def allL (p : Labels → Prop) := ∀ l,p l
def allG (p : Game → Prop) := ∀ u,p u
def allN (p : Nat → Prop) := ∀ n,p n
def allB (p : Bool → Prop) := ∀ b,p b
def allW (u : Game) (p : u.W → Prop) := ∀ x,p x
def allC (u : Game) (p : (u.W → Bool) → Prop) := ∀ b,p b
def allD (u : Game) (p : Decoder u.O u.D → Prop) := ∀ d,p d
def allS (u : Game) (p : Bank u.W → Prop) := ∀ s,p s
def allK (u : Game) (p : ((u.W → Bool) → Nat) → Prop) := ∀ k,p k
def allP (u : Game) (p : (u.W → Nat) → Prop) := ∀ f,p f
def allR (u : Game) (p : (Nat → u.W) → Prop) := ∀ f,p f
def allM (u : Game) (p : (Nat → Nat → u.W) → Prop) := ∀ f,p f
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬p
def eqB (a b : Bool) := a=b
def leN (x y : Nat) := x≤y
def ltN (x y : Nat) := x<y
def diff (x y : Nat) := x≠y
def powTwo (n : Nat) := 2^n
def good (u : Game) (b : u.W → Bool) := u.T.Sufficient b
def apart (u : Game) (b : u.W → Bool) := u.T.Proper b
def used (u : Game) := active u.T
def masks (u : Game) := changes u.T
def reads (u : Game) := serves u.T
def valid (u : Game) := sound u.T
def share (u : Game) := common u.T
def agree (u : Game) := agrees u.T
def table (u : Game) := generous u.T
def route (u : Game) := routed u.T
def enough (u : Game) := selects u.T
def seats (u : Game) := Seats u.T
def groups (u : Game) := blocks u.T
def upfront (u : Game) := advance u.T
def hint (u : Game) := keyed u.T
def later (u : Game) := after u.T
def shown := Window.PrivatePair.shown
def hidden := Window.PrivatePair.hidden
def covers := Window.PrivatePair.covers
def five := Window.PrivatePair.five

def EdgeLaw : Prop :=
  allL (fun l => allN (fun r => allC (graph l r) (fun b =>
    iffP (good (graph l r) b) (apart (graph l r) b))))

def LeafLaw : Prop :=
  allL (fun l => allN (fun r => given (leN 2 r) (
    reads (graph l r) (degree l) (leaf l))))

def FlipLaw : Prop :=
  allL (fun l => allN (fun r => given (leN 2 r) (
    allC (graph l r) (fun b =>
    iffP (good (graph l r) b) (masks (graph l r) (leaf l) b)))))

def FixedLaw : Prop :=
  allL (fun l => allN (fun r => given (leN 2 r) (
    allC (graph l r) (fun b =>
    iffP (reads (graph l r) (degree l) b)
      (allW (graph l r) (fun x => either (eqB (b x) (leaf l x)) (flexible l x)))))))

def IsolatedLaw : Prop :=
  allL (fun l => allN (fun r => given (leN 2 r) (
    allW (graph l r) (fun x => given (flexible l x) (
    deny (used (graph l r) x))))))

def ProperLaw : Prop :=
  allG (fun u => allC u (fun b =>
    iffP (good u b) (apart u b)))

def MaskLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allC u (fun b =>
    iffP (good u b) (masks u a b)))))

def SharedLaw : Prop :=
  allG (fun u => allS u (fun s =>
    iffP (share u s) (both (valid u s)
      (allC u (fun a => allC u (fun b => given (s a) (given (s b) (agree u a b))))))))

def RouteLaw : Prop :=
  allG (fun u => allS u (fun s => allK u (fun k =>
    iffP (route u s k) (both (valid u s) (enough u s k)))))

def LargestLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allC u (fun b =>
    iffP (reads u (table u a) b) (agree u a b)))))

def DominanceLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allD u (fun d => given (reads u d a) (allC u (fun b =>
    given (reads u d b) (
    reads u (table u a) b)))))))

def AdvanceLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allN (fun n => allP u (fun p => allR u (fun v =>
    given (seats u n p v) (allN (fun m =>
    iffP (upfront u m) (leN (powTwo n) m)))))))))

def GroupLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allN (fun n => allP u (fun g => allP u (fun p =>
    allM u (fun v => allN (fun j => given (groups u n g p v j) (
    allN (fun m =>
    iffP (hint u g m) (leN (powTwo n) m)))))))))))

def LateLaw : Prop :=
  allG (fun u => allC u (fun a => given (good u a) (
    allW u (fun x => given (used u x) (allB (fun q =>
    allN (fun m =>
    iffP (later u q m) (leN 2 m))))))))

def PublicLaw : Prop :=
  allN (fun m =>
    iffP (shown m) (leN 4 m))

def PrivateLaw : Prop :=
  allN (fun m =>
    iffP (hidden m) (leN 5 m))

def FiveLaw : Prop :=
  allN (fun i => allN (fun j => given (ltN i 4) (
    given (ltN j 4) (given (diff i j) (
    covers five 5 i j)))))

theorem edge_law : EdgeLaw := by
  intro l r b
  exact OneEdge.bit_iff (α := l.V) (R := r) b

theorem leaf_law : LeafLaw := by
  intro l r h
  exact OneEdge.leaf_correct (α := l.V) h

theorem flip_law : FlipLaw := by
  intro l r h b
  constructor
  · intro ok
    obtain ⟨m,eq,_⟩ := (OneEdge.all_bits (α := l.V) h b).mp ok
    intro x y p
    change (OneEdge.leafBit x ^^ b x) = (OneEdge.leafBit y ^^ b y)
    change (OneEdge.problem l.V r).conflict.Reachable x y at p
    rw [eq x,eq y]
    simpa using congrArg m (SimpleGraph.ConnectedComponent.sound p)
  · exact (mask_iff _ (OneEdge.leaf_sufficient l.V h) b).mpr

theorem fixed_law : FixedLaw := by
  intro l r h b
  exact OneEdge.fixed_iff (α := l.V) h b

theorem isolated_law : IsolatedLaw := by
  intro l r h x free
  rintro ⟨y,e⟩
  exact OneEdge.flexible_isolated (α := l.V) h free y e

theorem proper_law : ProperLaw := by
  intro u b
  exact u.T.sufficient_iff_proper b

theorem mask_law : MaskLaw := by
  intro u a h b
  exact mask_iff u.T h b

theorem shared_law : SharedLaw := by
  intro u s
  exact common_iff u.T s

theorem route_law : RouteLaw := by
  intro u s k
  exact routed_iff u.T s k

theorem largest_law : LargestLaw := by
  intro u a h b
  exact largest (T := u.T) h b

theorem dominance_law : DominanceLaw := by
  intro u a h d v b w
  exact maximal (T := u.T) h v b w

theorem advance_law : AdvanceLaw := by
  intro u a h n p v e m
  exact advance_iff u.T h e

theorem group_law : GroupLaw := by
  intro u a h n g p v j e m
  exact grouped_iff u.T h e

theorem late_law : LateLaw := by
  intro u a h x e q m
  exact after_iff u.T h e q

theorem public_law : PublicLaw := by
  exact Window.PrivatePair.public_price

theorem private_law : PrivateLaw := by
  exact Window.PrivatePair.private_price

theorem five_law : FiveLaw := by
  intro i j a b c
  exact Window.PrivatePair.five_works (m := 5) (by decide) a b c

end
end ReaderChoice
