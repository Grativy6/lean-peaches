import Pairing
namespace Corners
open Shape Peaches Peaches.Live Peaches.Hearing Peaches.Verdict
def allN (p : Nat → Prop) := ∀ n,p n
def allB (p : Bool → Prop) := ∀ b,p b
def allS (n : Nat) (p : Log n → Prop) := ∀ s,p s
def allR (p : Ballots → Prop) := ∀ r,p r
def allG (p : Gate → Prop) := ∀ g,p g
def allP (p : (Bool → Prop) → Prop) := ∀ u,p u
def allQ (p : (Bool → Bool → Bool → Bool) → Prop) := ∀ q,p q
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def iffP (a b : Prop) := a ↔ b
def deny (a : Prop) := ¬a
def ltN (a b : Nat) := a<b
def leN (a b : Nat) := a≤b
def eqB (a b : Bool) := a=b
def next := Nat.succ
def known (n : Nat) := @KnowBoth n
def real (n : Nat) := @Coherent n
def failures (n : Nat) (s : Log n) := Total s.no
def covered (n : Nat) := @Covered n
def openWork (n : Nat) := @Both n
def cost (n : Nat) := @remaining n
def work (n : Nat) := @Can n
def resolved (g : Gate) (e : Bool) (n : Nat) := @After n g e
def waiting (g : Gate) (n : Nat) := @Before n g
def clash (g : Gate) := ∃ x,row g x
def diag := Pairing.diagonal
def lonely := Pairing.single
def pair := Pairing.profile
def everyWorker := Pairing.allWorkers
def hidden := Pairing.hidden
def switch := Pairing.switch
def skill := Bool.and
def solves := Pairing.one
def ordinary := Before Pairing.square 0 0 (empty 2)

def PublicLaw : Prop :=
allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allR (fun r =>
  iffP (known n a b s r)
    (both (real n a b s) (both (either (ltN a (failures n s)) (covered n b s)) (SettlesVote r))))))))
def WorkLaw : Prop :=
allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  iffP (work n a b s k) (implies (openWork n a b s) (leN (cost n a b s) k)))))))
def ProjectionLaw : Prop :=
allG (fun g => allP (fun u => allP (fun v =>
  implies (keeps g u v)
  (iffP (zero (allows g)) (both (flat u) (flat v))))))
def RowLaw : Prop :=
allG (fun g =>
  implies (wide g)
  (implies (fork g)
  (clash g)))
def FixedLaw : Prop :=
allG (fun g => allB (fun e => allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  iffP (resolved g e n a b s k) (implies (col g e) (work n a b s k)))))))))
def DiagonalLaw : Prop :=
allG (fun g => allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  implies (wide g)
  (implies (openWork n a b s)
  (implies (deny (fork g))
  (iffP (waiting g n a b s k) (leN 1 k))))))))))
def ControlLaw : Prop :=
allG (fun g => allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  implies (wide g)
  (implies (fork g)
  (iffP (waiting g n a b s (next k)) (work n a b s k)))))))))
def PriceLaw : Prop :=
allG (fun g => allN (fun n => allN (fun a => allN (fun b => allS n (fun s => allN (fun k =>
  implies (wide g)
  (implies (openWork n a b s)
  (implies (fork g)
  (iffP (waiting g n a b s k) (leN (next (cost n a b s)) k))))))))))
def SingletonLaw : Prop :=
zero (allows lonely)
def MirrorLaw : Prop :=
both (wide diag)
    (both (deny (fork diag))
    (deny (zero (allows diag))))
def WorkersLaw : Prop :=
everyWorker
def ProfilesLaw : Prop :=
allB (fun x => allB (fun e =>
  pair x e))
def DecodeLaw : Prop :=
allB (fun x => allB (fun y => allB (fun e =>
  implies (hidden x y e)
  (eqB (switch x y e) (skill x y)))))
def OneLaw : Prop :=
allQ (fun q =>
  deny (solves q))
def SquareLaw : Prop :=
allN (fun k =>
  iffP (ordinary k) (leN 3 k))

theorem public_law : PublicLaw := by
  intro _ _ _ _ r; exact Peaches.Verdict.both_iff r
theorem work_law : WorkLaw := by
  intro _ _ _ _ _; exact Peaches.Live.cost_iff
theorem projection_law : ProjectionLaw := by
  exact Shape.projection
theorem row_law : RowLaw := by
  exact Shape.other
theorem fixed_law : FixedLaw := by
  intro _ _ _ _ _ _ _; exact Shape.restrict
theorem diagonal_law : DiagonalLaw := by
  intro _ _ _ _ _ _; exact Shape.diagonal
theorem control_law : ControlLaw := by
  intro _ _ _ _ _ _; exact Shape.add_control
theorem price_law : PriceLaw := by
  intro _ _ _ _ _ _; exact Shape.price
theorem singleton_law : SingletonLaw := by
  exact Pairing.closed
theorem mirror_law : MirrorLaw := by
  exact Pairing.diag
theorem workers_law : WorkersLaw := by
  exact Pairing.workers
theorem profiles_law : ProfilesLaw := by
  exact Pairing.pairs
theorem decode_law : DecodeLaw := by
  exact Pairing.decode
theorem one_law : OneLaw := by
  exact Pairing.one_fails
theorem square_law : SquareLaw := by
  exact Pairing.free
end Corners
