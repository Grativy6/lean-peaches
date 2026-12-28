import RoundPrice
open Finset Ticket
noncomputable section

namespace TicketWindow

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allMap (f : (Nat → Nat) → Prop) := ∀ p, f p
def someMap (f : (Nat → Nat) → Prop) := ∃ p, f p
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def yesB := true
def noB := false
def power (m : Nat) := (2:Nat)^m
def divide (a b : Nat) := a / b
def gap (c : Row) (n : Nat) := n - c n
def extra (c : Row) (b m t : Nat) := (gap c (b+2^m*t) - gap c b) / 2
def moved (c : Row) (b m i : Nat) := extra c b m (i+1)
def width (c : Row) (b : Nat) := c b - b%2
def span (m : Nat) := 2^(m/3)
def columns (b : Nat) := 3*b-1
def onCounts (P : Row → Prop) := P fun n => (Window.Roots.places n).card
def eventually (P : Nat → Prop) := ∃ M, ∀ m, M ≤ m → P m
def allTable (P : Table → Prop) := ∀ a, P a
def someTable (P : Table → Prop) := ∃ a, P a

def Split : (Nat → Nat) → Nat → Nat → Prop :=
fun c b m => allN (fun t => implies (leN t (span m))
  (both (eqN (gap c (plusN b (timesN (power m) t)))
             (plusN (gap c b) (timesN 2 (extra c b m t))))
    (leN (extra c b m t) (width c b))))

def Available : Nat → Nat → Nat → (Nat → Nat) → Prop :=
fun n u k p => someTable (fun a => serves n u k p a)

def Paced : Nat → Nat → Nat → (Nat → Nat) → Prop :=
fun n u k p => both (serves n u k p (tickets u p)) (evenAt n u p (tickets u p))

def EndMatch : Nat → Nat → (Nat → Nat → Nat) → (Nat → Nat → Nat) → Prop :=
fun n u a b => allN (fun j => implies (ltN j u) (eqN (load a n j) (load b n j)))

def Carries : Nat → Nat → (Nat → Nat → Nat) → (Nat → Nat → Nat) → (Nat → Nat) → Prop :=
fun n u a b f => allN (fun x => implies (ltN x u)
  (both (ltN (f x) u) (allN (fun i => implies (ltN i n) (eqN (a i x) (b i (f x)))))))

def OriginalLaw : Prop :=
onCounts (fun c => allN (fun b => eventually (fun m =>
  both (Split c b m) (price (span m) (width c b) (columns b) (moved c b m)))))

def CapacityLaw : Prop :=
allN (fun n => allN (fun u => allN (fun k => allMap (fun p =>
  iffP (Available n u k p) (price n u k p)))))

def PaceLaw : Prop :=
allN (fun n => allN (fun u => allN (fun k => allMap (fun p =>
  iffP (Paced n u k p) (price n u k p)))))

def MeterLaw : Prop :=
allN (fun u => allMap (fun p => allN (fun t => allN (fun j =>
  implies (ltN j u)
    (eqN (load (tickets u p) t j) (divide (plusN (bill t p) j) u))))))

def RealizationLaw : Prop :=
onCounts (fun c => allN (fun b => eventually (fun m =>
  both (Split c b m) (Paced (span m) (width c b) (columns b) (moved c b m)))))

def CostLaw : Prop :=
allN (fun n => allN (fun u => allN (fun k => allMap (fun p =>
  allTable (fun a => allTable (fun b => implies (clash n u k p a b)
    (both (leN 2 u) (both (leN 2 k) (ltN u (bill n p))))))))))

def FirstLaw : Prop :=
allN (fun u => allN (fun k => implies (leN 2 u) (implies (leN 2 k)
  (clash (nextN u) u k (fun _ => 1) (play noB u) (play yesB u)))))

def NameLaw : Prop :=
allN (fun n => allN (fun u => allN (fun k => allMap (fun p =>
  allTable (fun a => allTable (fun b => implies (clash n u k p a b)
    (negP (someMap (fun f => Carries n u a b f)))))))))

def HistoryLaw : Prop :=
allN (fun n => allN (fun u => allTable (fun a => allTable (fun b =>
  implies (allN (fun t => implies (leN t n) (EndMatch t u a b)))
    (allN (fun i => allN (fun j => implies (ltN i n)
      (implies (ltN j u) (eqN (a i j) (b i j))))))))))

theorem original_law : OriginalLaw := by
  intro b
  obtain ⟨M,late⟩ := Filter.eventually_atTop.mp (Stripes.Mass.total b)
  refine ⟨M,?_⟩
  intro m big
  obtain ⟨pointwise,cap⟩ := late m big
  have shift (n : ℕ) : (∑ t ∈ Icc 1 n, Stripes.Mass.added b m t) =
      bill n (fun i => Stripes.Mass.added b m (i+1)) := by
    have eq : Icc 1 n = Ico 1 (n+1) := by ext i;simp
    rw [eq,sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    apply sum_congr rfl
    intro i _
    rw [add_comm]
  rw [shift] at cap
  exact ⟨pointwise,fun i hi => (pointwise (i+1) hi).2,cap⟩

theorem capacity_law : CapacityLaw := by
  intro n u k p
  exact ⟨fun ⟨_,h⟩ => lower h, fun h => ⟨_,upper h⟩⟩

theorem pace_law : PaceLaw := by
  intro n u k p
  exact ⟨fun h => lower h.1,fun h => ⟨upper h,balanced p n u⟩⟩

theorem meter_law : MeterLaw := by
  intro u p t j low
  exact load_rule p t low

theorem realization_law : RealizationLaw := by
  intro b
  obtain ⟨M,source⟩ := original_law b
  refine ⟨M,fun m h => ?_⟩
  obtain ⟨same,cost⟩ := source m h
  exact ⟨same,(pace_law _ _ _ _).mpr cost⟩

theorem cost_law : CostLaw := by
  intro n u k p a b difference
  exact floor_of_clash difference

theorem first_law : FirstLaw := by
  intro u k enough room
  exact first_clash enough room

theorem name_law : NameLaw := by
  rintro n u k p a b ⟨_,_,_,_,_,i,j,lt,last,⟨x,hx,one,two⟩,miss⟩ ⟨f,renamed⟩
  obtain ⟨small,same⟩ := renamed x hx
  apply miss
  exact ⟨f x,small,(same i (lt.trans last)).symm.trans one,(same j last).symm.trans two⟩

theorem history_law : HistoryLaw := by
  intro n u a b same i j hi hj
  have first : load a i j = load b i j := same i (Nat.le_of_lt hi) j hj
  have next : load a (i+1) j = load b (i+1) j := same (i+1) hi j hj
  unfold load at first next
  rw [bill_next,bill_next,first] at next
  exact Nat.add_left_cancel next

end TicketWindow
