import OldReports
namespace OldPrice
open OldFineGrid OldLens OldOrders
set_option maxHeartbeats 6800000

def lost (p : Plan) (i : Int) : Int := if p i then 0 else 1
def fee (p : Plan) (i j : Int) := lost p i + lost p j
def total (p : Plan) :=
  fee p 1688103492 (-173230345) +
  fee p 1688120942 (-173223200) +
  fee p 1688163849 (-173205632) +
  fee p 1688170209 (-173203028) +
  fee p 1688179031 (-173199416) +
  fee p 1689405784 (-172697444) +
  fee p 1690054737 (-172432140)
def Covered (p : Plan) :=
  1 ≤ fee p 1688103492 (-173230345) ∧
  1 ≤ fee p 1688120942 (-173223200) ∧
  1 ≤ fee p 1688163849 (-173205632) ∧
  1 ≤ fee p 1688170209 (-173203028) ∧
  1 ≤ fee p 1688179031 (-173199416) ∧
  1 ≤ fee p 1689405784 (-172697444) ∧
  1 ≤ fee p 1690054737 (-172432140)
def KeepFive (p : Plan) :=
  lost p (-173230345) = 0 ∧
  lost p (1688163849) = 0 ∧
  lost p (1688170209) = 0 ∧
  lost p (1688179031) = 0 ∧
  lost p (1690054737) = 0
def Best (p : Plan) :=
  lost p (1688103492) = 1 ∧
  lost p (-173205632) = 1 ∧
  lost p (-173203028) = 1 ∧
  lost p (-173199416) = 1 ∧
  lost p (-172432140) = 1 ∧
  fee p 1688120942 (-173223200) = 1 ∧
  fee p 1689405784 (-172697444) = 1

theorem local_law (p : Plan) (i j : Int) :
    1 ≤ fee p i j ↔ (p i=true → p j=true → False) := by
  unfold fee lost
  cases p i <;> cases p j <;> decide

theorem all_law (p : Plan) : Clean p ↔ Covered p := by
  unfold Covered
  simp only [local_law]
  constructor
  · intro h
    exact ⟨h 1688103492 (-173230345) (by unfold Conflict;omega),
      h 1688120942 (-173223200) (by unfold Conflict;omega),
      h 1688163849 (-173205632) (by unfold Conflict;omega),
      h 1688170209 (-173203028) (by unfold Conflict;omega),
      h 1688179031 (-173199416) (by unfold Conflict;omega),
      h 1689405784 (-172697444) (by unfold Conflict;omega),
      h 1690054737 (-172432140) (by unfold Conflict;omega)⟩
  · rintro ⟨a,b,c,d,e,f,g⟩ i j clash
    rcases clash with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

theorem seven_law (p : Plan) (h : OneTrip p) : 7 ≤ total p := by
  have k := (all_law p).mp ((trip_iff p).mp h)
  unfold Covered at k
  unfold total
  omega

theorem four_law (p : Plan) (k : KeepFive p) :
    (OneTrip p ∧ total p = 7) ↔ Best p := by
  rw [trip_iff,all_law]
  unfold KeepFive at k
  unfold Covered Best total fee
  omega

def choose (a b : Bool) (j : Int) : Bool :=
  if j = (1688103492) then false else
  if j = (-173205632) then false else
  if j = (-173203028) then false else
  if j = (-173199416) then false else
  if j = (-172432140) then false else
  if j = 1688120942 then a else if j = (-173223200) then !a else
  if j = 1689405784 then b else if j = (-172697444) then !b else true

theorem choose_law (a b : Bool) :
    KeepFive (choose a b) ∧ OneTrip (choose a b) ∧ total (choose a b) = 7 ∧
    choose a b 1688120942 = a ∧ choose a b 1689405784 = b := by
  rw [trip_iff,all_law]
  unfold KeepFive Covered
  cases a <;> cases b <;> decide +kernel

theorem digits_law (a b : Bool) (n : Nat) (h : n ≤ 6) (i : Int) :
    choose a b ((2*i+1)*10^(6-n)) = true := by
  have aux (t : Int) (p : t ≠ (1688103492) ∧ t ≠ (-173205632) ∧ t ≠ (-173203028) ∧ t ≠ (-173199416) ∧ t ≠ (-172432140) ∧ t ≠ (1688120942) ∧ t ≠ (-173223200) ∧ t ≠ (1689405784) ∧ t ≠ (-172697444)) : choose a b t = true := by
    rcases p with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩
    simp [choose,a0,a1,a2,a3,a4,a5,a6,a7,a8]
  apply aux
  interval_cases n <;> norm_num <;> omega

theorem required_law (p : Plan) (d : ∀ i : Int, p (2*i+1)=true) : KeepFive p := by
  unfold KeepFive lost
  have h0 : p (-173230345)=true := by rw [show (-173230345:Int)=2*(-86615173)+1 by decide];exact d _
  have h1 : p (1688163849)=true := by rw [show (1688163849:Int)=2*(844081924)+1 by decide];exact d _
  have h2 : p (1688170209)=true := by rw [show (1688170209:Int)=2*(844085104)+1 by decide];exact d _
  have h3 : p (1688179031)=true := by rw [show (1688179031:Int)=2*(844089515)+1 by decide];exact d _
  have h4 : p (1690054737)=true := by rw [show (1690054737:Int)=2*(845027368)+1 by decide];exact d _
  simp [h0,h1,h2,h3,h4]

end OldPrice
