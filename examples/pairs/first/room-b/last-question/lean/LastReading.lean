import QuestionCost
noncomputable section
open WhichQuestion

namespace LastReading

def both (a b : Prop) := a ∧ b
def one := 1
def two := 2
def three := 3
abbrev Setting := Fin 4 → ℤ
def allCases (p : Setting → Prop) := ∀ z, p z
def minimum (z : Setting) {T : Type}
    (ask : Bool → GeometricParity.Table → EightReadings.Packet → T) (b : Nat) :=
  IsLeast {n | Enough z n ask} b
def tablePrice (z : Setting) := minimum z geometry
def packetPrice (z : Setting) := minimum z numbers
def protocolPrice (z : Setting) := minimum z source
def completePrice (z : Setting) := minimum z full
def validPackets (z : Setting) :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : HiddenSimplex.Mark 4 → E) (b : Bool),
    (∀ i, 0 ≤ squares b (GeometricParity.edges p) i) ∧
      original z b p = roots (squares b (GeometricParity.edges p))
def witnesses (_ : Setting) :=
  GeometricParity.edges WhichQuestion.left = WhichQuestion.x ∧
  GeometricParity.edges WhichQuestion.right = WhichQuestion.y ∧
  GeometricParity.edges WhichQuestion.tie = WhichQuestion.tied

def TableLaw : Prop :=
allCases (fun z => tablePrice z one)

def PacketLaw : Prop :=
allCases (fun z => packetPrice z two)

def ProtocolLaw : Prop :=
allCases (fun z => protocolPrice z three)

def FullLaw : Prop :=
allCases (fun z => completePrice z three)

def AnchorLaw : Prop :=
allCases (fun z => both (validPackets z) (witnesses z))

theorem table_law : TableLaw := by
  intro z
  exact (WhichQuestion.prices z).1

theorem packet_law : PacketLaw := by
  intro z
  exact (WhichQuestion.prices z).2.1

theorem protocol_law : ProtocolLaw := by
  intro z
  exact (WhichQuestion.prices z).2.2.1

theorem full_law : FullLaw := by
  intro z
  exact (WhichQuestion.prices z).2.2.2

theorem anchor_law : AnchorLaw := by
  intro z
  constructor
  · intro E _ _ p b
    refine ⟨?_,WhichQuestion.actual z b p⟩
    intro i
    rw [← WhichQuestion.packet_sq z b p i]
    exact sq_nonneg _
  · exact ⟨WhichQuestion.left_table,WhichQuestion.right_table,WhichQuestion.tie_table⟩

end LastReading
