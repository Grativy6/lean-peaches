import Quotes
namespace Parcel
open RunNames
def paired {T : Type} (P Q : List T → Prop) (m : Nat) (tag : Nat → Nat) :=
  knows P Q m tag ∧ knows Q P m tag
def canPair {T : Type} (P Q : List T → Prop) (m n : Nat) :=
  ∃ tag, Fits (m+1) n tag ∧ paired P Q m tag
def leastC (x y : Nat) := min x y

def Stretch : Nat → Nat → Nat → Nat :=
fun m a b => minusC (plusC m one) (plusC a b)

def Extra : Nat → Nat → Nat → Nat :=
fun m a b => leastC (minusC b a) (Stretch m a b)

def BothSlots : Nat → Nat → Nat → Nat :=
fun m a b => plusC (Spaces m a b) (Extra m a b)

def route (m a b i : Nat) :=
  if a ≤ i ∧ i < b ∧ i+b ≤ m then 1+(i-a)
  else if b ≤ i ∧ i+a ≤ m then 1+Extra m a b+(i-b) else 0
def cutOf (m a b r : Nat) :=
  if r=0 then 0
  else if r ≤ Extra m a b then a+(r-1) else b+(r-1-Extra m a b)

def RouteLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allMap (fun tag =>
  iffP (paired P Q m tag) (both (MustSplit m a b tag) (MustSplit m b a tag)))))

def EitherLaw : Prop :=
allProblems (fun _ P Q a b => implies (leN a b)
  (allN (fun m => paired P Q m (route m a b))))

def SizeLaw : Prop :=
allProblems (fun _ P Q a b => implies (leN a b)
  (allN (fun m => allN (fun n =>
     iffP (canPair P Q m n) (leN (BothSlots m a b) n)))))

def WireLaw : Prop :=
allProblems (fun _ P Q a b => implies (leN a b)
  (allN (fun m => allN (fun k =>
    iffP (canPair P Q m (power k)) (leN (BothSlots m a b) (power k))))))

def BlindLaw : Prop :=
both (possible plate welded five two)
  (both (possible welded plate five two)
    (both (deny (canPair welded plate five two)) (canPair welded plate five three)))

theorem route_law : RouteLaw := by
  intro T P Q a b p q m tag
  exact and_congr (tag_law _ _ _ _ _ p q m tag) (tag_law _ _ _ _ _ q p m tag)

theorem shares {m a b i j : Nat} (sorted : a ≤ b)
    (inside : Band m a b i ∨ Band m b a i) (same : route m a b i = route m a b j) : i=j := by
  unfold Band both leN plusC at inside
  unfold route Extra leastC Stretch plusC minusC one at same
  grind

theorem either_law : EitherLaw := by
  intro T P Q a b p q le m
  apply (route_law _ _ _ _ _ p q m _).mpr
  exact ⟨fun _ _ here _ e => shares le (.inl here) e,
         fun _ _ here _ e => shares le (.inr here) e⟩

theorem bounded (m a b : Nat) (le : a ≤ b) :
    Fits (m+1) (BothSlots m a b) (route m a b) := by
  intro i _
  unfold route ltN BothSlots Spaces Extra leastC Stretch plusC minusC one
  split
  · omega
  · split <;> omega

theorem cut_of {m a b r : Nat} (pos : 1≤a) (le : a≤b) (bound : r < BothSlots m a b) :
    cutOf m a b r ≤ m ∧ route m a b (cutOf m a b r) = r ∧
    (r=0 ∨ Band m a b (cutOf m a b r) ∨ Band m b a (cutOf m a b r)) := by
  unfold BothSlots Spaces Extra leastC Stretch plusC minusC one at bound
  unfold route cutOf Band both leN Extra leastC Stretch plusC minusC one
  split
  · simp_all [Nat.not_le.mpr pos,show ¬b≤0 by omega]
  · split <;> split <;> first | omega | (split <;> omega)

theorem size_law : SizeLaw := by
  intro T P Q a b p q le m n
  constructor
  · rintro ⟨tag,fit,h⟩
    obtain ⟨l,r⟩ := (route_law _ _ _ _ _ p q m tag).mp h
    have apart (i j : Nat) (e : Band m a b i ∨ Band m b a i)
        (v : j≤m) (t : tag i = tag j) : i=j :=
      e.elim (fun h => l i j h v t) (fun h => r i j h v t)
    apply (capacity_law _ _).mp
    refine ⟨fun x => tag (cutOf m a b x),
      fun i v => fit _ (Nat.lt_succ_of_le (cut_of p.1 le v).1), (label_law _ _).mpr ?_⟩
    intro i j u v e
    obtain ⟨x,xi,y⟩ := cut_of p.1 le u
    obtain ⟨z,zj,w⟩ := cut_of p.1 le v
    change tag (cutOf m a b i) = tag (cutOf m a b j) at e
    have eq : cutOf m a b i = cutOf m a b j := by
      rcases y with l0|l1
      · rcases w with r0|r1
        · rw [l0,r0]
        · exact (apart _ _ r1 x e.symm).symm
      · exact apart _ _ l1 z e
    rw [eq,zj] at xi
    exact xi.symm
  · intro h
    exact ⟨route m a b,fun i hi => Nat.lt_of_lt_of_le (bounded m a b le i hi) h,
      either_law _ _ _ _ _ p q le m⟩

theorem wire_law : WireLaw :=
  fun _ _ _ _ _ p q le m k => size_law _ _ _ _ _ p q le m (power k)

theorem blind_law : BlindLaw := by
  have p := workshop_law.1
  have w := workshop_law.2.1
  have count := size_law _ _ _ _ _ w p (Nat.le_succ 2) 5
  exact ⟨(buyer_law 5 2).mpr (Nat.le_refl 2),
    (stamp_law _ _ _ _ _ w p 5 2).mpr (Nat.le_refl 2),
    fun bad => Nat.not_succ_le_self 2 ((count 2).mp bad),
    (count 3).mpr (Nat.le_refl 3)⟩
end Parcel
