import Sunflower
import FiftyTwo
import PrivateLabels
import NineLabels

noncomputable section
namespace EveryVoice
open Layouts ThreeMarks PrivateLabels NineLabels FieldTest FiftyTwo
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192



-- Test all one-observer deletions. The proper_law theorem covers arbitrary smaller groups.
def Valid (xs : List Nat) := xs.Nodup ∧ ∀ x, x∈xs → x∈designs
def Essential (xs : List Nat) :=
  Wins (pool xs) ∧ ∀ ys, ys∈drops xs → ¬Wins (pool ys)

def InBudget (n labels : Nat) :=
  ∃ xs, Valid xs ∧ Essential xs ∧ xs.length=n ∧ weight (pool xs) ≤ labels

theorem bounded_law (xs : List Nat) (v : Valid xs) : Bounded xs :=
  fun x h => ((sample_law x).mp (v.2 x h)).1

theorem pooled_law (xs : List Nat) (v : Valid xs) : pool xs < 2048 :=
  PrivateLabels.bounded_law xs (EveryVoice.bounded_law xs v)

theorem witness_law (m : Nat) (h : m<2048) :
    Wins m ↔ ∃ w, w∈winners ∧ Layouts.subset w m=true := by
  rw [(entire_law m h).1]
  exact List.any_eq_true

theorem essential_law (xs : List Nat) (v : Valid xs) :
    Essential xs ↔ Wins (pool xs) ∧
      ∀ w, w∈winners → Layouts.subset w (pool xs)=true → Matters w xs := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro w hw s ys del eq
    apply h.2 ys del
    have inside : Layouts.subset w (pool ys)=true := by
      unfold Layouts.subset
      apply beq_iff_eq.mpr
      rw [Nat.and_comm]
      exact eq.trans (full_law w xs s)
    exact more_law inside (Winners.winners_law _ hw)
  rintro ⟨ok,test⟩
  refine ⟨ok,?_⟩
  intro ys del won
  have inc := sub_law xs ys del
  have small := PrivateLabels.bounded_law ys
    (fun x i => EveryVoice.bounded_law xs v x (inc x i))
  obtain ⟨w,mem,h⟩ := (witness_law _ small).mp won
  have total := trans_law h (monotone_law _ _ inc)
  exact test w mem total ys del ((full_law _ _ h).trans (full_law _ _ total).symm)

theorem proper_law (xs ys : List Nat) (v : Valid xs) (h : Essential xs)
    (inc : ∀ u,u∈ys → u∈xs) (proper : ∃ u,u∈xs ∧ u∉ys) :
    Defeat (pool ys) ∧ ¬Wins (pool ys) := by
  obtain ⟨u,i,j⟩ := proper
  obtain ⟨zs,m,k⟩ := drop_law xs u i
  have less := monotone_law ys zs (fun a ha => k a (inc a ha) (fun eq => j (eq ▸ ha)))
  have lose : ¬Wins (pool ys) := fun g => h.2 zs m (more_law less g)
  have small := PrivateLabels.bounded_law ys
    (fun x f => EveryVoice.bounded_law xs v x (inc x f))
  exact ⟨(entire_law _ small).2.2.mp lose,lose⟩

theorem nonempty_law (xs : List Nat) (h : Essential xs) : xs ≠ [] := by
  intro e
  subst xs
  have j := (entire_law 0 (by decide)).1.mp h.1
  exact (by decide : containsWinner 0 ≠ true) j

theorem upper_law (xs : List Nat) (v : Valid xs) (h : Essential xs) : xs.length ≤ 5 := by
  obtain ⟨w,mem,f⟩ := (witness_law _ (pooled_law _ v)).mp h.1
  have g := (essential_law xs v).mp h |>.2 w mem f
  have flags := List.all_eq_true.mp table_law.2.2.1 w mem
  have j := Bool.and_eq_true_iff.mp flags
  have size : weight w=5 := beq_iff_eq.mp j.2
  have small : w<2048 := of_decide_eq_true j.1
  have p := PrivateLabels.count_law w xs small g
  rw [full_law _ _ f,size] at p
  exact p

theorem lower_law (xs : List Nat) (v : Valid xs) (h : Essential xs) :
    xs.length + 4 ≤ weight (pool xs) := by
  have m : Matters (pool xs) xs := by
    intro ys del eq
    have s : Layouts.subset (pool xs) (pool ys)=true := by
      unfold Layouts.subset
      apply beq_iff_eq.mpr
      unfold view at eq
      rw [Nat.and_comm,eq,Nat.and_self]
    exact h.2 ys del (more_law s h.1)
  have wid (x : Nat) (i : x∈xs) : 5≤weight (x &&& pool xs) := by
    rw [row_view_law x xs i,((sample_law _).mp (v.2 x i)).2]
  have z := price_law (pool xs) 5 xs (pooled_law _ v) m (nonempty_law _ h) wid
  unfold view at z
  rw [Nat.and_self] at z
  omega

theorem key_law (m : Nat) (h : m<2048) (zone : Layouts.subset m 511=true) :
    Wins m ↔ Layouts.subset key m=true := by
  constructor
  · intro won
    obtain ⟨w,h1,h2⟩ := (witness_law m h).mp won
    have f : w∈winners.filter (fun w => Layouts.subset w 511) :=
      List.mem_filter.mpr ⟨h1,trans_law h2 zone⟩
    rw [window_law] at f
    exact (List.mem_singleton.mp f) ▸ h2
  intro s
  exact more_law s Winners.win19_law

theorem construction_law (n : Nat) (l : 1≤n) (u : n≤5) :
    Valid (family n) ∧ Essential (family n) ∧ (family n).length=n ∧ weight (pool (family n))=n+4 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := unpack_law _ _ (each_law n l u)
  have v : Valid (family n) := ⟨a,c⟩
  refine ⟨v,⟨(key_law _ (pooled_law _ v) e).mpr f,?_⟩,b,d⟩
  intro ys m won
  have inc := sub_law _ _ m
  have small := PrivateLabels.bounded_law ys
    (fun x h => EveryVoice.bounded_law _ v x (inc x h))
  have sub := trans_law (monotone_law _ _ inc) e
  have yes := (key_law _ small sub).mp won
  rw [g _ m] at yes
  contradiction

theorem four_law :
    Valid quartet ∧ Essential quartet ∧ quartet.length=4 ∧ weight (pool quartet)=8 ∧
    (∀ ys, ys∈drops quartet → Defeat (pool ys)) := by
  obtain ⟨v,h,l,k⟩ := construction_law 4 (by decide) (by decide)
  refine ⟨v,h,l,k,?_⟩
  intro ys mem
  have small := PrivateLabels.bounded_law ys
    (fun x i => EveryVoice.bounded_law quartet v x (sub_law _ _ mem x i))
  exact (entire_law _ small).2.2.mp (h.2 ys mem)

theorem spectrum_law (n labels : Nat) :
    InBudget n labels ↔ 1≤n ∧ n≤5 ∧ n+4≤labels := by
  constructor
  · rintro ⟨xs,v,h,rfl,size⟩
    have k := nonempty_law xs h
    have e := upper_law xs v h
    have z := lower_law xs v h
    cases xs <;> simp only [List.length_nil,List.length_cons] at * <;> first | contradiction | omega
  rintro ⟨l,u,z⟩
  obtain ⟨v,h,size,eq⟩ := construction_law n l u
  exact ⟨_,v,h,size,eq.le.trans z⟩

theorem equality_law (xs : List Nat) (v : Valid xs) (h : Essential xs) (two : 2≤xs.length) :
    weight (pool xs)=xs.length+4 ↔ Sunflower.Flower xs 4 := by
  have b := EveryVoice.bounded_law xs v
  have sizes (x : Nat) (hx : x∈xs) := ((sample_law x).mp (v.2 x hx)).2
  constructor
  · intro c
    have m : Matters (pool xs) xs := by
      intro ys del eq
      apply h.2 ys del
      apply more_law _ h.1
      unfold Layouts.subset
      apply beq_iff_eq.mpr
      unfold view at eq
      rw [Nat.and_comm,eq,Nat.and_self]
    exact Sunflower.flower_law xs 4 b m two sizes c
  rintro ⟨core,w,inside,_⟩
  exact Nat.le_antisymm (Sunflower.common_law xs 4 b sizes core w inside) (lower_law xs v h)

theorem example_law :
    Valid quartet ∧ Essential quartet ∧ Sunflower.Flower quartet 4 ∧
    (∀ ys, (∀ t, t∈ys → t∈quartet) → (∃ t, t∈quartet ∧ t∉ys) →
        Defeat (pool ys) ∧ ¬Wins (pool ys)) :=
  ⟨four_law.1,four_law.2.1,(equality_law quartet four_law.1 four_law.2.1 (by decide)).mp (by decide),
    fun ys => proper_law quartet ys four_law.1 four_law.2.1⟩

def LosingGroup (n budget : Nat) :=
  ∃ xs, Valid xs ∧ Essential xs ∧ xs.length=n ∧ weight (pool xs) ≤ budget ∧
    ∀ x,x∈xs → Defeat x ∧ ¬Wins x

theorem losing_law (n budget : Nat) :
    LosingGroup n budget ↔ 2≤n ∧ n≤5 ∧ n+4≤budget := by
  constructor
  · rintro ⟨xs,v,h,z,w,alone⟩
    have u := (spectrum_law n budget).mp ⟨xs,v,h,z,w⟩
    refine ⟨?_,u.2⟩
    by_cases g : n=1
    · rcases xs with _|⟨a,_|⟨b,tail⟩⟩
      · simp [g] at z
      · have win := h.1
        simp only [pool,Nat.or_zero] at win
        exact ((alone a (by simp)).2 win).elim
      · simp [g] at z
    omega
  rintro ⟨l,u,w⟩
  obtain ⟨v,h,len,sz⟩ := construction_law n (by omega) u
  refine ⟨_,v,h,len,sz.le.trans w,?_⟩
  intro x mem
  have proper : ∃ a,a∈family n ∧ a∉[x] := by
    by_contra! e
    have t := List.Nodup.length_le_of_subset v.1 (show family n ⊆ [x] from fun a i => e a i)
    simp only [List.length_cons,List.length_nil] at t
    omega
  have bad := proper_law _ [x] v h (by simpa using mem) proper
  simpa only [pool,Nat.or_zero] using bad
end EveryVoice
