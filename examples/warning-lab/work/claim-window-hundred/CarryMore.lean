import FarAway
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}


set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 16384

def groups : List (List Panel) :=
  [group1,group2,group3,group4,group5,group6,group7,group8,
   group9,group10,group11,group12,group13,group14,group15,group16,group17]

def monitors := groups.flatten

def failures (b : ℕ) := (monitors.filter fun v => !(see v b)).map Panel.q

def keep (S : Finset ℕ) (b : ℕ) :=
  b%period ∈ initial ∧ ∀ q∈failures b, q∉S

def sufficient (S : Finset ℕ) := ∀ ⦃b⦄, keep S b → b%ceiling ∈ initial

def coreIDs := ((monitors.map Panel.q).toFinset.erase 739).erase 821

def keepCore (s : List Panel) := s.filter fun v => v.q != 739 && v.q != 821

theorem in_screen (s : List Panel) (e : s∈groups) (ok : keep coreIDs b) :
    allSee (keepCore s) b = true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨a,c⟩ := List.mem_filter.mp hv
  have mem : v∈monitors := List.mem_flatten.mpr ⟨s,e,a⟩
  have key : v.q∈coreIDs := by
    simp only [Bool.and_eq_true,bne_iff_ne] at c
    exact mem_erase.mpr ⟨c.2,mem_erase.mpr ⟨c.1,List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨v,mem,rfl⟩)⟩⟩
  by_contra no
  exact ok.2 _ (List.mem_map.mpr ⟨v,List.mem_filter.mpr
    ⟨mem,by cases ev : see v b <;> first | rfl | exact (no ev).elim⟩,rfl⟩) key

def carryMore (s : List Panel) (m f : ℕ) (before after : List ℕ) :=
  before.all fun r => (List.range f).all fun i =>
    !(allSee (keepCore s) (r+m*i)) || after.contains (r+m*i)

theorem next_screen {s : List Panel} {before after : List ℕ}
    (ok : keep coreIDs b) (old : b%m∈before) (pm : 0<m) (pf : 0<d)
    (dest : m*d=N) (part : s∈groups) (div : fitsPeriod s N=true)
    (next : carryMore s m d before after=true) : b%N ∈ after := by
  have win : allSee (keepCore s) (b%N)=true := by
    apply List.all_eq_true.mpr
    intro v hv
    have h := of_decide_eq_true (List.all_eq_true.mp div _ (List.mem_filter.mp hv).1)
    rw [see,Nat.mod_mod_of_dvd b h]
    exact List.all_eq_true.mp (in_screen s part ok) v hv
  subst N
  let t := b%(m*d)
  have r : t%m∈before := by rw [show t%m=b%m from Nat.mod_mul_right_mod ..];exact old
  have size : t<m*d := Nat.mod_lt _ (Nat.mul_pos pm pf)
  have bound : t/m<d := (Nat.div_lt_iff_lt_mul pm).mpr (by rwa [mul_comm])
  have a := List.all_eq_true.mp (List.all_eq_true.mp next _ r) _ (List.mem_range.mpr bound)
  rw [Nat.mod_add_div] at a
  change allSee (keepCore s) t=true at win
  simpa only [win, Bool.not_true,Bool.false_or,List.contains_iff_mem] using a

theorem all_periodic (dv : fitsPeriod monitors ceiling = true) (b : ℕ) :
    failures (b%ceiling) = failures b := by
  unfold failures
  congr 1
  apply List.filter_congr
  intro v h
  rw [see,see,Nat.mod_mod_of_dvd b (of_decide_eq_true (List.all_eq_true.mp dv _ h))]

theorem shrink {S T : Finset ℕ} (u : S ⊆ T) (h : keep T b) : keep S b :=
  ⟨h.1,fun q a l => h.2 q a (u l)⟩

end Window.Hundred
