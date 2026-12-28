import Tight46

/- Local values from the original auxiliary pair argument. The budget uses
   the actual degree and coefficient height, including both additive terms. -/
namespace Windows46
open Window.FalseRows Window.K Window.Warning Window.FiniteHits Window.Settling
open Window.Shorter ThreeWords Tight46 Fare46

def samples :=
  ∀ x y : ℕ, 0<x → x<y → top≤x.log2 → ∀ t : ℕ, 2≤t →
  ∃ (j : ℕ) (w : ℤ), j≤t ∧ w≠0 ∧ w.natAbs < 2^amount x.log2 y.log2 t ∧
    ∀ D : ℤ, D ∣ (ways y 46:ℤ) → D ∣ ((x:ℤ)-y)^(6*t-j) → D ∣ w

lemma expand (u v t : ℕ) :
    width 46 t*(u+3)+bits 46 t+(v+1)+1 = amount u v t := by
  unfold bits input
  rw [show Window.Roots.perStep 46 = 13 by decide]
  unfold Window.Shorter.width amount
  ring

theorem supplied : samples := by
  intro x y px _ high t ht
  have h : start 46≤x.log2 := high
  obtain ⟨A,B,p,q,ne,diag⟩ := scaled_pair (by decide : 16≤46) t
  obtain ⟨j,hj,w⟩ := nonzero_value (y:=y) (by decide) ht px h p q ne diag
  refine ⟨j,_,hj,w,?_,?_⟩
  · rw [←expand]
    exact (value_size p q x y j px).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · intro D paid near
    apply value_divides diag x y j _ near
    rw [cleared_at]
    exact dvd_mul_of_dvd_right paid _

variable {x y : ℕ}

theorem ordered (boxes : samples) (first : qualifies x) (second : qualifies y)
    (lt : x<y) (eq : tag x=tag y) : False := by
  have dc := amount_close first second lt eq
  have l := first.1
  have u : 0<x := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at l
    exact (by decide : ¬top≤Nat.log2 0) l
  have jump : need x-3≤y.log2 := (Nat.le_log2 (by omega : y≠0)).mpr
    ((Nat.le_of_dvd (by omega : 0<y-x) dc).trans (Nat.sub_le _ _))
  obtain ⟨t,h,low,saved⟩ := (Fare46.price 3805).mpr le_rfl x.log2 y.log2 l jump
  obtain ⟨j,w,hj,nz,bound,test⟩ := boxes x y u lt l t h
  apply bound.not_ge
  apply absolute_floor nz
  apply test
  · exact_mod_cast (dvd_trans (Nat.pow_dvd_pow _ low) second.2)
  · have dv : (2:ℤ)^(need x-3) ∣ (y:ℤ)-x := by
      rw [←Nat.cast_sub lt.le]
      exact_mod_cast dc
    have d := pow_dvd_pow_of_dvd (show (2:ℤ)^(need x-3) ∣ (x:ℤ)-y from
      by rw [←neg_sub];exact dvd_neg.mpr dv) (6*t-j)
    rw [←pow_mul] at d
    exact dvd_trans (pow_dvd_pow _ (saved.trans (Nat.mul_le_mul_left _ (by omega : 5*t≤6*t-j)))) d

def live (n : ℕ) := n=93 ∨ qualifies n
def held (n : ℕ) := Extra n 46
def familyBound (P : ℕ → Prop) (b : ℕ) :=
  ∀ xs : List ℕ, xs.Nodup → (∀ n ∈ xs, P n) → xs.length≤b
def wide := familyBound live

theorem one (boxes : samples) (a : qualifies x) (b : qualifies y) (e : tag x=tag y) : x=y := by
  rcases lt_trichotomy x y with l|q|l
  · exact (ordered boxes a b l e).elim
  · exact q
  · exact (ordered boxes b a l e.symm).elim

theorem register (input : sheet) (h : held x) : live x := by
  by_cases short : x.log2<top
  · exact Or.inl (earlier input h short)
  · exact Or.inr (catches h (by omega))

theorem sep (input : sheet) (boxes : samples) : separate := by
  intro x y a b e f same
  exact one boxes ((register input a).resolve_left e) ((register input b).resolve_left f) same

lemma live_tag (h : qualifies x) : tag x∈roster :=
  (exact46 (le_refl 11) 0 _).mp ⟨x,Nat.zero_le _,
    dvd_trans (Nat.pow_dvd_pow 2 (show 11≤need x by have := (amount_floor h.1).1;omega)) h.2,rfl⟩

theorem reserve (boxes : samples) : wide 45 := by
  intro xs nodup ok
  have sub : xs.map name ⊆ 512::roster := by
    intro a ha
    obtain ⟨n,m,rfl⟩ := List.mem_map.mp ha
    rw [name,List.mem_cons]
    split
    · exact Or.inl rfl
    · exact Or.inr (live_tag ((ok n m).resolve_left (by assumption)))
  have inj : (xs.map name).Nodup := by
    refine List.Nodup.map_on ?_ nodup
    intro x hx y hy eq
    unfold name at eq
    split_ifs at eq <;> try omega
    exact one boxes ((ok x hx).resolve_left (by assumption))
      ((ok y hy).resolve_left (by assumption)) eq
  have bound := inj.length_le_of_subset sub
  rwa [List.length_map,List.length_cons,exact_roster.2.1] at bound

theorem known : held 93 := halfway 46

theorem hit_limit (input : sheet) (boxes : samples) : familyBound held 45 :=
  fun s nd ok => cap_with (sep input boxes) s ⟨nd,ok⟩

theorem fewer (input : sheet) (boxes : samples) (ok : qualifies x) (bad : ¬held x) :
    familyBound held 44 := by
  intro xs h sub
  have fresh : x∉xs := fun m => bad (sub _ m)
  have size := reserve boxes (x::xs) (List.nodup_cons.mpr ⟨fresh,h⟩)
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|m
      · exact Or.inr ok
      · exact register input (sub _ m))
  rw [List.length_cons] at size
  omega

def account (P : ℕ → Prop) (b : ℕ) :=
  ∃ xs : List ℕ, xs.Nodup ∧ xs.length≤b ∧ ∀ n, n∈xs ↔ P n

lemma as_set {P : ℕ → Prop} {b : ℕ} (bound : familyBound P b) :
    {n | P n}.Finite ∧ {n | P n}.ncard≤b := by
  have take (s : Finset ℕ) (sub : (s:Set ℕ)⊆{n | P n}) : s.card≤b := by
    rw [←Finset.length_toList]
    exact bound _ s.nodup_toList fun _ m => sub (Finset.mem_toList.mp m)
  have fin : {n | P n}.Finite := by
    by_contra bad
    obtain ⟨s,sub,size⟩ := Set.Infinite.exists_subset_card_eq bad (b+1)
    have := take s sub
    omega
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact take _ fin.coe_toFinset.subset

lemma complete {P : ℕ → Prop} {b : ℕ} (bound : familyBound P b) : account P b := by
  obtain ⟨f,k⟩ := as_set bound
  rw [Set.ncard_eq_toFinset_card _ f] at k
  exact ⟨f.toFinset.toList,Finset.nodup_toList _,by simpa using k,by simp⟩

theorem census (input : sheet) (boxes : samples) : held 93 ∧ account held 45 :=
  ⟨known,complete (hit_limit input boxes)⟩

end Windows46
