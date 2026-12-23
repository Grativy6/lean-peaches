import FastDepth
namespace Window.Address
open Window.K Window.Warning

-- Fix the exponent of the smaller row. It supplies a common depth.
def Tag (k b : ℕ) := match k with
  | 16 => fromRoot 8 30 8 b
  | 18 => fromRoot 9 11 8 b
  | 20 => fromRoot 10 27 7 b
  | _ => 0

def tags (k : ℕ) := match k with
  | 16 => words16
  | 18 => words18
  | 20 => words20
  | _ => []

def Study (k : ℕ) := k=16 ∨ k=18 ∨ k=20

theorem length_tags {k : ℕ} (g : Study k) : (tags k).length=k := by
  rcases g with rfl|rfl|rfl
  · exact distinct16.2
  · exact distinct18.2
  · exact distinct20.2

theorem tag_of_late {k n b : ℕ} (g : Study k) (h : Late n k b) :
    Tag k b ∈ tags k := by
  have p := depth_min h
  rcases g with rfl|rfl|rfl
  · rw [Tag,paid16 h]
    exact (possible16 (by omega : 7≤b) 0 _).mpr ⟨n,Nat.zero_le _,any_paid h le_rfl,rfl⟩
  · rw [Tag,paid18 h]
    exact (possible18 (by omega : 11≤b) 0 _).mpr ⟨n,Nat.zero_le _,any_paid h le_rfl,rfl⟩
  · rw [Tag,paid20 h]
    exact (possible20 (by omega : 7≤b) 0 _).mpr ⟨n,Nat.zero_le _,any_paid h le_rfl,rfl⟩

theorem distance {n r p : ℕ} (lt : n<r) (eq : n%p=r%p) :
    p≤r-n :=
  Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' lt.le).mp eq)

def Places (k b : ℕ) := match k with
  | 16 => b+4
  | 18 => b-2
  | 20 => b-1
  | _ => 0

theorem spacing {k n r b c : ℕ} (g : Study k) (x : Late n k b) (y : Late r k c)
    (lt : n<r) (same : Tag k b=Tag k c) : 2^(Places k b) ≤ r-n := by
  have low := depth_min x
  have order := ways_mono_runs k _ _ lt.le
  rw [x.2.2,y.2.2] at order
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp order
  apply distance lt
  rcases g with rfl|rfl|rfl
  · rw [Places,←recover16 x (by omega) le_rfl,←recover16 y (by omega) le]
    exact congrArg (out16 b) same
  · rw [Places,←recover18 x (by omega) le_rfl,←recover18 y (by omega) le]
    exact congrArg (out18 b) same
  · rw [Places,←recover20 x (by omega) le_rfl,←recover20 y (by omega) le]
    exact congrArg (out20 b) same

-- A window with this additive width can carry each tag at most once.
def Block (k start : ℕ) :=
  match k with
  | 16 => 16*ways start 16
  | 18 => ways start 18/4
  | 20 => ways start 20/2
  | _ => 0

theorem block_le {k start n b : ℕ} (g : Study k) (h : Late n k b) (le : start≤n) :
    Block k start≤2^(Places k b) := by
  have q := ways_mono_runs k _ _ le
  rw [h.2.2] at q
  have p := depth_min h
  rcases g with rfl|rfl|rfl
  · rw [Block,Places,pow_add]
    omega
  · have e : 2^b=2^(b-2)*4 := by
      calc
        _ = 2^(b-2+2) := by rw [Nat.sub_add_cancel (by omega : 2≤b)]
        _ = _ := pow_add _ _ _
    rw [Block,Places];omega
  · have e : 2^b=2^(b-1)*2 := by
      calc
        _ = 2^(b-1+1) := by rw [Nat.sub_add_cancel (by omega : 1≤b)]
        _ = _ := pow_succ _ _
    rw [Block,Places];omega

def Live (k start n : ℕ) :=
  Extra n k ∧ n≠2*k+1 ∧ start≤n ∧ n<start+Block k start

theorem live_late {k start n : ℕ} (h : Live k start n) : Late n k (ways n k).log2 := by
  obtain ⟨a,b,e⟩ := (power_iff _ _).mp h.1
  exact ⟨a,h.2.1,by rw [e,Nat.log2_two_pow]⟩

theorem within {k start n r : ℕ} (g : Study k) (h : Live k start n) (f : Live k start r)
    (same : Tag k (ways n k).log2=Tag k (ways r k).log2) : n=r := by
  have aux {i j : ℕ} (a : Live k start i) (b : Live k start j)
      (eq : Tag k (ways i k).log2=Tag k (ways j k).log2) : ¬ i < j := by
    intro lt
    have w := block_le g (live_late a) a.2.2.1
    have u := spacing g (live_late a) (live_late b) lt eq
    have := a.2.2.1
    have := b.2.2.2
    omega
  exact Nat.le_antisymm (le_of_not_gt (aux f h same.symm)) (le_of_not_gt (aux h f same))

theorem block_bound {k start : ℕ} (g : Study k)
    (s : Finset ℕ) (hits : ∀ n∈s, Live k start n) : s.card≤k := by
  let code := fun n => Tag k (ways n k).log2
  have inj : Set.InjOn code s :=
    fun _ x _ y h => within g (hits _ x) (hits _ y) h
  have sub : s.image code ⊆ (tags k).toFinset := by
    intro i hi
    obtain ⟨n,p,rfl⟩ := Finset.mem_image.mp hi
    exact List.mem_toFinset.mpr (tag_of_late g (live_late (hits n p)))
  rw [←Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (length_tags g).le)

end Window.Address
