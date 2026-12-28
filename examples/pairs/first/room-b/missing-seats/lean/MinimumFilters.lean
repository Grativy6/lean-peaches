import FilterGrid

/- All even sheets from 16 through 64. A width t costs t. Every width
   on the list must be usable at all 25 allowances. -/
namespace Screens
open Window.Rung Window.Samples Window.Shorter Window.Warning

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 32770
variable {k n t u : Nat} {s : List Nat}

def target (k n : Nat) := 16≤k ∧ k≤64 ∧ k%2=0 ∧ k<n ∧ n≠2*k+1 ∧ n∈candidates k 32 14
def works (s : List Nat) := (∀ t∈s, 2≤t ∧ freeOf (mask t) 64) ∧
  (∀ k n, target k n → ∃ t∈s, gate k t n=false)

theorem small_options (ok : 2≤t ∧ freeOf (mask t) 64) (lo : t<37) :
    t=7 ∨ t=13 ∨ t=17 ∨ t=19 ∨ t=29 ∨ t=31 := by
  have h : ∀ i : Fin 37, 2 ≤ i.val → freeOf (mask i.val) 64 →
      i.val=7 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  exact h ⟨t,lo⟩ ok.1 ok.2

theorem first : target 64 131083 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨11,0,0⟩,by decide +kernel, List.mem_map.mpr ⟨3,by decide,?_⟩⟩
  decide +kernel

theorem second : target 64 524301 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨13,0,0⟩,by decide +kernel, List.mem_map.mpr ⟨3,by decide,?_⟩⟩
  decide +kernel

theorem third : target 58 4294967325 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨29,2,4⟩,by decide +kernel, List.mem_map.mpr ⟨4,by decide,?_⟩⟩
  decide +kernel

theorem force (ok : works s) (lo : ∀ t∈s, t<37) :
    (19∈s ∨ 29∈s ∨ 31∈s) ∧ (13∈s ∨ 29∈s ∨ 31∈s) ∧ (13∈s ∨ 17∈s ∨ 19∈s) := by
  have a : gate 64 7 131083=true ∧ gate 64 13 131083=true ∧ gate 64 17 131083=true := by decide +kernel
  have b : gate 64 7 524301=true ∧ gate 64 17 524301=true ∧ gate 64 19 524301=true := by decide +kernel
  have c : gate 58 7 4294967325=true ∧ gate 58 29 4294967325=true ∧
      gate 58 31 4294967325=true := by decide +kernel
  obtain ⟨i,m,x⟩ := ok.2 _ _ first
  obtain ⟨j,n,y⟩ := ok.2 _ _ second
  obtain ⟨r,p,z⟩ := ok.2 _ _ third
  refine ⟨?_,?_,?_⟩
  · rcases small_options (ok.1 i m) (lo i m) with rfl|rfl|rfl|rfl|rfl|rfl <;> grind
  · rcases small_options (ok.1 j n) (lo j n) with rfl|rfl|rfl|rfl|rfl|rfl <;> grind
  · rcases small_options (ok.1 r p) (lo r p) with rfl|rfl|rfl|rfl|rfl|rfl <;> grind

theorem least_single (ok : works [t]) : 37≤t := by
  by_contra! h
  have q := force ok (by simpa)
  simp only [List.mem_singleton] at q
  omega

theorem joint_cost (a : t∈s) (b : u∈s) (ne : u≠t) : t+u≤s.sum := by
  have m := (List.mem_erase_of_ne ne).mpr b
  have p := (List.perm_cons_erase a).sum_eq
  rw [List.sum_cons] at p
  have n := List.single_le_sum (fun x _ => Nat.zero_le x) _ m
  omega

theorem minimum (ok : works s) (low : s.sum≤32) : s.Perm [13,19] := by
  obtain ⟨a,b,c⟩ := force ok fun i m => lt_of_le_of_lt
    (List.single_le_sum (fun x _ => Nat.zero_le x) _ m) (by omega)
  have large (t : Nat) (ge : 29≤t) (m : t∈s) : False := by
    have q : ∃ u∈s, 13≤u ∧ u≤19 := by
      rcases c with h|h|h
      · exact ⟨13,h,by decide⟩
      · exact ⟨17,h,by decide⟩
      · exact ⟨19,h,by decide⟩
    obtain ⟨u,h,p,r⟩ := q
    have := joint_cost m h (by omega)
    omega
  have h13 := b.resolve_right (by rintro (h|h) <;> exact large _ (by decide) h)
  have h19 := a.resolve_right (by rintro (h|h) <;> exact large _ (by decide) h)
  have q := List.perm_cons_erase h13
  have p := List.perm_cons_erase ((List.mem_erase_of_ne (by decide : (19:Nat)≠13)).mpr h19)
  have pair := q.trans (p.cons 13)
  have h := pair.sum_eq
  rw [List.sum_cons,List.sum_cons] at h
  cases e : (s.erase 13).erase 19 with
  | nil => rwa [e] at pair
  | cons v vs =>
    have m : v∈s := pair.mem_iff.mpr (by simp [e])
    have ge := (ok.1 v m).1
    rw [e,List.sum_cons] at h
    omega

/- The upper bounds are checked for the same candidate rows that gave the
   three witnesses. The coverage premise is supplied by FilterGrid. -/
def complete := ∀ {k : Nat}, 16≤k → k≤64 → k%2=0 → sheet k=true

theorem read (grid : complete) (row : target k n) :
    gate k 37 n=false ∧ (gate k 13 n=false ∨ gate k 19 n=false) := by
  obtain ⟨hk,q,e,gt,ne,mem⟩ := row
  obtain ⟨r,u,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,m,eq⟩ := List.mem_map.mp h
  have hs := List.all_eq_true.mp (grid hk q e) r u
  have result := List.all_eq_true.mp hs j m
  change one k (lift k r j).r=true at result
  rw [eq] at result
  simpa [one,gt.not_ge,ne,Bool.and_eq_false_iff] using result

theorem pair (grid : complete) : works [13,19] := by
  constructor
  · intro i m
    simp at m
    rcases m with rfl|rfl <;> decide +kernel
  · intro k n row
    rcases (read grid row).2 with a|a
    · exact ⟨13,by simp,a⟩
    · exact ⟨19,by simp,a⟩

theorem alone (grid : complete) : works [37] := by
  constructor
  · intro i m
    rw [List.mem_singleton] at m
    subst i
    decide +kernel
  · exact fun _ _ row => ⟨37,by simp,(read grid row).1⟩

theorem through (ok : works s) (a : 16≤k) (b : k≤64)
    (lt : n<2^32770) : Extra n k ↔ n=2*k+1 := by
  refine ⟨?_,fun h => h.symm ▸ halfway k⟩
  intro hit
  by_cases e : k%2=0
  · by_contra ne
    have hi : 4≤k.log2 := (Nat.le_log2 (by omega : k≠0)).mpr a
    have room : 32770≤k.log2+precision 14 := by rw [show precision 14=32766 by decide];omega
    obtain ⟨_,seeds_ok⟩ := Option.isSome_iff_exists.mp (every_even a b e).count.1
    have mem := covers (J:=14) (by omega : 2≤k) seeds_ok (by omega) hit
      (lt.trans_le (Nat.pow_le_pow_right (by decide) room))
    obtain ⟨w,hw,fail⟩ := ok.2 k n ⟨a,b,e,((power_iff _ _).mp hit).1,ne,mem⟩
    obtain ⟨low,free⟩ := ok.1 w hw
    have f : freeOf (mask w) k := fun i => free ⟨i.val,lt_of_lt_of_le i.isLt b⟩
    rw [passage low f (Nat.ModEq.refl _) hit] at fail
    contradiction
  · exact (every_odd a b e n).mp hit

theorem least_total : works [13,19] ∧
    ∀ xs : List Nat, works xs → xs.sum≤32 → xs.Perm [13,19] :=
  ⟨pair table,fun _ ok low => minimum ok low⟩

theorem first_width : works [37] ∧ ∀ i, works [i] → 37 ≤ i :=
  ⟨alone table,fun _ ok => least_single ok⟩

theorem smaller_check (a : 16≤k) (b : k≤64) (lt : n<2^32770) :
    Extra n k ↔ n=2*k+1 :=
  through least_total.1 a b lt

theorem only_one_check (a : 16≤k) (b : k≤64) (lt : n<2^32770) :
    Extra n k ↔ n=2*k+1 :=
  through first_width.1 a b lt

end Screens
