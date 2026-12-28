import AtMost16
namespace Window.Cuts

def grid : Sheet := [80,10,7,83,84,85,86,87,88,89,90,91,92,93,94,25,53,24,98,99,100,101,102,103,104,105,106,107,108,109,110,21,15,16,26,6,116,117,118,119,120,121,122,123,124,125,126,127,23,62,22,131,132,133,134,135,136,137,138,139,140,141,142,143,12,145]
def rate (x : ℕ) := grid[x]?.getD 1
def eightW : List Sheet := [r16,s16,pieces 4 0 0 [], pieces 2 0 0 [2],
  pieces 2 0 0 [35], pieces 0 0 0 [2,2], pieces 0 0 0 [2,35],pieces 0 0 0 [35,35]]

def code (xs : Sheet) := bill (fun x => 17^x) xs
def bag (xs : Sheet) : Multiset ℕ := xs
def apart (rs : List Sheet) := (rs.map bag).Nodup
def offered (P : Sheet → Prop) (n : ℕ) :=
  ∃ rs : List Sheet, rs.length=n ∧ apart rs ∧ ∀ xs∈rs,P xs

theorem unique {rs : List Sheet} (n : (rs.map code).Nodup) : apart rs := by
  have a : rs.Nodup := List.Nodup.of_map _ n
  rw [apart,List.nodup_map_iff_inj_on a]
  rw [List.nodup_map_iff_inj_on a] at n
  intro xs h ys k e
  exact n xs h ys k (rearrange _ (Multiset.coe_eq_coe.mp e))

def checkRate (p : Tariff) : Bool :=
  ((List.range 66).all fun x => decide (0<p x)) &&
  decide (((List.range 66).map p).Nodup)

theorem rate_sound {p : Tariff} (ok : checkRate p=true) : distinct p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have h := (List.nodup_map_iff_inj_on List.nodup_range).mp (of_decide_eq_true b)
  exact ⟨fun x l => of_decide_eq_true (List.all_eq_true.mp a x (List.mem_range.mpr (by omega))),
    fun x y u v => h x (List.mem_range.mpr (by omega)) y (List.mem_range.mpr (by omega))⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
theorem injective : distinct rate := rate_sound (by decide +kernel)

theorem no_less : lowerBound rate 548 := by
  apply (price _ _).mpr
  exact fun xs m => of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : pool.all (fun q => decide (548≤bill rate q))=true) xs m)

theorem here (xs : Sheet) (m : xs∈eightW) : small xs := by
  have lo : 2∈posts := by decide +kernel
  have hi : 35∈posts := by decide +kernel
  have yes (i j k) (zs : Sheet) (g : regular i j k zs) : small (pieces i j k zs) :=
    (catalogue _).mp (Or.inl ⟨i,j,k,zs,g,.refl _⟩)
  simp only [eightW,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pure_small _ (by simp [pool])
  · exact pure_small _ (by simp [pool])
  all_goals apply yes; constructor <;> simp [lo,hi]

theorem reached : offered (winner rate 548) 8 := by
  refine ⟨eightW,rfl,unique (by decide +kernel),?_⟩
  intro xs m
  exact ⟨here xs m, of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : eightW.all (fun q => decide (bill rate q=548))=true) xs m),no_less⟩

end Window.Cuts
