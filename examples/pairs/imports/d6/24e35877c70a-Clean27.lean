import Core27
namespace Window.Rivals

-- Each panel is listed in increasing order of its positive modulus.
def informative : List ℕ := [22,23,24,25,26,27,29,31,32,33,34]
def five : List ℕ := [23,25,26,27,31]
def separates (p : List ℕ) := only p ∧ ¬all_counts p
def menu := informative.sublists
def singles := menu.filter (fun p => decide (397594≤stride p ∧ stride p < 444014))
def sizeFive (limit : ℕ) :=
  (menu.filter (fun p => decide (p.length=5 ∧ limit ≤ stride p))).length

theorem inside {p : List ℕ} (h : p∈menu) : valid p :=
  fun _ m => legal_pool _ ((by unfold legal; decide +kernel : legal informative)
    ((List.mem_sublists.mp h).subset m))

theorem singles_iff (p : List ℕ) : p∈singles ↔ p∈menu ∧ separates p := by
  simp only [singles,List.mem_filter,decide_eq_true_eq,separates]
  exact and_congr_right fun h => by rw [actual_price (inside h),uniform_price (inside h),not_le]

theorem difference :
    five∈singles ∧ stride five=417105 ∧ permitted 888031 ∧ permitted 1305136 ∧
    same five 888031 1305136 := by
  rw [singles_iff,spaced]
  have p : valid five := by simp [five,valid]
  have q : five∈menu := by
    unfold menu
    rw [List.mem_sublists]
    unfold five informative
    decide
  rw [separates,actual_price p,uniform_price p]
  exact ⟨⟨q,by decide +kernel⟩,by decide +kernel,by unfold permitted;decide,
    by unfold permitted;decide,by unfold Nat.ModEq;decide +kernel⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem census :
    menu.length=2048 ∧ singles.length=10 ∧ sizeFive 397594=114 ∧ sizeFive 444014=111 ∧
    menu.all (fun p => decide (p.length≤4 → stride p≤351509))=true := by decide +kernel

theorem minimum {p : List ℕ} (h : p∈menu) (u : only p) : 5≤p.length := by
  have price := (actual_price (inside h)).mp u
  have low : p.length≤4 → stride p≤351509 :=
    of_decide_eq_true (List.all_eq_true.mp census.2.2.2.2 p h)
  omega

end Window.Rivals
