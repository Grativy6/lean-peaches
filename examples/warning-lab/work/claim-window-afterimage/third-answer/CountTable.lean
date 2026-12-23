import ShortCount
noncomputable section
namespace Window.Spill
open Window.Addresses Window.K Window.Warning Window.Census Window.Cover Finset

def RowTable (k : ℕ) (xs : List ℕ) (c : ℕ) :=
  ∀ b, seen k b=if b<xs.length then xs[b]?.getD 0 else c

theorem from_chart {k L G C A : ℕ} {tree : Tree} {xs : List ℕ}
    (v : Valid k tree 0 0) (ch : Chart k tree L G C A)
    (size : xs.length=max L G)
    (ok : (List.range xs.length).all (fun i => decide (tally k i tree 0 0=xs[i]?.getD 0))=true) :
    RowTable k xs C := by
  intro b
  split
  · next short =>
    rw [seen,table v (dvd_zero _)]
    exact of_decide_eq_true ((List.all_eq_true.mp ok) b (List.mem_range.mpr short))
  next later =>
    exact (ch.first v _).mpr le_rfl b (by omega) _ (dvd_zero _)

theorem rows11 : RowTable 11 prefix11 2160 := by
  intro b
  split
  · next lt =>
    rw [short_ok]
    exact of_decide_eq_true ((List.all_eq_true.mp prefix_ok) b (List.mem_range.mpr lt))
  next ge => exact tail11 b (Nat.le_of_not_lt ge)

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000
set_option Elab.async false

def prefix14 : List ℕ := [8,14,24,32,44,52,76,76,92,92,124,124]

theorem rows14 : RowTable 14 prefix14 60 :=
  from_chart verified14 chart14 (by decide) (by decide +kernel)

def prefix29 : List ℕ := [16,30,56,96,140,188,228,260,340,340,372,372,436,436,564,564,820,820,1332,1332]

theorem rows29 : RowTable 29 prefix29 308 :=
  from_chart verified29 chart29 (by decide) (by decide +kernel)

def prefix46 : List ℕ := [32,60,108,176,272,376,488,648,776,968,1096,968]

theorem rows46 : RowTable 46 prefix46 1224 :=
  from_chart verified46 chart46 (by decide) (by decide +kernel)

def prefix27 : List ℕ := [16,30,52,84,116,180,260,388,420,548,868,1252,1764,1764,2788,2788,4836]

theorem rows27 : RowTable 27 prefix27 8932 :=
  from_chart verified27 chart27 (by decide) (by decide +kernel)

def prefix91 : List ℕ := [64,124,228,400,656,1040,1488,2256,2896,4176,5456,6992,9040,15184,23376,23376,31568]

theorem rows91 : RowTable 91 prefix91 47952 :=
  from_chart verified91 chart91 (by decide) (by decide +kernel)

def prefix123 : List ℕ := [64,126,244,468,852,1380,1956,2980,4132,6180,7460,9508,13092,21284,29476,37668,45860]

theorem rows123 : RowTable 123 prefix123 62244 :=
  from_chart verified123 chart123 (by decide) (by decide +kernel)

end Window.Spill
