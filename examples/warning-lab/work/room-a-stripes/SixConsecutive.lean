import WindowDelay

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {M E h : ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem all64 :
    ∀ z : Fin 64, ∀ r : Fin 2, ∃ i : Fin 6, ∃ h : Fin 7,
      i.val+h.val ≤ 6 ∧ (i.val+h.val)%2=r.val ∧ IsDelay z.val 8390 i.val h.val := by
  unfold IsDelay
  decide +kernel

theorem parity650 (p : Prefix A 650 (n+i))
    (c : Choice A (start 650 0) (rate 650 0) x C D W) (s : Stops A x E)
    (old : 41 ≤ n) (later : n+19 ≤ M) (early : i < 6)
    (last : Readable 650 0 M y) (width : i+h ≤ l) (small : h ≤ 14)
    (test : IsDelay (block y n l) 8390 i h) :
    E=n+i+h ∧ C%2=(n+i+h)%2 := by
  have eq := delay_test p (by decide : 0 < 2) c s
    (by norm_num [onset];omega) (by omega) last small width test
  have cost := (early_order p c s).2.1
  have digit := ends_two p
  norm_num [fixedBorrows,onset] at cost
  omega

def Occurs (n r : ℕ) :=
  ∃ C D W x, Lifted.Row (headAt 650 n) (start 650 0) (rate 650 0) x C D W ∧ C%2=r

/-- Every window of six consecutive lengths contains both common-cost
    parities. Hence the two transfer patterns both occur infinitely often. -/
theorem both_six (old : 41 ≤ n) (bit : r < 2) :
    ∃ i < 6, Occurs (n+i) r := by
  obtain ⟨y,read⟩ := read_some (by decide : 650=138 ∨ 650=394 ∨ 650=650)
    (by decide : 0 < 2) (by omega : 40 ≤ n+19)
  have z : block y n 6 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨i,h,width,same,pass⟩ := all64 ⟨_,z⟩ ⟨(n+r)%2,Nat.mod_lt _ (by decide)⟩
  have p : Prefix (headAt 650 (n+i.val)) 650 (n+i.val) := ⟨by omega,by decide,rfl⟩
  obtain ⟨x,C,D,W,E,c,s⟩ := stop_exists p (by decide : 0 < 2)
  have result := parity650 p c.toChoice s old le_rfl i.isLt read width (by omega) pass
  refine ⟨i.val,i.isLt,_,_,_,_,c,?_⟩
  change (i.val+h.val)%2=(n+r)%2 at same
  omega

theorem forced_pattern (old : 41 ≤ n) (bit : r < 2) :
    ∃ i < 6, ∃ C D W D' W' x y,
      Lifted.Row (headAt 650 (n+i)) 234062 (-1) x C D W ∧
      Lifted.Row (headAt 650 (n+i)) 290875 (-2) y C D' W' ∧ C%2=r ∧
      (2*(D:ℤ)-1=C ↔ r=1) ∧ (2*(D':ℤ)-2=C ↔ r=0) := by
  obtain ⟨i,lt,C,D,W,x,c,same⟩ := both_six old bit
  have p : Prefix (headAt 650 (n+i)) 650 (n+i) := ⟨by omega,by decide,rfl⟩
  obtain ⟨_,d,w,d',w',u,v,even,odd,_⟩ := p.rows
  have eq := c.toChoice.unique even.toChoice
  have left := even.toChoice.prices
  have right := odd.toChoice.prices
  norm_num [rate] at left right
  exact ⟨i,lt,_,d,w,d',w',u,v,even,odd,by omega,by omega,by omega⟩

end Stripes.BorrowTime
