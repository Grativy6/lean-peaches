import MiddleTable
namespace Window.Address
open Window.K Window.Warning

variable {m a t s e f x y q d L N B : ℕ}

theorem fewer (law : Decides m t d L B N)
    {w b : ℕ} (more : L≤w) (short : b≤B) : Decides m t d w b N :=
  fun i j lo hi p r e => clip (law i j lo hi p r (descend e more)) short

theorem same_forever (law : Resolves m a t) (hi : 2*m < 2*2^q)
    (sz : a+L≤q+s) (sz' : B+1≤q+s)
    (l : Regular (2*m) q s e x) (r : Regular (2*m) q s f y)
    (cl : e≤s) (cr : f≤s)
    (diff : x%2^(B+1)≠y%2^(B+1)) (same : seen m t L x = seen m t L y)
    (d N : ℕ) : ¬ Decides m t d L (B+1) N := by
  intro ok
  obtain ⟨i,li,si,ci⟩ := any_precision hi cl l d N
  obtain ⟨j,lj,sj,cj⟩ := any_precision hi cr r d N
  have z := ok i j li lj ci cj ((digit_address law (clip si sz)).trans
    (same.trans (digit_address law (clip sj sz)).symm))
  exact diff ((clip si sz').symm.trans (z.trans (clip sj sz')))

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

theorem twin16 (d N : ℕ) : ¬Decides 8 30 d 5 1 N :=
  same_forever resolves16 (by decide : 2*8<2*2^4) (s:=6) (x:=6) (y:=11) (e:=0) (f:=0)
    (B:=0) (L:=5) (by decide) (by decide)
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide +kernel) d N

theorem twin16' (d N : ℕ) : ¬Decides 8 30 d 7 2 N :=
  same_forever resolves16 (by decide : 2*8<2*2^4) (B:=1) (L:=7)
    (by decide : 3+7≤4+6) (by decide) r8 r10 (by decide) (by decide)
    (by decide) (pair16.1.trans pair16.2.1.symm) d N

theorem twin20 (d N : ℕ) : ¬Decides 10 27 d 6 1 N :=
  same_forever resolves20 (by decide : 2*10<2*2^4) (B:=0) (L:=6)
    (by decide : 1+6≤4+3) (by decide) r13 r20 (by decide) (by decide)
    (by decide) (pair20.1.trans pair20.2.1.symm) d N

theorem twin18at0 (d N : ℕ) : ¬Decides 9 11 d 0 1 N :=
  same_forever resolves18 (by decide : 2*9<2*2^4) (s:=6) (x:=7) (y:=8) (e:=0) (f:=0)
    (B:=0) (L:=0) (by decide) (by decide)
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide +kernel) d N

theorem twin18at1 (d N : ℕ) : ¬Decides 9 11 d 1 2 N :=
  same_forever resolves18 (by decide : 2*9<2*2^4) (s:=6) (x:=7) (y:=9) (e:=0) (f:=1)
    (B:=1) (L:=1) (by decide) (by decide)
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide +kernel) d N

theorem twin18at2 (d N : ℕ) : ¬Decides 9 11 d 2 3 N :=
  same_forever resolves18 (by decide : 2*9<2*2^4) (s:=6) (x:=7) (y:=11) (e:=0) (f:=0)
    (B:=2) (L:=2) (by decide) (by decide)
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide +kernel) d N

theorem twin18at3 (d N : ℕ) : ¬Decides 9 11 d 3 4 N :=
  same_forever resolves18 (by decide : 2*9<2*2^4) (s:=6) (x:=7) (y:=15) (e:=0) (f:=0)
    (B:=3) (L:=3) (by decide) (by decide)
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide +kernel) d N

theorem twin18at4 (d N : ℕ) : ¬Decides 9 11 d 4 5 N :=
  same_forever resolves18 (by decide : 2*9<2*2^4) (s:=6) (x:=10) (y:=922) (e:=3) (f:=3)
    (B:=4) (L:=4) (by decide) (by decide)
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide +kernel) d N

theorem twin18at7 (d N : ℕ) : ¬Decides 9 11 d 7 8 N :=
  same_forever resolves18 (by decide : 2*9<2*2^4) (s:=6) (x:=37) (y:=933) (e:=6) (f:=6)
    (B:=7) (L:=7) (by decide) (by decide)
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    ((regular_iff _ _ _ _ _).mpr (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide +kernel) d N

end Window.Address
