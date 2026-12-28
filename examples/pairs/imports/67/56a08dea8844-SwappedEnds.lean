import ReadRoute
namespace Fold
open Stripes Stripes.Lifted Stripes.Reflection

variable {x y z a d n m r i j : Nat}

theorem trim (h : x%2^j=y%2^j) (u : i≤j) : x%2^i=y%2^i :=
  Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ u) h

theorem chain (one : agree x y i) (two : agree y z j) (l : i<j) : agree x z i := by
  refine ⟨one.1.trans (trim two.1 l.le),?_⟩
  intro eq
  exact one.2 (eq.trans (trim two.1 l).symm)

theorem traded (move : agree x y j) (fresh : Paired a (j+1) y z) :
    Paired a d x z ↔ d≤j := by
  constructor
  · intro candidate
    by_contra! hi
    apply move.2
    exact (candidate.reduce hi).flip.partner fresh.flip
  · intro low
    have eq : x ≡ y [MOD 2^d] := trim move.1 low
    exact (eq.add_right z).trans (fresh.reduce (by omega))

theorem head_size (f : family a) (later : 40<m) :
    headAt a m<2^d ↔ m≤d := by
  have p : Prefix (headAt a m) a m := ⟨later.le,f,rfl⟩
  constructor
  · intro lt
    by_contra! hi
    have power := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 40≤m-1)
    have last := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤m-1)
    have h := p.limits
    rw [show 2^m=2^(m-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at h
    omega
  · exact fun le => lt_of_lt_of_le p.limits.2.2.2.1 (Nat.pow_le_pow_right (by decide) le)

theorem stale (f : family a) (later : 40<m)
    (move : agree x y j) (fresh : Paired (headAt a m) (j+1) y z) :
    (headAt a m<2^d ∧ Paired (headAt a m) d x z) ↔ m≤d ∧ d≤j := by
  rw [head_size f later,traded move fresh]

def entry (a r n x : Nat) := ∃ C D W, Row (headAt a n) (start a r) (rate a r) x C D W

theorem has (f : family a) (bit : r<2) (old : 40≤n) : ∃ x, entry a r n x := by
  have p : Prefix (headAt a n) a n := ⟨old,f,rfl⟩
  obtain ⟨C,D,W,x,h⟩ := (p.window bit).classify
  exact ⟨x,C,D,W,h⟩

theorem neighbor (f : family a) (bit : r<2) (old : 40≤n)
    (l : entry a r n x) (h : entry a r (n+1) y) :
    agree x y (shared a r n) := by
  obtain ⟨_,_,_,u⟩ := l
  obtain ⟨_,_,_,v⟩ := h
  rw [head_step old] at v
  have p : Prefix (headAt a n) a n := ⟨old,f,rfl⟩
  exact (boundary (data p bit u v)).2.2

theorem apart (f : family a) (bit : r<2) (old : 40≤n) (lt : n<m)
    (l : entry a r n x) (h : entry a r m y) : agree x y (shared a r n) := by
  induction m,lt using Nat.le_induction generalizing y with
  | base => exact neighbor f bit old l h
  | succ m lt ih =>
    obtain ⟨z,hz⟩ := has f bit (by omega : 40≤m)
    apply chain (ih hz) (neighbor f bit (by omega) hz h)
    unfold shared
    split_ifs <;> omega

theorem spare {w : Nat} (h : ample m w) : m+5≤w := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

/- There is a real opposite entry on the later sheet. Pair it with the
   earlier word. Only the stated depths fit the full new address. -/
theorem across (f : family a) (bit : r<2) (old : 40≤n) (lt : n<m)
    (l : entry a r n x) :
    ∃ z, entry a (1-r) m z ∧ ∀ d,
      (headAt a m<2^d ∧ Paired (headAt a m) d x z) ↔
        m≤d ∧ d≤shared a r n := by
  have past : 40<m := by omega
  have p : Prefix (headAt a m) a m := ⟨past.le,f,rfl⟩
  obtain ⟨C,D,W,F,V,U,Y,ev,od,_,_,pair⟩ := p.rows
  have ge : n+4+1≤V := by
    have h := p.extra
    have i := od.toChoice.large
    have q := od.toChoice.prices
    have u := p.info (by decide : 1<2)
    omega
  interval_cases r
  · refine ⟨Y,⟨C,F,V,od⟩,fun _ => ?_⟩
    have move := apart f (by decide : 0<2) old lt l (show entry a 0 m U from ⟨C,D,W,ev⟩)
    apply stale f past move
    exact pair.reduce (by unfold shared;split_ifs <;> omega)
  · refine ⟨U,⟨C,D,W,ev⟩,fun _ => ?_⟩
    have move := apart f (by decide : 1<2) old lt l (show entry a 1 m Y from ⟨C,F,V,od⟩)
    apply stale f past move
    exact pair.flip.reduce (by unfold shared;split_ifs <;> omega)

end Fold
