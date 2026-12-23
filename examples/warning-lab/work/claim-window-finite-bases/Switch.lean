import SevenBases

namespace Window.Menu
open Window.K Window.Warning Window.Binary Window.Growing

/-- The cycle used here may be any verified period for the powers. -/
structure Lens where
  k : ℕ
  p : ℕ
  period : ℕ
  le : k≤p
  pos : 1<p
  odd : Odd p
  cheap : Nat.Coprime p k.factorial
  clear : Nat.Coprime p (factorial k)
  turn : 2^period ≡ 1 [MOD p]

namespace Lens
variable (l : Lens) {i b j r d : ℕ}

def site (i : ℕ) : Place := ⟨l.k,l.p+i,l.p,l.le.trans (Nat.le_add_right _ _),l.pos,l.clear⟩
def gives (r i : ℕ) := (along i l.k).2 ≡ 2^r [MOD l.p]

instance (r i : ℕ) : Decidable (l.gives r i) := by unfold gives;infer_instance

theorem same (h : i ≡ j [MOD l.p]) :
    ways i l.k ≡ ways j l.k [MOD l.p] :=
  odd_repeat l.odd (by rw [cycle,ite_eq_left l.cheap.gcd_eq_one];exact h)

theorem test (r i : ℕ) : l.gives r i ↔ ways i l.k ≡ 2^r [MOD l.p] := by
  rw [gives,along_exact]

theorem early (h : b%l.period=r) : 2^b ≡ 2^r [MOD l.p] :=
  period_link l.turn (by rw [←h];exact (Nat.mod_modEq _ _).symm)

theorem first (h : b%l.period=r) :
    Attainable l.k l.p b ↔ ∃ i : Fin l.p, l.gives r i.val := by
  constructor
  · rintro ⟨n,e⟩
    refine ⟨⟨n%l.p,Nat.mod_lt _ (by have := l.pos;omega)⟩,(l.test ..).mpr ?_⟩
    exact (l.same (Nat.mod_modEq _ _)).trans (e.trans (l.early h))
  · rintro ⟨i,hg⟩
    exact ⟨i.val,((l.test ..).mp hg).trans (l.early h).symm⟩

theorem sharp (h : b%l.period=r) (good : l.gives r i)
    (resp : Nat.Coprime (l.site i).B l.p) (d : ℕ) :
    Attainable l.k (l.p^(d+1)) b := by
  have e : ways (l.p+i) l.k ≡ 2^b [MOD l.p] := by
    have t : l.p+i ≡ i [MOD l.p] := Nat.add_mod_left _ _
    exact (l.same t).trans (((l.test ..).mp good).trans (l.early h).symm)
  obtain ⟨n,_,eq⟩ := ((l.site i).ordinary (inverse_of resp) d (2^b)).mpr e
  exact ⟨n,eq⟩

theorem only (h : b%l.period=r) (pin : ∀ z : Fin l.p, l.gives r z.val → z.val=i)
    (pos : 0<d) :
    Attainable l.k (l.p^d) b ↔ (l.site i).atDepth (2^b) d := by
  constructor
  · rintro ⟨n,e⟩
    have a := e.of_dvd (dvd_pow_self _ pos.ne')
    have firstRow := (l.same (Nat.mod_modEq n l.p)).trans (a.trans (l.early h))
    have atI : n%l.p=i := pin ⟨_,Nat.mod_lt _ (by have := l.pos;omega)⟩
      ((l.test ..).mpr firstRow)
    have f : n ≡ i [MOD l.p] := atI ▸ (Nat.mod_modEq n l.p).symm
    exact ⟨n,f.trans (Nat.add_mod_left _ _).symm,e⟩
  · rintro ⟨n,_,e⟩
    exact ⟨n,e⟩

theorem repeat_check (T : ℕ) (pow : 2^T ≡ 1 [MOD l.p^2]) (i r : ℕ)
    (table : ∀ j : Fin T, ((along (l.p+i) l.k).2 ≡ 2^j.val [MOD l.p^2]) ↔ j.val=r)
    (pos : 0<T) (b : ℕ) :
    ways (l.site i).a l.k ≡ 2^b [MOD l.p^2] ↔ b%T=r := by
  have t := table ⟨b%T,Nat.mod_lt _ pos⟩
  rw [along_exact] at t
  have move := period_link pow (Nat.mod_modEq b T)
  exact ⟨fun e => t.mp (e.trans move.symm),fun e => (t.mpr e).trans move⟩

end Lens
end Window.Menu
