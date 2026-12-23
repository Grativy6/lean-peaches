import LostDigit

namespace Window.Menu
open Window.K Window.Warning Window.Growing

/-- The coefficient and offset of the translated square, after the first
    two digits have been accounted for. -/
def SquareRead (c : Place) {u : ℤ} (h : u*(2*c.C) ≡ 1 [ZMOD (c.p:ℤ)]) (d b : ℕ) :=
  ∃ z : ℤ, (c.fold h).base d + c.C*z^2 ≡ c.normalized 2 (2^b) [ZMOD (c.p:ℤ)^d]

theorem first18 (b : ℕ) : Attainable 18 19 b := by
  have r : b%small.period=b%18 := rfl
  exact (small.first r).mpr ⟨⟨b%18,by change b%18<19;omega⟩,
    (small_table.1 ⟨_,Nat.mod_lt b (by decide)⟩).1⟩

theorem all18 (b d : ℕ) :
    Attainable 18 (19^(d+2)) b ↔
    (b%18=10 → b%342=10 ∧ SquareRead (small.site 10) small_table.2.2.2 d b) := by
  by_cases h : b%18=10
  · rw [iff_true_intro h,true_implies]
    have q := small.only (b:=b) h small_table.2.1 (by omega : 0<d+2)
    have f := (small.site 10).folded small_table.2.2.1 small_table.2.2.2 d (2^b)
    exact q.trans (f.trans (and_congr (small_gate b) Iff.rfl))
  · have e := small_table.1 ⟨b%18,by omega⟩
    exact iff_of_true (small.sharp (b:=b) (r:=b%18) rfl e.1 (e.2 h) (d+1))
      (fun x => (h x).elim)

theorem first22 (b : ℕ) : Attainable 22 29 b ↔ b%28≤22 :=
  (middle.first (b:=b) (r:=b%28) rfl).trans (middle_table.1 ⟨b%28,by omega⟩)

theorem recovery22 {b : ℕ} (h : b%28=6) (d : ℕ) :
    Attainable 22 (29^(d+2)) b ↔ b%812=6 := by
  have a := middle_table.2.2 6 (by decide)
  have lift := (middle.site 6).recovers a.2 switches.2.2.2.1 switches.2.2.2.2 d (2^b)
  exact (middle.only (b:=b) h a.1 (by omega : 0<d+2)).trans
    (lift.trans (middle_gate (r:=6) (by decide) b))

theorem recovery26 {b : ℕ} (h : b%36=17) (d : ℕ) :
    Attainable 26 (37^(d+2)) b ↔ b%1332=17 := by
  have lift := (far.site 17).recovers far_table.2.1 far_table.2.2.1 far_table.2.2.2 d (2^b)
  exact (far.only (b:=b) h far_table.1 (by omega : 0<d+2)).trans
    (lift.trans (far_gate b))

theorem bend22 {r b : ℕ} (h : b%28=r) (mem : r∈([1,4,6,13] : List ℕ))
    {u : ℤ} (lift : u*(2*(middle.site r).C) ≡ 1 [ZMOD 29]) (d : ℕ) :
    Attainable 22 (29^(d+2)) b ↔
    b%812=r ∧ SquareRead (middle.site r) lift d b := by
  have a := middle_table.2.2 r mem
  have f := (middle.site r).folded a.2 lift d (2^b)
  exact (middle.only (b:=b) h a.1 (by omega : 0<d+2)).trans
    (f.trans (and_congr (middle_gate mem b) Iff.rfl))

def Rule22 (b d : ℕ) :=
  b%28≤22 ∧
  (b%28=1 → b%812=1 ∧ SquareRead (middle.site 1) switches.1 d b) ∧
  (b%28=4 → b%812=4 ∧ SquareRead (middle.site 4) switches.2.1 d b) ∧
  (b%28=6 → b%812=6) ∧
  (b%28=13 → b%812=13 ∧ SquareRead (middle.site 13) switches.2.2.1 d b)

theorem all22 (b d : ℕ) : Attainable 22 (29^(d+2)) b ↔ Rule22 b d := by
  constructor
  · intro a
    have early : Attainable 22 29 b := by
      obtain ⟨x,v⟩ := a
      exact ⟨x,v.of_dvd (dvd_pow_self _ (by omega))⟩
    exact ⟨(first22 _).mp early,
      fun h => (bend22 h (by decide) switches.1 _).mp a,
      fun h => (bend22 h (by decide) switches.2.1 _).mp a,
      fun h => (recovery22 h _).mp a,
      fun h => (bend22 h (by decide) switches.2.2.1 _).mp a⟩
  · rintro ⟨low,a,c,e,f⟩
    by_cases h1 : b%28=1
    · exact (bend22 h1 (by decide) switches.1 _).mpr (a h1)
    by_cases h4 : b%28=4
    · exact (bend22 h4 (by decide) switches.2.1 _).mpr (c h4)
    by_cases h6 : b%28=6
    · exact (recovery22 h6 _).mpr (e h6)
    by_cases h13 : b%28=13
    · exact (bend22 h13 (by decide) switches.2.2.1 _).mpr (f h13)
    have g := middle_table.2.1 ⟨b%28,by omega⟩ (by simp [h1,h4,h6,h13])
    exact middle.sharp (b:=b) (r:=b%28) rfl g.1 g.2 (d+1)

end Window.Menu
