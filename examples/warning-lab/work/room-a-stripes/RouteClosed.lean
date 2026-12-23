import RouteShort
import RouteSeed

namespace Stripes.Group3
open Center Slide SquareTest Expansion
open Window.K (ways)

variable {m b t i z a u d w : ℕ} {p : Route}

/-- Each individual record certifies a universal exclusion. The
    square test is used separately to select the record. -/
theorem closed (ok : p.Valid) (late : 28 ≤ m) (fit : t ≤ 2^(m-1))
    (form : t=Stripes.Group3.length m*p.w+u) (pos : 0 < u)
    (address : (1+p.b*p.i)*(a-p.i)=2^(m+p.i)*u)
    (size : 2^p.i*u < (1+p.b*p.i)*t)
    (old : 4 ≤ d) (seed : Frequency.Seed (2^m*t+p.b) a d) : False := by
  obtain ⟨v,live,short,hit⟩ := locate late ok fit form pos address size old seed
  rcases lt_or_ge m 80 with small|big
  · exact short_impossible late small ok live short hit
  exact large_impossible ok big live short hit

theorem cannot_match (fit : t ≤ 2^(m-1)) (tr : Trace m 2 b t a i z u)
    (old : 4 ≤ d) (seed : Frequency.Seed (row b m t) a d)
    (form : t=Stripes.Group3.length m*w+u)
    (found : ∃ p : Route, p.Valid ∧ p.b=b ∧ p.i=i ∧ p.w=w) : False := by
  obtain ⟨r,ok,rfl,rfl,rfl⟩ := found
  have same : ways r.i r.b=1+r.b*r.i := by
    have small := ok.shape.side
    rcases (show r.b=0 ∨ r.b=1 by omega) with eq|eq
    · simp [eq,start_zero]
    · simp [eq,start_one,add_comm]
  exact closed ok tr.late fit form tr.nu (by rw [← same];exact tr.address)
    (by rw [← same];exact tr.size) old (by simpa [row,add_comm] using seed)

end Stripes.Group3
