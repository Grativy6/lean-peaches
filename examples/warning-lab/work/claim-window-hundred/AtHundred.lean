import Hop17
import ReaderResult
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

theorem reach1 : Tight 5342931457063200 := hop1 Window.Exponents.main
theorem reach2 : Tight 219060189739591200 := hop2 reach1
theorem reach3 : Tight 9419588158802421600 := hop3 reach2
theorem reach4 : Tight 442720643463713815200 := hop4 reach3
theorem reach5 : Tight 3099044504245996706400 := hop5 reach4
theorem reach6 : Tight 164249358725037825439200 := hop6 reach5
theorem reach7 : Tight 9690712164777231700912800 := hop7 reach6
theorem reach8 : Tight 591133442051411133755680800 := hop8 reach7
theorem reach9 : Tight 1182266884102822267511361600 := hop9 reach8
theorem reach10 : Tight 79211881234889091923261227200 := hop10 reach9
theorem reach11 : Tight 5624043567677125526551547131200 := hop11 reach10
theorem reach12 : Tight 410555180440430163438262940577600 := hop12 reach11
theorem reach13 : Tight 32433859254793982911622772305630400 := hop13 reach12
theorem reach14 : Tight 97301577764381948734868316916891200 := hop14 reach13
theorem reach15 : Tight 8076030954443701744994070304101969600 := hop15 reach14
theorem reach16 : Tight 718766754945489455304472257065075294400 := hop16 reach15
theorem reach17 : Tight 69720375229712477164533808935312303556800 := hop17 reach16

def ceiling : ℕ := 69720375229712477164533808935312303556800

theorem is_lcm : Nat.lcmUpto 100 = ceiling := by decide +kernel
theorem proved : Tight ceiling := reach17

theorem at_hundred : Tight (Nat.lcmUpto 100) := by rw [is_lcm];exact proved

theorem count_labels (eq : (∑ j∈range 17,n.choose j)=2^b) :
    b%ceiling≤16 ∨ b%ceiling=32 :=
  actual proved ((Window.Center.standard_count n 16).trans eq)

theorem exact_labels : {r | ∃ n b, ways n 16=2^b ∧ b%ceiling=r} =
    ↑(insert 32 (range 17) : Finset ℕ) :=
  list_of_residues proved (by decide)

theorem label_for_width (hit : Extra n 16) :
    let b := width (size n 16 false)
    (b%ceiling ≤ 16 ∨ b%ceiling=32) ∧ width (size n 16 true)=b+1 := by
  obtain ⟨_,b,e⟩ := (power_iff ..).mp hit
  exact ⟨(width_eq e).symm ▸ actual proved e,hit⟩

theorem later_width (hit : Extra n 16) (off : n≠33) :
    ceiling ≤ width (size n 16 false) := by
  obtain ⟨_,b,e⟩ := (power_iff ..).mp hit
  rw [width_eq e]
  exact later proved (by have := lower_half _ _ hit;omega) e

def floorBits : ℕ := ceiling/16+3

theorem digits (hit : Extra n 16) (off : n≠33) : floorBits≤n.log2+1 :=
  bits_at (t:=ceiling/16) proved hit off (by decide +kernel)

theorem packed_bytes (hit : Extra n 16) (off : n≠33) :
    544690431482128727847920382307127371538≤(n.log2+8)/8 := by
  have z := digits hit off
  rw [show floorBits=4357523451857029822783363058457018972303 by decide +kernel] at z
  omega

theorem through (small : n.log2+1<floorBits) : Extra n 16 ↔ n=33 := by
  constructor
  · intro h
    exact of_not_not (fun off => small.not_ge (digits h off))
  rintro rfl
  exact halfway 16

theorem small_reader (hit : Extra n 16) :
    from_row (n%37)=some (width (size n 16 false)%ceiling) ∧
    width (size n 16 false)%33=width (size n 16 false)%ceiling := by
  obtain ⟨_,b,eq⟩ := (power_iff ..).mp hit
  rw [width_eq eq]
  exact ⟨reading proved (by decide +kernel) eq,
    read33 (by decide +kernel) (actual proved eq)⟩

end Window.Hundred
