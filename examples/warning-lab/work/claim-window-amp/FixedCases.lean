import FibrePrice
import TwentySeven

namespace Window.Amp
open Window.K Window.Warning

theorem along_count (k n : ℕ) : ways n k=(along n k).2 := by rw [along_exact]

theorem fare :
    (∀ a : Fin 2, spacing 7 27 a.val=296010) ∧
    spacing 7 27 2=8584290 ∧
    width 7 27=444014 ∧ cutoff 7 27=2 ∧
    shade 7 1=0 ∧ shade 7 2= -4 := by decide +kernel

theorem twice_passes :
    ways 27 7=1285624 ∧
    Near 7 27 989614 ∧ Agrees 7 27 989614 1 ∧
    ¬Agrees 7 27 989614 2 ∧ options 7 27 1 1285624=2 := by
  rw [along_count]
  decide +kernel

theorem exactly_two (x : ℕ) :
    Near 7 27 x ∧ Agrees 7 27 x 1 ↔ x=989614 ∨ x=1285624 := by
  have q := (actual_states (by decide : 0<7) (by decide : 2*7≤27) 1).1 x
  rw [twice_passes.1,twice_passes.2.2.2.2] at q
  rw [q]
  constructor
  · rintro ⟨i,l,rfl⟩
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide +kernel
  · rintro (rfl|rfl)
    · exact ⟨0,by decide,by decide +kernel⟩
    · exact ⟨1,by decide,by decide +kernel⟩

theorem exactly_one (x : ℕ) :
    Near 7 27 x ∧ Agrees 7 27 x 2 ↔ x=1285624 := by
  rw [short_decode (by decide) (by decide) (by unfold Fixed;decide +kernel : Fixed 7 27 2),
    twice_passes.1]

theorem sixteen_square :
    Ambiguous 16 3136 0 ∧ cutoff 16 3136=1 ∧ states 16 3136 0=2 := by
  refine ⟨previous (by decide) (by decide) (along_count _ _) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem seventeen_square :
    Ambiguous 17 14161 0 ∧ cutoff 17 14161=1 ∧ states 17 14161 0=2 := by
  refine ⟨previous (by decide) (by decide) (along_count _ _) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

theorem sixteen_last_count : IsGreatest {n | 3*16<n ∧ Ambiguous 16 n 0} 3136 := by
  exact ⟨⟨by decide,sixteen_square.1⟩,fun n h =>
    sixteen_last.2 (show 3*16<n ∧ ¬Fixed 16 n 0 from
      ⟨h.1,possible (by decide) (by have := h.1;omega) h.2⟩)⟩

theorem seventeen_last_count : IsGreatest {n | 3*17<n ∧ Ambiguous 17 n 0} 14161 := by
  exact ⟨⟨by decide,seventeen_square.1⟩,fun n h =>
    seventeen_last.2 (show 3*17<n ∧ ¬Fixed 17 n 0 from
      ⟨h.1,possible (by decide) (by have := h.1;omega) h.2⟩)⟩

theorem old_friends :
    (List.range 6).map (states 42 137)=[104720,104720,754,754,17,1] ∧
    (List.range 6).map (fun i => options 42 137 i (ways 137 42))=[104720,104720,753,753,16,1] ∧
    cutoff 42 137=5 ∧ exponent 42 137=119 := by
  rw [along_count]
  decide +kernel

theorem one_bit_between :
    (¬Enough 42 137 4 (2^4)) ∧ Enough 42 137 4 (2^5) ∧
    options 42 137 4 (ways 137 42)=2^4 := by
  rw [least_states (by decide) (by decide),least_states (by decide) (by decide),along_count]
  decide +kernel

theorem two_controls :
    accepted 2 90=true ∧ accepted 3 23=true ∧ accepted 7 27=false ∧
    accepted 42 137=false ∧ accepted 0 0=false ∧ accepted 0 1=true := by decide +kernel

end Window.Amp
