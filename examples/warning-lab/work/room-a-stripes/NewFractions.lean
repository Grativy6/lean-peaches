import ReturnedWords

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds Stripes.Continue Deep Window.Settling

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

open Window.Roots (places)
open scoped Classical

def firstAndLater (x : ℕ) (S : Finset ℕ) := Deep.words x 10 7 38 ∪ S

theorem combine {x : ℕ} {S : Finset ℕ}
    (entry : x=59 ∨ x=78) (new : NewWords x S) (small : ∀ i ∈ S, i < 2^83) :
    Covers x 7 83 (firstAndLater x S) ∧
    (firstAndLater x S).card=Deep.count x 10 7 1 1 38 .lost+S.card := by
  have root : Transfer x 10 4 3 7 := ten.mpr (by omega)
  have reach := reach_of_lt root (by decide : baseOrder 7 3+3*(1+38)<2^7)
  obtain ⟨cover,hit⟩ := words_spec root (by omega) reach
  have more : Covers x 7 83 S :=
    ⟨by decide,small,fun k h => ⟨(new k h).1,(new k h).2.2⟩⟩
  have apart : Disjoint (Deep.words x 10 7 38) S := by
    apply disjoint_left.mpr
    intro i hi mem
    have old := hit i (by rw [Nat.mod_eq_of_lt (small i mem)];exact hi)
    have late := (new i (by rwa [Nat.mod_eq_of_lt (small i mem)])).2.1
    exact Verdict.noConfusion (old.symm.trans late)
  exact ⟨cover.join more,by rw [firstAndLater,card_union_of_disjoint apart,words_count]⟩

def grid78 := firstAndLater 78 evenExtra
def grid59 := firstAndLater 59 oddExtra

theorem low78 : Covers 78 7 83 grid78 ∧ 12*grid78.card=11*2^76+5344 := by
  obtain ⟨cover,qty⟩ := combine (Or.inr rfl) even_gain.1
    (fun _ h => mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1)
  refine ⟨cover,?_⟩
  rw [grid78,qty,even_gain.2]
  have extra (z : ℕ) (h : 12*z+32=11*4^38) : 12*(z+448)=11*2^76+5344 := by omega
  exact extra _ (at_ten (by decide : 2 ≤ 38) (by decide)).2.2.2

theorem low59 : Covers 59 7 83 grid59 ∧ grid59.card=3*2^74+1792 := by
  obtain ⟨cover,qty⟩ := combine (Or.inl rfl) odd_gain.1
    (fun _ h => mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1)
  refine ⟨cover,?_⟩
  rw [grid59,qty,odd_gain.2]
  have extra (z : ℕ) (h : 4*z=3*4^38) : z+1792=3*2^74+1792 := by omega
  exact extra _ (at_ten (by decide : 2 ≤ 38) (by decide)).2.1

def grid14 := immediate 83 78 ∪ grid78
def grid27 := immediate 83 59 ∪ grid59

theorem low14 : Covers 14 5 83 grid14 ∧ 48*grid14.card=47*2^78+4*5344 := by
  obtain ⟨cover,qty⟩ := add_initial (Or.inl rfl) low78.1
  refine ⟨cover,?_⟩
  rw [grid14,qty]
  have := low78.2
  omega

theorem low27 : Covers 27 5 83 grid27 ∧ grid27.card=15*2^74+1792 := by
  obtain ⟨cover,qty⟩ := add_initial (Or.inr rfl) low59.1
  refine ⟨cover,?_⟩
  rw [grid27,qty,low59.2]
  rfl

/-- The same complete periods on ordinary cutoffs. Every matching
    allowance in the cover loses at least two roots. -/
theorem periods {b d : ℕ} {S : Finset ℕ} (cover : Covers b d 83 S)
    (low : b < 2^d) (j : ℕ) :
    (members b d (2^83*j)).card=j*2^(83-d) ∧
    j*S.card ≤ (shortfalls b d (2^83*j)).card := by
  have h := (bounds low cover (2^83*j)).1
  rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos 83)] at h
  exact ⟨member_period low cover.fits j,h⟩

end Stripes.Reentry
