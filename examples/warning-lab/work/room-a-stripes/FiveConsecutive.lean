import SixConsecutive

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

def witness229 : ℕ := 2578001939559313204197280540207633631999921998678290500994946425918030

set_option maxRecDepth 35000 in
set_option maxHeartbeats 10000000 in
theorem probe229 : ticket (headAt 650 229) witness229 231 456 456 := by
  unfold ticket
  decide +kernel

theorem word229 :
    ∃ y, Readable 650 0 229 y ∧ block y 210 8=229 := by
  have base : 650=138 ∨ 650=394 ∨ 650=650 := by decide
  have p : Prefix (headAt 650 229) 650 229 := ⟨by decide,base,rfl⟩
  obtain ⟨y,read⟩ := read_some base (by decide : 0 < 2) (by decide : 40 ≤ 229)
  have rem := read.rem
  norm_num [start] at rem
  have parity : y%2=witness229%2 := by unfold witness229;omega
  have close := (p.dominant.precision parity (by decide : 1 ≤ 218)).mp
    (((ticket_high probe229).of_le (by decide : (218:ℤ)+1-(3:ℕ) ≤ (231:ℤ)-2)).sub
      (read.hit.of_le (by decide)))
  have prefixEq := Deep.trim (by decide : 210 ≤ 218) close
  have eq := (Stripes.Continue.digit_agree prefixEq 8).mp close
  exact ⟨y,read,eq.trans (by decide)⟩

theorem five_marks :
    ∀ i : Fin 5, ∃ h : Fin 9, i.val+h.val ≤ 8 ∧ (i.val+h.val)%2=1 ∧
      IsDelay 229 8390 i.val h.val := by
  unfold IsDelay
  decide +kernel

/-- Lengths 210 through 214 have the same transfer side. -/
theorem five_same (small : i < 5) :
    Occurs (210+i) 1 ∧ ¬Occurs (210+i) 0 := by
  obtain ⟨y,read,eq⟩ := word229
  obtain ⟨h,len,same,check⟩ := five_marks ⟨i,small⟩
  rw [← eq] at check
  have p : Prefix (headAt 650 (210+i)) 650 (210+i) := ⟨by omega,by decide,rfl⟩
  obtain ⟨x,C,D,W,E,c,s⟩ := stop_exists p (by decide : 0 < 2)
  have result := parity650 p c.toChoice s (by decide : 41 ≤ 210)
    (by decide) (by omega) read len (by omega) check
  change (i+h.val)%2=1 at same
  have odd : C%2=1 := by omega
  refine ⟨⟨C,D,W,x,c,odd⟩,?_⟩
  rintro ⟨_,_,_,_,other,bad⟩
  have := (c.toChoice.unique other.toChoice).1
  omega

theorem six_sharp :
    (∀ n ≥ 41, ∀ r < 2, ∃ i < 6, Occurs (n+i) r) ∧
    (∀ i < 5, Occurs (210+i) 1 ∧ ¬Occurs (210+i) 0) :=
  ⟨fun _ old _ bit => both_six old bit,fun _ lt => five_same lt⟩

end Stripes.BorrowTime
