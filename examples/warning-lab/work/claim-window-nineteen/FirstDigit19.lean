import Bend19

namespace Window.Nineteen
open Window.Fold Window.PrimeBand Window.Turn Window.Growing Window.K

variable {b n d : ℕ}

set_option maxRecDepth 12000
set_option maxHeartbeats 4200000

theorem scaled (n b d : ℕ) :
    atRow count16 n ≡ left b [ZMOD (19:ℤ)^d] ↔ ways n 16 ≡ 2^b [MOD 19^d] := by
  have h : atRow count16 n ≡ left b [ZMOD (19:ℤ)^d] ↔
      (2^16*(16:ℕ).factorial)*ways n 16 ≡ (2^16*(16:ℕ).factorial)*2^b [MOD 19^d] := by
    rw [count_eq,left,Window.Turn.norm,←Int.natCast_modEq_iff]
    push_cast
    rfl
  rw [h]
  have cop : Nat.Coprime 19 (2^16*(16:ℕ).factorial) := by decide +kernel
  exact ⟨Nat.ModEq.cancel_left_of_coprime (cop.pow_left d).gcd_eq_one,fun e => e.mul_left _⟩

theorem represent : Attainable 16 (19^d) b ↔
    ∃ n, atRow count16 n ≡ left b [ZMOD (19:ℤ)^d] := by
  simp only [Attainable,scaled]

theorem cycle (b : ℕ) : left b ≡ left (b%18) [ZMOD 19] := by
  have h : 2^b ≡ 2^(b%18) [MOD 19] := same_cycle (by decide) (Nat.mod_modEq b _).symm
  have c := Int.natCast_modEq_iff.mpr h
  push_cast at c
  exact c.mul_left _

theorem table :
    (∀ i : Fin 19, atRow count16 i.val ≡ left 5 [ZMOD 19] → i.val=5) ∧
    (∀ i : Fin 17, atRow count16 i.val ≡ left i.val [ZMOD 19]) ∧
    (∀ i : Fin 17, i.val≠5 → turnOn count16 19 i.val=true) := by decide +kernel

theorem address (deep : 0<d) (special : b%18=5)
    (h : atRow count16 n ≡ left b [ZMOD (19:ℤ)^d]) : n%19=5 := by
  have v := cycle b
  rw [special] at v
  apply table.1 ⟨n%19,Nat.mod_lt _ (by decide)⟩
  exact (row_agrees _ (Nat.mod_modEq n 19)).trans
    ((h.of_dvd (dvd_pow_self _ deep.ne')).trans v)

theorem lift_regular (good : Responsive count16 19 n)
    (initial : atRow count16 n ≡ left b [ZMOD 19]) (d : ℕ) :
    ∃ x, Responsive count16 19 x ∧ atRow count16 x ≡ left b [ZMOD (19:ℤ)^(d+1)] := by
  induction d with
  | zero => exact ⟨n,good,by simpa using initial⟩
  | succ d ih =>
    obtain ⟨x,a,e⟩ := ih
    have small : 19∣19^(d+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
    obtain ⟨j,_,g⟩ := a.choose (by decide) small (v:=left b) (by push_cast;exact e)
    have u : x ≡ x+19^(d+1)*j [MOD 19] :=
      (show x+19^(d+1)*j ≡ x [MOD 19^(d+1)] from
        Nat.add_mul_mod_self_left _ _ _).symm.of_dvd small
    refine ⟨_,a.move u,?_⟩
    rw [pow_succ _ (d+1)]
    push_cast at g
    exact g

theorem ordinary (ok : b%18≠17) (non : b%18≠5) (d : ℕ) :
    Attainable 16 (19^d) b := by
  cases d with
  | zero => exact ⟨0,by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ d =>
    let i : Fin 17 := ⟨b%18,by omega⟩
    have g := switch_on (table.2.2 i non)
    have v := (table.2.1 i).trans (cycle b).symm
    obtain ⟨x,_,e⟩ := lift_regular g v d
    exact represent.mpr ⟨x,e⟩

theorem always_missing (deep : 0<d) (h : Attainable 16 (19^d) b) : b%18≠17 := by
  obtain ⟨n,e⟩ := h
  exact (rule19 _).mp ⟨n,e.of_dvd (dvd_pow_self _ deep.ne')⟩

end Window.Nineteen
