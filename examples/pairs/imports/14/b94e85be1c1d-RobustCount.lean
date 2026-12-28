import OneQuestion

namespace OneCount

def triple (e x a b c : ℕ) := picks e A x a ∧ picks e B x b ∧ picks e C x c
def allHere (e x : ℕ) := available e A x ∧ available e B x ∧ available e C x
def interior (e t : ℕ) :=
  2^e < nearEnd e t ∧ nearEnd e t < 2*2^e ∧ nearEnd e t % 8=1

theorem at_least {e t : ℕ} (he : 2 ≤ e) (h : t ≤ top e) :
    allHere e t ∧ wins e t 0 ↔ interior e t := by
  have u (i : Row) : available e i t ↔ nearEnd e t ≠ Seven.left (2^e) i := by
    have g : nearEnd e t ≤ 2*2^e := by unfold nearEnd top; omega
    rw [←none_lower g]
    unfold nearEnd
    by_cases l : t ≤ top e-t
    · rw [min_eq_left l]
    · rw [min_eq_right (by omega)]
      exact reflected_exists h i
  have a : Seven.left (2^e) A=1 := rfl
  have b : Seven.left (2^e) B=2^e := rfl
  have c : Seven.left (2^e) C=2*2^e := rfl
  rw [allHere,u,u,u,a,b,c,exact_price he h,interior]
  have := (zero_mod he).2
  omega

theorem price {e : ℕ} (he : 2 ≤ e) (r : ℕ) :
    (∃ t,t ≤ top e ∧ wins e t r) ↔ 2*r < e := by
  constructor
  · rintro ⟨t,h,g⟩
    rw [exact_price he h] at g
    omega
  · intro ok
    refine ⟨2*2^e,by unfold top;omega,(low he le_rfl r).mpr (.inl ⟨rfl,ok⟩)⟩

theorem prime_total {e t : ℕ} (he : 2 ≤ e) (h : t ≤ top e) (p : Nat.Prime t) (r : ℕ) :
    wins e t r ↔ (t = 2*2^e+1 ∧ 2*r < e) ∨
      (r=0 ∧ 2^e<t ∧ t<2*2^e ∧ t%8=1) := by
  have lo := (zero_mod he).2
  have parity : t=2 ∨ t%2=1 := p.eq_two_or_odd
  rw [exact_price he h]
  unfold nearEnd top
  omega

theorem unique {e t a b : ℕ} {i : Row} (u : picks e i t a) (v : picks e i t b) : a=b := by
  obtain ⟨s,sub,ms,rfl⟩ := u
  obtain ⟨w,inc,mw,rfl⟩ := v
  exact congrArg Finset.card (BinarySlices.only_source (inject e i) inc sub (ms.trans mw.symm))

theorem pivot {e : ℕ} (he : 2 ≤ e) :
    picks e A (2*2^e+1) (e+1) ∧ picks e B (2*2^e+1) 1 ∧
    ¬available e C (2*2^e+1) := by
  have lo := (zero_mod he).2
  have eq : top e-2*2^e=2*2^e+1 := by unfold top;omega
  have off : offset (2*2^e)=2*2^e := by
    have := (zero_mod he).1
    rw [offset,ite_eq_left (by omega : 2*2^e%4=0)]
  have a : pop (2*2^e)=1 := by rw [pop_even,pop_one]
  have b : pop (2*2^e-1)=e+1 := by rw [mul_comm,←pow_succ,pop_before]
  rw [←eq,upper_read le_rfl,upper_read le_rfl,←reflected_exists (by unfold top;omega),none_lower le_rfl]
  change (2*2^e ≠ 1 ∧ _ = e+2-pop (offset _)) ∧
    (2*2^e ≠ 2^e ∧ _ = e+2-pop (source (2^e) B (2*2^e))) ∧ ¬2*2^e ≠ 2*2^e
  have bb : source (2^e) B (2*2^e)=2*2^e-1 := by
    simp [source,B,show 2^e < 2*2^e by omega]
  rw [bb,off,a,b]
  omega

theorem first {e : ℕ} (he : 2 ≤ e) : triple e (2^e+1) e 1 2 := by
  have lo := (zero_mod he).2
  have h : 2^e+1 ≤ 2*2^e := by omega
  have ha : source (2^e) A (2^e+1) = 2^e-1 := by
    have := (zero_mod he).1
    change offset _ = _
    unfold offset
    split_ifs <;> omega
  have hb : source (2^e) B (2^e+1) = 2^e := by simp [source,B]
  have hc : source (2^e) C (2^e+1) = 2^e+1 := rfl
  have tail := single_tail (x:=2^e+1) (by have := (zero_mod he).1;omega)
  rw [triple,lower_read h,lower_read h,lower_read h,ha,hb,hc,pop_before,pop_one,tail]
  simp only [Nat.add_sub_cancel,pop_one]
  change (2^e+1 ≠ 1 ∧ True) ∧ (2^e+1 ≠ 2^e ∧ True) ∧ (2^e+1 ≠ 2*2^e ∧ True)
  simp only [and_true]
  omega
end OneCount
