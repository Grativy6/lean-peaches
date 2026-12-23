import Coordinates
namespace Window.Address

variable {m a t L : ℕ}

theorem divide_iff (n r : ℕ) :
    n%2^(a+L)=r%2^(a+L) ↔
    n%2^a=r%2^a ∧ n/2^a%2^L=r/2^a%2^L := by
  rw [pow_add]
  constructor
  · intro e
    exact ⟨by rw [←Nat.mod_mul_right_mod n _ (2^L),e,Nat.mod_mul_right_mod],
      by rw [←Nat.mod_mul_right_div_self,e,Nat.mod_mul_right_div_self]⟩
  · rintro ⟨low,up⟩
    have p := Nat.mod_add_div (n%(2^a*2^L)) (2^a)
    have q := Nat.mod_add_div (r%(2^a*2^L)) (2^a)
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,up,low] at p
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at q
    exact p.symm.trans q

theorem together (h : Resolves m a t) (L n r : ℕ) :
    n%2^(a+L)=r%2^(a+L) ↔
    n%2^a=r%2^a ∧ seen m t L n=seen m t L r := by
  rw [divide_iff,and_congr_right_iff]
  intro same
  have e := h (n%2^a) (Nat.mod_lt _ (Nat.two_pow_pos _)) (n/2^a) (r/2^a) L
  rw [branch,branch,Nat.mod_add_div,same,Nat.mod_add_div] at e
  exact e.symm

theorem periodic (h : Resolves m a t) (L n : ℕ) :
    seen m t L (n%2^(a+L))=seen m t L n :=
  ((together h L _ _).mp (Nat.mod_mod _ _)).2

def code (m a t L : ℕ) (n : Fin (2^(a+L))) : Fin (2^a) × Fin (2^L) :=
  (⟨n.val%2^a,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,⟨seen m t L n.val,below _ _⟩)

theorem bijective (h : Resolves m a t) (L : ℕ) :
    Function.Bijective (code m a t L) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [pow_add]⟩
  intro n r e
  have q := (together h L n.val r.val).mpr
    ⟨congrArg (fun u => u.1.val) e,congrArg (fun u => u.2.val) e⟩
  rw [Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt r.isLt] at q
  exact Fin.ext q

theorem original (h : Resolves m a t) (b w : ℕ) (lo : b<2^a) (hi : w<2^L) :
    ∃! n, n<2^(a+L) ∧ n%2^a=b ∧ seen m t L n=w := by
  obtain ⟨n,e⟩ := (bijective h L).surjective (⟨b,lo⟩,⟨w,hi⟩)
  have first : n.val%2^a=b := congrArg (fun u => u.1.val) e
  have second : seen m t L n.val=w := congrArg (fun u => u.2.val) e
  refine ⟨n.val,⟨n.isLt,first,second⟩,?_⟩
  rintro y ⟨yl,z,r⟩
  have c := (together h L y n.val).mpr ⟨z.trans first.symm,r.trans second.symm⟩
  rwa [Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt yl] at c

-- Even an auxiliary report using the full row must pay this price.
def Adequate (m a t L b : ℕ) :=
  ∃ send : ℕ → Fin (2^b), ∃ read : ℕ → Fin (2^b) → ℕ,
    ∀ n, read (seen m t L n) (send n)=n%2^(a+L)

theorem required (b : ℕ) (h : Adequate m a t L b) : a≤b := by
  obtain ⟨send,read,ok⟩ := h
  let f (n : Fin (2^(a+L))) : Fin (2^b) × Fin (2^L) :=
    (send n.val,⟨seen m t L n.val,below _ _⟩)
  have inj : Function.Injective f := by
    intro n r eq
    have d := congrArg (fun u => read u.2.val u.1) eq
    change read (seen m t L n.val) (send n.val)=read (seen m t L r.val) (send r.val) at d
    rw [ok,ok,Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt r.isLt] at d
    exact Fin.ext d
  have size := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_fin,←pow_add] at size
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  omega

end Window.Address
