import Alias

/- Witness every maximal tie with repeated blocks. Each block has
   a changes followed by b-a holds. The root is the first change. -/
namespace RepeatWord
open Finset Selection RingJob Origin Slice Alias
variable {h : ℕ} [NeZero h] {q b a f : ℕ}

def word (h b a : ℕ) : Word h := fun i => decide (i.val % b < a)

theorem valid (db : h=q*b) (p : 0<q) (l : 0<a) (u : a<b) :
    marked (word h b a) := by
  have v : b≤h := db.symm ▸ Nat.le_mul_of_pos_left b p
  refine ⟨?_,⟨a,by omega⟩,?_⟩
  · simp [word,l]
  simp [word,Nat.mod_eq_of_lt u]

omit [NeZero h] in
theorem size (db : h=q*b) (u : a<b) : changes (word h b a)=q*a := by
  have pos : 0<b := by omega
  let address := fun x : Fin q × Fin a => b*x.1.val+x.2.val
  have bound : ∀ x, address x<h := by
    intro x
    have v := Nat.mul_le_mul_left b (show x.1.val+1 ≤ q from x.1.isLt)
    rw [Nat.mul_succ,Nat.mul_comm b q] at v
    unfold address
    omega
  let posOf := fun x => (⟨address x,bound x⟩ : Fin h)
  have rem : ∀ x, (posOf x).val % b = x.2.val := by
    intro x
    exact (Nat.mul_add_mod b _ _).trans (Nat.mod_eq_of_lt (by omega))
  have div : ∀ x, (posOf x).val / b = x.1.val := by
    intro x
    change (b*x.1.val+x.2.val)/b = _
    rw [Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have eq : (univ : Finset (Fin q × Fin a)).card = (lit (word h b a)).card := by
    apply card_bij (fun x _ => posOf x)
    · intro x _
      rw [Slice.member,word,decide_eq_true_eq,rem]
      exact x.2.isLt
    · intro x _ y _ e
      have v := congrArg (fun p : Fin h => p.val%b) e
      have w := congrArg (fun p : Fin h => p.val/b) e
      rw [rem,rem] at v
      rw [div,div] at w
      exact Prod.ext (Fin.ext w) (Fin.ext v)
    intro z p
    rw [Slice.member,word,decide_eq_true_eq] at p
    have l : z.val/b<q := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [← db];exact z.isLt)
    refine ⟨(⟨z.val/b,l⟩,⟨z.val%b,p⟩),mem_univ _,Fin.ext ?_⟩
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div _ _)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at eq
  exact eq.symm

omit [NeZero h] in
theorem copies (db : h=q*b) (pos : 0<b) (a : ℕ) :
    q ≤ (sym (word h b a)).card := by
  have d : b∣h := ⟨q,db.trans (Nat.mul_comm _ _)⟩
  let s : Fin q → Fin h := fun j =>
    ⟨b*j.val,by rw [db,Nat.mul_comm q b];exact Nat.mul_lt_mul_of_pos_left j.isLt pos⟩
  have v : univ.image s ⊆ sym (word h b a) := by
    apply image_subset_iff.mpr
    intro i _
    apply fixes.mpr
    funext j
    simp only [word,move,Fin.val_add,Nat.mod_mod_of_dvd _ d,s,Nat.mul_add_mod]
  have inj : Function.Injective s := by
    intro i j e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left pos (congrArg Fin.val e))
  have g := card_le_card v
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at g

theorem worst (l : 0<f) (u : f<h) :
    ∃ w : Word h, domain f w ∧ (sym w).card=Nat.gcd h f := by
  let g := Nat.gcd h f
  have gp : 0<g := Nat.gcd_pos_of_pos_left f (by omega)
  have x : g*(h/g)=h := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have y : g*(f/g)=f := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have a : 0<f/g := Nat.div_pos (Nat.le_of_dvd l (Nat.gcd_dvd_right h f)) gp
  have b : f/g<h/g := Nat.lt_of_mul_lt_mul_left (by rwa [x,y])
  let w := word h (h/g) (f/g)
  have eq : changes w=f := (size x.symm b).trans y
  refine ⟨w,⟨valid x.symm gp a b,eq⟩,?_⟩
  have v := bounded w
  rw [eq] at v
  exact Nat.le_antisymm (Nat.le_of_dvd gp v) (copies x.symm (by omega) _)

theorem all_iff (l : 0<f) (u : f<h) :
    (∀ w : Word h, domain f w → free w) ↔ h.Coprime f := by
  constructor
  · intro all
    obtain ⟨w,p,e⟩ := worst l u
    exact Nat.coprime_iff_gcd_eq_one.mpr (e.symm.trans ((free_iff w).mp (all w p)))
  intro g w p
  apply (free_iff w).mpr
  have v := bounded w
  rw [p.2,g.gcd_eq_one] at v
  exact Nat.eq_one_of_dvd_one v

theorem formula (l : 0<f) (u : f<h) (m : ℕ) :
    fits h f m ↔ h.Coprime f ∧ h-(h-1)/f ≤ m := by
  rw [ShortCode.exact_price l u,all_iff l u]
  rfl

end RepeatWord
