import Twice

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def RectangleLaw : Prop :=
allN (fun x => allN (fun y => allN (fun c => allN (fun d => implies (leN (addN x y) (addN c d))
  (implies (leN x c) (implies (leN x d) (leN (times x y) (times c d))))))))

def CrownLaw : Prop :=
allN (fun x => allN (fun y => allN (fun c => allN (fun k => implies (leN (addN x y) (addN c c))
  (implies (leN two k) (implies (leN k three) (implies (ltN k c)
    (neN (addN (times x y) k) (times c c)))))))))

def HiddenLaw : Prop :=
allN (fun m => allN (fun d => allN (fun k => allN (fun x => allRows (fun t => implies (ltN zero m) (implies (eqN (high t) (Span d zero))
  (implies (leN two k) (implies (leN k three) (implies (ltN k d)
    (implies (has x (Sheet lit (times m two) t))
      (neN (addN x (times (times m two) k)) (Crown (times m two) d zero))))))))))))

def ShorterLaw : Prop :=
allN (fun m => allN (fun c => allN (fun b => allN (fun x => implies (leN three c)
 (implies (ltN b (Span c zero)) (implies (has x (Strip lit m b))
    (leN x (times m (times c (minus c one))))))))))

theorem rectangle_law : RectangleLaw := by
  intro x y c d h p q
  change x+y≤c+d at h
  change x≤c at p
  change x≤d at q
  change x*y≤c*d
  have a := Nat.mul_le_mul_left x h
  have b := Nat.mul_le_mul_left (c-x) q
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm x c] at a
  rw [Nat.sub_mul,Nat.sub_mul] at b
  have e := Nat.mul_le_mul_right d p
  omega

theorem staircase {x y c : Nat} (h : x+y<2*c) :
    x*y≤c*(c-1) := by
  rcases (show x≤c-1 ∨ y≤c-1 by omega) with p|p
  · exact rectangle_law _ _ _ _ (show x+y≤c+(c-1) by omega) (by change x≤c;omega) p
  · rw [Nat.mul_comm x y]
    exact rectangle_law _ _ _ _ (show y+x≤c+(c-1) by omega) (by change y≤c;omega) p

theorem lower_edge {x y c : Nat} (h : x+y≤c+c) (lo : x+2≤c) :
    x*y+4≤c*c := by
  have e : x*y≤(c-2)*(c+2) := rectangle_law _ _ _ _
    (show x+y≤(c-2)+(c+2) by omega) (by change x≤c-2;omega) (by change x≤c+2;omega)
  rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm 2 c] at e
  have f := Nat.mul_le_mul_left c (show 2≤c by omega)
  have g := Nat.mul_le_mul_right c (show 2≤c by omega)
  rw [Nat.mul_comm 2 c] at g
  have w : 4 ≤ c*c := Nat.mul_le_mul (show 2≤c by omega) (show 2≤c by omega)
  omega

theorem crown_law : CrownLaw := by
  intro x y c k h lo hi hc e
  change x+y≤c+c at h
  change 2≤k at lo
  change k≤3 at hi
  change k<c at hc
  change x*y+k=c*c at e
  by_cases short : x+y<2*c
  · have u := staircase short
    rw [Nat.mul_sub,Nat.mul_one] at u
    have q := Nat.mul_le_mul_left c (show 1≤c by omega)
    rw [Nat.mul_one] at q
    omega
  by_cases l : x+2≤c
  · have := lower_edge h l
    omega
  by_cases g : y+2≤c
  · have p := lower_edge (show y+x≤c+c by omega) g
    rw [Nat.mul_comm y x] at p
    omega
  rcases (show x=c ∧ y=c ∨ x=c-1 ∧ y=c+1 ∨ x=c+1 ∧ y=c-1 by omega) with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at e;omega
  · rw [a,b,Nat.sub_mul,Nat.mul_succ,Nat.one_mul] at e;omega
  · rw [a,b,Nat.mul_comm (c+1),Nat.sub_mul,Nat.mul_succ,Nat.one_mul] at e;omega

theorem hidden_law : HiddenLaw := by
  intro m d k x t hm h lo hi hc mem e
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp (show x∈t.flatMap (Strip true (m*2)) from mem)
  obtain ⟨i,at',v⟩ := (value_law _ _ _).mp hx
  have u := (maximum _ _).mp (Nat.le_refl _) a ha
  change i<a at at'
  change high t=d+(d+0)-1 at h
  change k<d at hc
  change 2≤k at lo
  have bound : i+1+(a-i)≤d+d := by omega
  have mp : 0<m*2 := Nat.mul_pos hm (by decide)
  change x+(m*2)*k=(m*2)*(d*(d+0)) at e
  change x=(m*2)*((i+1)*(a-i)) at v
  rw [v,←Nat.mul_add,Nat.add_zero d] at e
  exact crown_law (i+1) (a-i) d k bound lo hi hc (Nat.eq_of_mul_eq_mul_left mp e)

theorem shorter_law : ShorterLaw := by
  intro m c b x hc hb mem
  obtain ⟨i,ok,e⟩ := (value_law _ _ _).mp mem
  change i<b at ok
  change b<c+(c+0)-1 at hb
  change 3≤c at hc
  change x≤m*(c*(c-1))
  change x=m*((i+1)*(b-i)) at e
  rw [e]
  exact Nat.mul_le_mul_left m (staircase (by omega))

end BeforeMail
