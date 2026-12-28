import SharedEnds
import SumTools

namespace Slips.Reach

def active (p q : Nat) (f : Word) (y : Nat) :=
  decide (y<p ∧ 0<(keep q f y).length)
def near (p q : Nat) (f : Word) (d i y : Nat) :=
  (List.range (p*q)).any fun x => decide (f x=y ∧ i<x/q+d ∧ x/q<i+d)
def covered (p q s : Nat) (f : Word) (d i : Nat) :=
  (List.range s).any fun y => !active p q f y && near p q f d i y
def away (p q s : Nat) (f : Word) (d i : Nat) := !covered p q s f d i
def old (p q s : Nat) (f : Word) (d i : Nat) := active p q f i && away p q s f d i
def kept (p q s : Nat) (f : Word) := weight s (active p q f)
def left (p q s : Nat) (f : Word) (d : Nat) := weight p (away p q s f d)

variable {p q s n d i x y z r : Nat} {f g : Word}

theorem active_iff :
    active p q f y=true ↔ y<p ∧ ∃ t,t<q ∧ f (y*q+t)=y := by
  simp only [active,decide_eq_true_eq,List.length_pos_iff_exists_mem,member]

theorem near_iff :
    near p q f d i y=true ↔ ∃ x,x<p*q ∧ f x=y ∧ i<x/q+d ∧ x/q<i+d := by
  simp only [near,List.any_eq_true,List.mem_range,decide_eq_true_eq]

theorem distant :
    away p q s f d i=true ↔
      ∀ x,x<p*q → f x<s → i<x/q+d → x/q<i+d → active p q f (f x)=true := by
  unfold away covered
  rw [Bool.not_eq_true',←Bool.not_eq_true,List.any_eq_true]
  constructor
  · intro N x X F A B
    cases E : active p q f (f x) with
    | true => rfl
    | false =>
      apply False.elim
      apply N
      exact ⟨f x,List.mem_range.mpr F,by rw [E];exact near_iff.mpr ⟨x,X,rfl,A,B⟩⟩
  · rintro H ⟨y,I,E⟩
    rw [Bool.and_eq_true,Bool.not_eq_true',near_iff] at E
    obtain ⟨F,x,X,rfl,A,B⟩ := E
    exact Bool.noConfusion (F.symm.trans (H _ X (List.mem_range.mp I) A B))

theorem neighbor (Q : 0<q) (A : early n q f) (X : x<n) (Z : z<n) (E : f x=f z) :
    x/q≤z/q+1 := by
  have C : x<z+q := by
    by_cases D : z<x
    · exact (early_iff _ _ _).mp A _ _ Z X D E.symm
    omega
  have M := Nat.div_le_div_right (c:=q) (show x≤z+q by omega)
  rwa [Nat.add_div_right _ Q] at M

theorem price (d y : Nat) (Q : 0<q) (A : early (p*q) q f) :
    weight p (fun i => near p q f d i y) ≤ 2*d := by
  by_cases D : d=0
  · have H : (fun i => near p q f d i y) = (fun _ => false) := by
      funext i
      cases E : near p q f d i y with
      | false => rfl
      | true => obtain ⟨x,X,U,L,M⟩ := near_iff.mp E; omega
    rw [H]
    exact Nat.le_of_eq (by simp [weight,tick,constant,D])
  apply window_price _ (fun i => i%(2*d))
  · exact fun _ _ _ => Nat.mod_lt _ (by omega)
  intro i j _ _ I J M
  obtain ⟨a,X,U,T,K⟩ := near_iff.mp I
  obtain ⟨b,Z,V,L,F⟩ := near_iff.mp J
  have H := neighbor Q A X Z (U.trans V.symm)
  have G := neighbor Q A Z X (V.trans U.symm)
  rcases Nat.lt_trichotomy i j with W|W|W
  · have := far (q:=2*d) W M;omega
  · exact W
  · have := far (q:=2*d) W M.symm;omega

theorem active_bound (p q s : Nat) (f : Word) (d : Nat) :
    weight s (old p q s f d) ≤ left p q s f d := by
  unfold left
  rw [hit,hit]
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist List.nodup_range)
  intro i I
  rw [List.mem_filter,old,Bool.and_eq_true] at I
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (active_iff.mp I.2.1).1,I.2.2⟩

theorem inactive (p q s : Nat) (f : Word) :
    weight s (fun y => !active p q f y) + kept p q s f = s := by
  unfold kept weight
  rw [←add]
  refine Eq.trans (b:=sum s (fun _ => 1)) (equal ?_) (by rw [constant,Nat.mul_one])
  intro y _
  dsimp only
  cases active p q f y <;> rfl

theorem coverage (s d : Nat) (Q : 0<q) (A : early (p*q) q f) :
    p ≤ left p q s f d + 2*d*(s-kept p q s f) := by
  let cell (i y) := tick (!active p q f y && near p q f d i y)
  have C : p≤left p q s f d + sum p (fun i => sum s (cell i)) := by
    unfold left weight
    rw [←add]
    refine Nat.le_trans (m:=sum p (fun _ => 1)) (by simp [constant]) (raise ?_)
    intro i _
    dsimp only [away]
    cases E : covered p q s f d i with
    | false => exact Nat.le_add_right 1 _
    | true =>
      obtain ⟨y,Y,H⟩ := List.any_eq_true.mp E
      rw [show tick (!true)=0 by rfl,Nat.zero_add]
      exact one_here (h:=fun y => !active p q f y && near p q f d i y) (List.mem_range.mp Y) H
  rw [change_order p s cell] at C
  apply Nat.le_trans C
  apply Nat.add_le_add_left
  have H := inactive p q s f
  rw [show s-kept p q s f=weight s (fun y => !active p q f y) by omega]
  unfold weight
  rw [←scale]
  apply raise
  intro y _
  unfold cell
  dsimp only
  cases active p q f y with
  | true => simp [tick,constant]
  | false =>
    have J := price d y Q A
    simpa [weight,tick] using J

theorem advance (Q : 0<q) (A : early (p*q) q f) (B : small (p*q) s f)
    (X : x<p*q) (H : away p q s f (d+1) (x/q)=true) : old p q s f d (f x)=true := by
  have P := distant.mp H
  have T := P x X (B _ X) (by omega) (by omega)
  unfold old
  rw [Bool.and_eq_true]
  refine ⟨T,distant.mpr ?_⟩
  obtain ⟨I,t,U,M⟩ := active_iff.mp T
  have R := neighbor Q A (inside I U) X M
  have J := neighbor Q A X (inside I U) M.symm
  have N : (f x*q+t)/q=f x := by
    rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ Q,Nat.div_eq_of_lt U,Nat.zero_add]
  rw [N] at R J
  intro z Z F G K
  exact P z Z F (by omega) (by omega)

def bill (p q s : Nat) (f : Word) (d : Nat) :=
  weight (p*q) (fun x => away p q s f d (x/q) && moved q f x)

theorem flow (d : Nat) (Q : 0<q) (W : works (p*q) q s r f g) :
    q*left p q s f d + bill p q s f (d+1) ≤ bill p q s f d + r*weight s (old p q s f d) := by
  obtain ⟨F,G,A,C⟩ := W
  have R : weight (p*q) (fun x => away p q s f d (x/q)) = q*left p q s f d := by
    unfold left weight
    rw [blocks,←scale]
    apply equal
    intro i _
    refine Eq.trans (b:=sum q (fun _ => tick (away p q s f d i))) (equal ?_) (constant _ _)
    intro t T
    dsimp only
    rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ Q,Nat.div_eq_of_lt T,Nat.zero_add]
  rw [←R]
  have B := capacity (old p q s f d) F G C
  refine Nat.le_trans ?_ (Nat.add_le_add_left B (bill p q s f d))
  unfold bill weight
  rw [←add,←add]
  apply raise
  intro x X
  dsimp only
  cases E : moved q f x with
  | true =>
    rw [Bool.and_true,Bool.and_true]
    apply Nat.add_le_add_left
    cases H : away p q s f (d+1) (x/q) with
    | false => exact Nat.zero_le _
    | true =>
      rw [advance Q A F X H]; exact Nat.le_refl _
  | false =>
    have T : f x=x/q := by simpa [moved] using E
    have V : active p q f (f x)=true := by
      apply active_iff.mpr
      rw [T]
      refine ⟨(Nat.div_lt_iff_lt_mul Q).mpr X,x%q,Nat.mod_lt _ Q,?_⟩
      rw [Nat.add_comm,Nat.mul_comm,Nat.mod_add_div,T]
    rw [T] at V
    simp [old,V,T,tick]

theorem initial (p q s : Nat) (f : Word) (Q : 0<q) :
    left p q s f 0=p ∧ bill p q s f 0=cost p q f ∧ weight s (old p q s f 0)=kept p q s f := by
  have R (i) : away p q s f 0 i=true := by
    apply distant.mpr
    intro x _ _ _ _
    omega
  rw [←change_count _ _ _ Q]
  simp [left,bill,old,kept,weight,R,tick,constant]

def floor (p q s r : Nat) (f : Word) (d : Nat) := (q-r)*(p-2*d*(s-kept p q s f))

theorem paid_again (d : Nat) (Q : 0<q) (R : r≤q) (W : works (p*q) q s r f g) :
    floor p q s r f d + bill p q s f (d+1) ≤ bill p q s f d := by
  have B := flow d Q W
  have H := Nat.mul_le_mul_left r (active_bound p q s f d)
  have L := coverage s d Q W.2.2.1
  have F := Nat.mul_le_mul_left (q-r)
    (show p-2*d*(s-kept p q s f) ≤ left p q s f d by omega)
  unfold floor
  rw [Nat.sub_mul q r (left p q s f d)] at F
  have := Nat.mul_le_mul_right (left p q s f d) R
  omega

def target (s : Nat) :=
  17+(17-2*(s-17))+(17-4*(s-17))+(17-6*(s-17))+(17-8*(s-17))

theorem minimum (W : works 289 17 s 16 f g) : target s≤cost 17 17 f := by
  have M := ((together 289 17 s 16 (by decide)).mp ⟨_,_,W⟩).2
  have F := flow (p:=17) (q:=17) 0 (by decide) W
  obtain ⟨L,C,B⟩ := initial 17 17 s f (by decide)
  have H := active_bound 17 17 s f 0
  rw [B,L] at H
  rw [L,C,B] at F
  have K (d) := paid_again (p:=17) (q:=17) (r:=16) d (by decide) (by decide) W
  have G := K 1
  have J := K 2
  have Y := K 3
  have X := K 4
  simp only [Nat.reduceAdd] at F G J Y X
  unfold floor at G J Y X
  unfold target
  by_cases E : kept 17 17 s f=17
  · rw [E] at F G J Y X
    omega
  by_cases V : kept 17 17 s f=16
  · rw [V] at F G J
    omega
  omega

end Slips.Reach
