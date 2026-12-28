import Shadow

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Second : Nat → Row → Row :=
fun m r => Sheet lit m r

def CopyAt : Nat → Nat → Row → Nat :=
fun n m r => hits (Second m r) (times m n)

def Tier : Nat → Nat → Nat → Nat :=
fun m c k => times m (times (minus c k) (successor (addN c k)))

def TierLaw : Prop :=
allN (fun m => allN (fun c => allN (fun k => implies (ltN k c)
  (both (has (Tier m c k) (Strip lit m (addN c c)))
    (eqN (addN (Tier m c k) (times m (times k (successor k)))) (Crown m c one))))))

def MinimumLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => allN (fun a => implies (Close m r (times m two) t) (implies (has a r) (leN four a))))))

def WindowLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => allN (fun c => implies (Close m r (times m two) t)
  (implies (eqN (high r) (addN c c)) (implies (leN two c)
    (both (eqN (high (Second m r)) (Crown m c one))
      (allN (fun k => implies (ltN k c) (has (Tier m c k) (Second (times m two) t)))))))))))

def CeilingLaw : Prop :=
allN (fun m => allRows (fun r => implies (RangeOK lit m r) (implies (leN (high r) three)
  (eqN (CopyAt three m r) (times two (CopyAt four m r))))))

def FourLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Close m r (times m two) t)
   (implies (eqN (high r) four) (deny (leN (high t) three))))))

theorem upper_mem {x : Nat} {t : Row} (h : x∈t) : x≤high t :=
  (maximum t _).mp (Nat.le_refl _) _ h

theorem top_mem {m r} (ok : Tallied m r) : high r ∈ r :=
  largest (Nat.lt_of_lt_of_le (by decide : 0<3) ok.2)

theorem attends {m r} (ok : Tallied m r) : Admits m r (Second m r) :=
  ⟨ok.1,Nat.lt_of_lt_of_le (by decide : 0<3) ok.2,List.Perm.refl _⟩

theorem tier_law : TierLaw := by
  intro m c k h
  change k<c at h
  constructor
  · apply (value_law _ _ _).mpr
    refine ⟨c-k-1,show c-k-1<c+c by omega,?_⟩
    change m*((c-k)*(c+k+1))=m*((c-k-1+1)*(c+c-(c-k-1)))
    rw [show c-k-1+1=c-k by omega,show c+c-(c-k-1)=c+k+1 by omega]
  · change m*((c-k)*(c+k+1))+m*(k*(k+1))=m*(c*(c+1))
    rw [←Nat.mul_add]
    apply congrArg (fun v => m*v)
    have step := Nat.mul_le_mul_right (c+k+1) (Nat.le_of_lt h)
    rw [Nat.sub_mul,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
        Nat.mul_add,Nat.mul_add,Nat.mul_comm k c]
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_add,Nat.mul_add,Nat.mul_comm k c] at step
    rw [Nat.mul_succ c c]
    omega

theorem minimum_law : MinimumLaw := by
  intro m r t a h mem
  have hm : 0<m := h.1.1.1
  have p := (carry_law m r t a h mem).2 (m*a) (foot_law true m a (h.1.1.2 _ mem).1)
  obtain ⟨b,hb,x⟩ := List.mem_flatMap.mp (show m*a∈t.flatMap (Strip true (m*2)) from p)
  have le : m*2*b≤m*a := least_law true (m*2) b _ (h.2.1.1.2 _ hb) x
  rw [Nat.mul_assoc] at le
  have k := Nat.le_of_mul_le_mul_left le hm
  have lo : 2≤b := (h.2.1.1.2 _ hb).1
  change 4≤a
  omega

theorem window_law : WindowLaw := by
  intro m r t c h e hc
  have p : high r=Span c 1 := by
    change high r=c+c at e
    unfold Span addN minus one
    omega
  have f : c+c∈r := Eq.mp (congrArg (fun x => x∈r) (show high r=c+c from e)) (top_mem h.1)
  exact ⟨(peak_law m _ _ c 1 (attends h.1) hc (Nat.le_refl _) p).1.1,
    fun k hk => (carry_law _ _ _ _ h f).2 _ (tier_law _ _ k hk).1⟩

theorem ceiling_law : CeilingLaw := by
  intro m r f h
  have hm : 0<m := f.1
  have l : m*2≠m*3 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have u : m*2≠m*4 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have b : m*3≠m*4 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have le := (maximum r 3).mp h
  clear h
  change hits (Sheet true m r) (m*3)=2*hits (Sheet true m r) (m*4)
  induction r with
  | nil => rfl
  | cons a t ih =>
    have lo : 2≤a := (f.2 _ List.mem_cons_self).1
    have hi := le a List.mem_cons_self
    have p := ih ⟨f.1,fun x hx => f.2 x (List.mem_cons_of_mem a hx)⟩
      (fun x hx => le x (List.mem_cons_of_mem a hx))
    have step : hits (Strip true m a) (m*3)=2*hits (Strip true m a) (m*4) := by
      rcases (show a=2 ∨ a=3 by omega) with rfl|rfl
      · rw [show Strip true m 2=[m*2,m*2] by rfl];simp [hits,l,u]
      · rw [show Strip true m 3=[m*3,m*4,m*3] by rfl];simp [hits,b,Ne.symm b]
    rw [show Sheet true m (a::t)=Strip true m a++Sheet true m t by rfl]
    unfold hits at p step ⊢
    rw [List.count_append,List.count_append]
    omega

theorem all_four (m : Nat) (r : Row) (h : ∀ a∈r,a=4) : 2*r.length ≤ CopyAt 6 m r := by
  change 2*r.length ≤ hits (Sheet true m r) (m*6)
  induction r with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have b := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have p : 2≤hits (Strip true m a) (m*6) := by
      rw [h a List.mem_cons_self,show Strip true m 4=[m*4,m*6,m*6,m*4] by rfl]
      simp only [hits,List.count_cons,beq_self_eq_true,ite_true,List.count_nil]
      omega
    rw [show Sheet true m (a::t)=Strip true m a++Sheet true m t by rfl,List.length_cons]
    unfold hits at b p ⊢
    rw [List.count_append]
    omega

theorem four_law : FourLaw := by
  intro m r t h hr ht
  have hm : 0<m := h.1.1.1
  have top : high (Sheet true m r)=m*6 :=
    (window_law m r t 2 h hr (Nat.le_refl _)).1
  have ne : hits (Sheet true m r) (m*8)=0 :=
    never (fun z => Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (by decide : 6<8) hm)
      (Nat.le_trans (upper_mem z) (Nat.le_of_eq top)))
  have many : 2*r.length≤hits (Sheet true m r) (m*6) := by
    apply all_four
    intro a ha
    exact Nat.le_antisymm (Nat.le_trans (upper_mem ha) (Nat.le_of_eq hr)) (minimum_law _ _ _ _ h ha)
  have l : 3≤r.length := h.1.2
  have e : hits (Sheet true (m*2) t) ((m*2)*3)=2*hits (Sheet true (m*2) t) ((m*2)*4) :=
    ceiling_law _ _ h.2.1.1 ht
  rw [Nat.mul_assoc,Nat.mul_assoc m 2 4] at e
  have k : hits (Sheet true m r) (m*6)≤hits (Sheet true (m*2) t) (m*6)+1 :=
    visit_law _ _ _ _ h.2.2
  have j : hits (Sheet true (m*2) t) (m*8)≤hits (Sheet true m r) (m*8)+1 :=
    visit_law _ _ _ _ (reverse_law _ _ _ h.2.2)
  rw [show 2*3=6 from rfl,show 2*4=8 from rfl] at e
  omega

end BeforeMail
