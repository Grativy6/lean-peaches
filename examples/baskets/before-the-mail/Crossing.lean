import TwoStamps

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Little : Row :=
push two (push two (push five (blank)))

def Large : Row :=
push two (push three (push five (blank)))

def Fifteen : Row :=
Side lit blank Little

def Seventeen : Row :=
Side lit blank Large

def Door : Row :=
push two (push two (push two (push three (push five (push five (push (times two four) (push (times two four) (push (times three three) (blank)))))))))

def OfficesLaw : Prop :=
both (Explains blank Little blank Fifteen)
  (both (Explains blank Large blank Seventeen)
    (both (eqN (Drawers blank Little) (times three five))
      (eqN (Drawers blank Large) seventeen)))

def MistakeLaw : Prop :=
both (deny (ExactMail blank Fifteen blank Seventeen))
  (both (Sends Slips one blank Fifteen blank Door lit)
    (both (Sends Fives two blank Seventeen blank Door lit)
          (Sends Fives two blank Fifteen blank Door lit)))

def CollisionLaw : Prop :=
deny (Guard Slips Fives)

def HoldLaw : Prop :=
allRows (fun u => allRows (fun v => implies (Possible u v)
  (deny (Sends Fives one u v blank Door lit))))

def FileLaw : Prop :=
allRows (fun u => allRows (fun v => implies (Possible u v)
  (implies (Sends Slips one u v blank Door lit) (ExactMail u v blank Fifteen))))

def StableLaw : Prop :=
both (Tagged Slips Fives two blank Seventeen blank Door lit lit)
 (Tagged Slips Fives one blank Fifteen blank Door lit off)

theorem offices_law : OfficesLaw := by
  have a : Valid blank Little := by
    simp [Valid,blank,Little,push,two,three,five,both,allN,implies,has,leN,total,eqB,oddN,lit]
  have b : Valid blank Large := by
    simp [Valid,blank,Large,push,two,three,five,both,allN,implies,has,leN,total,eqB,oddN,lit]
  exact ⟨infer a,infer b,rfl,rfl⟩

theorem mistake_law : MistakeLaw := by
  have ne : ¬ ExactMail blank Fifteen blank Seventeen :=
    fun g => (by decide : Fifteen.length ≠ Seventeen.length) (List.Perm.length_eq g.2)
  have l : Trip 1 blank Fifteen blank Door :=
    ⟨0,1,Nat.le_refl _,same_law _ _ _ (List.Perm.refl _),
      [3],[2],Nat.le_refl _,Nat.le_refl _,by apply (equality_law _ _).mp;rfl⟩
  have k : Trip 2 blank Seventeen blank Door :=
    ⟨0,2,Nat.le_refl _,same_law _ _ _ (List.Perm.refl _),
      [2],[3,4],show 1≤2 by decide,Nat.le_refl _,by apply (equality_law _ _).mp;rfl⟩
  exact ⟨ne,⟨l,Or.inl rfl⟩,⟨k,Or.inl rfl⟩,
    ⟨trip_law _ _ _ _ _ _ (show 1≤2 by decide) l,Or.inr ⟨1,rfl,l⟩⟩⟩

theorem collision_law : CollisionLaw := by
  intro h
  obtain ⟨a,b,_⟩ := offices_law
  obtain ⟨ne,p,q,_⟩ := mistake_law
  exact ne (h _ _ _ _ _ _ _ ⟨_,_,a⟩ ⟨_,_,b⟩ (Or.inl p) (Or.inr q))

theorem hold_law : HoldLaw := by
  intro u v h x
  obtain ⟨a,b,_⟩ := offices_law
  obtain ⟨ne,_,p,q⟩ := mistake_law
  obtain ⟨r,s⟩ := five_law _ _ _ _ _ _ _ h ⟨_,_,a⟩ x q
  obtain ⟨l,k⟩ := five_law _ _ _ _ _ _ _ h ⟨_,_,b⟩ x p
  exact ne ⟨List.Perm.trans (List.Perm.symm r) l,List.Perm.trans (List.Perm.symm s) k⟩

theorem file_law : FileLaw := by
  intro u v h x
  have p := mistake_law.2.1
  exact slip_law _ _ _ _ _ _ _ h ⟨_,_,offices_law.1⟩ x
    ⟨trip_law _ _ _ _ _ _ (show 1≤2 by decide) p.1,Or.inl rfl⟩

theorem stable_law : StableLaw :=
  ⟨Or.inl ⟨mistake_law.2.2.1.1,Or.inl rfl⟩,Or.inl ⟨mistake_law.2.1.1,Or.inl rfl⟩⟩

end BeforeMail
