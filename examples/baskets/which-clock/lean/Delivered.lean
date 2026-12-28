import BadValue
noncomputable section
namespace Delivered
open ClockAlgebra ClockRank Crossings ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents TileChoice AllFour Survival FourByThree OneFaded SpareWall ReservePrice ThreeBudgets BadValue
set_option maxHeartbeats 7000000
set_option maxRecDepth 8500

def Print (n : Nat) (p d : Q) (w : K) : Option Int → Prop
 | none => ¬ ∃ t, Hit p d w t
 | some i => ∃ t, Hit p d w t ∧ Seen i (2*10^n*t)

def Overlap (n : Nat) (u p d : Q) (w : K) :=
  Intersects (Print n u base) (Print n p d) w

def SamePacket (n a b : Nat) (x y : List K) (p q d : Q) :=
  ∃ i j k l : Nat, i+k≤a ∧ j+l≤b ∧
    SharedWord (Print n originX base) (Print n p d) x i j ∧
    SharedWord (Print n originY base) (Print n q d) y k l

def Protected (n a b : Nat) (x y : List K) :=
  ∀ p q d, Allowed p q d → SamePacket n a b x y p q d → Hyper p q d

def CanSend (n a b t : Nat) :=
  ∃ x y : List K, LegalMenu x y ∧ Protected n a b x y ∧ x.length+y.length≤t

theorem response_law (n : Nat) (p d : Q) (w : K) : ∃ z, Print n p d w z := by
  by_cases h : ∃ t, Hit p d w t
  · obtain ⟨t,v⟩ := h
    let r := 10^n*t+1/2
    refine ⟨some ⌊r⌋,t,v,?_⟩
    have a := Int.floor_le r
    have b := Int.lt_floor_add_one r
    unfold Seen Crossings.cast
    unfold r at *
    constructor <;> linarith
  · exact ⟨none,h⟩

theorem same_law (n : Nat) (u p d : Q) (w : K) (real : Agrees n u u base w) :
    Overlap n u p d w ↔ Agrees n u p d w := by
  constructor
  · rintro ⟨_|z,h,k⟩
    · obtain ⟨t,_,v,_⟩ := real
      exact (h ⟨t,v⟩).elim
    · obtain ⟨s,f,b⟩ := h
      obtain ⟨t,r,g⟩ := k
      exact ⟨s,t,f,r,z,b,g⟩
  · rintro ⟨s,t,h,k,z,m,g⟩
    exact ⟨some z,⟨s,h,m⟩,⟨t,k,g⟩⟩

theorem across_law (n : Nat) (xs : List K) (p d : Q) (live : ∀ w∈xs, XWall w) :
    (∀ w∈xs, Overlap n originX p d w) ↔ RecordX n (owns xs) p d := by
  have a := (AllFour.all_law n (fun _ => True) (fun _ => True) _ _ _ (complete_law n)).1
  constructor
  · intro h w k
    exact (same_law _ _ _ _ _ (a _ ⟨k.1,trivial⟩)).mp (h w k.2)
  · intro h w k
    exact (same_law _ _ _ _ _ (a _ ⟨live w k,trivial⟩)).mpr (h w ⟨live w k,k⟩)

theorem height_law (n : Nat) (ys : List K) (q d : Q) (live : ∀ w∈ys, YWall w) :
    (∀ w∈ys, Overlap n originY q d w) ↔ RecordY n (owns ys) q d := by
  obtain ⟨a,b,c,e⟩ := original_law n
  constructor
  · intro h
    exact ⟨fun m => (same_law _ _ _ _ _ a).mp (h _ m),
          fun m => (same_law _ _ _ _ _ b).mp (h _ m),
          fun m => (same_law _ _ _ _ _ c).mp (h _ m),
          fun m => (same_law _ _ _ _ _ e).mp (h _ m)⟩
  · rintro ⟨ha,hb,hc,he⟩ w h
    rcases live w h with rfl|rfl|rfl|rfl
    · exact (same_law _ _ _ _ _ a).mpr (ha h)
    · exact (same_law _ _ _ _ _ b).mpr (hb h)
    · exact (same_law _ _ _ _ _ c).mpr (hc h)
    · exact (same_law _ _ _ _ _ e).mpr (he h)

theorem split_law (x y a b : Nat) (ok : x+y≤a+b) :
    ∃ i j k l : Nat, i+k≤a ∧ j+l≤b ∧ x ≤ i+j ∧ y ≤ k+l := by
  exact ⟨min x a,x-a,a-min x a,b-(x-a),by omega,by omega,by omega,by omega⟩

theorem robust_law (n a b : Nat) (x y : List K) (live : LegalMenu x y) :
    Protected n a b x y ↔ Holds n (a+b) x y := by
  constructor
  · intro protect u v sx sy len p q d ok xs ys
    apply protect p q d ok
    obtain ⟨i,j,k,l,fa,fb,fx,fy⟩ := split_law (x.length-u.length) (y.length-v.length) a b (by
      have ux := sx.length_le;have vy := sy.length_le;omega)
    refine ⟨i,j,k,l,fa,fb,?_,?_⟩
    · apply recover_law (response_law _ _ _) (response_law _ _ _)
      exact ⟨u,sx,by omega,(across_law _ _ _ _ (fun w h => live.1 w (sx.subset h))).mpr xs⟩
    · apply recover_law (response_law _ _ _) (response_law _ _ _)
      exact ⟨v,sy,by omega,(height_law _ _ _ _ (fun w h => live.2 w (sy.subset h))).mpr ys⟩
  · rintro hold p q d ok ⟨i,j,k,l,fa,fb,xs,ys⟩
    obtain ⟨u,sx,px,hx⟩ := intersection_law _ _ _ xs
    obtain ⟨v,sy,py,hy⟩ := intersection_law _ _ _ ys
    apply hold u v sx sy (by omega) p q d ok
    · exact (across_law _ _ _ _ (fun w h => live.1 w (sx.subset h))).mp hx
    · exact (height_law _ _ _ _ (fun w h => live.2 w (sy.subset h))).mp hy

theorem price_law (n a b t : Nat) (small : a+b≤2) :
    CanSend n a b t ↔ 8≤n ∧ cheapest n (a+b) ≤ t := by
  rw [←budget_law _ _ _ small]
  constructor
  · rintro ⟨x,y,live,h,v⟩
    exact ⟨x,y,live,(robust_law _ _ _ _ _ live).mp h,v⟩
  · rintro ⟨x,y,live,h,v⟩
    exact ⟨x,y,live,(robust_law _ _ _ _ _ live).mpr h,v⟩

theorem hidden_law (n t : Nat) :
    CanSend n 1 1 t ↔ 8≤n ∧ (if n≤11 then 17 else 13) ≤ t := by
  rw [price_law _ _ _ _ (by decide)]
  simp [cheapest]

theorem one_each_law (n : Nat) (x y : List K) (live : LegalMenu x y) (nd : y.Nodup) :
    ¬Protected n 1 1 x y := fun h => no_repeat_law nd ((robust_law _ _ _ _ _ live).mp h)
end Delivered
