import OneBend

namespace SameGaps
open SunflowerGaps OneBend

def chooseN (c : Bool) (a b : Nat) := if c then a else b
def pt (x y : Zed) : Spot := (x,y)
def ltZ (a b : Zed) := a<b
def four (a b c p : Spot) : Field := [a,b,c,p]

def Quad : Nat → Spot → Spot → Spot → Spot → Prop :=
fun w a b c p => FitsAll w (four a b c p)

def Seen : Mask → Spot → Spot → Spot → Spot → Prop :=
fun m a b c p => both (yes (m a)) (both (yes (m b)) (both (yes (m c)) (yes (m p))))

def Stretch : Zed → Spot → Spot :=
fun h a => pt (mulZ h (xx a)) (mulZ h (yy a))

def Arms : Spot → Spot → Spot → Spot → Prop :=
fun a b c p => someP (fun o => someP (fun r => someP (fun s =>
  both (Arm o r) (both (Arm o s)
    (both (either (Segment o r a) (Segment o s a))
      (both (either (Segment o r b) (Segment o s b))
        (both (either (Segment o r c) (Segment o s c))
              (either (Segment o r p) (Segment o s p)))))))))

def Capture : Nat → Spot → Spot → Spot → Spot → Prop :=
fun w a b c p => someN (fun d0 =>
 someP (fun e => someP (fun f => someP (fun g => someP (fun j =>
  both (positive d0) (both (Cell w d0 a e) (both (Cell w d0 b f)
   (both (Cell w d0 c g) (both (Cell w d0 p j) (Arms e f g j))))))))))

def Length1 : Spot → Spot → Zed :=
fun a b => Norm (Xdiff a b) (Ydiff a b)

def Lost : Nat → Spot → Spot → Spot → Prop :=
fun w a b p => ltZ (mulZ (castZ w) (Length1 a b)) (Area a b p)

def Deep : Nat → Spot → Spot → Spot → Spot → Prop :=
fun w a b c p => both (Lost w a b p) (both (Lost w b c p) (Lost w c a p))

def SeeingLaw : Prop :=
allM (fun m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Admits m (four a b c p)) (Seen m a b c p))))))

def CaptureLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Capture w a b c p))))))

def RotateLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Quad w b c a p))))))

def SwapLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Quad w b a c p))))))

def CycleLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Quad w b c p a))))))

def CenterLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Arms a b c p) (Quad w a b c p))))))

def ZeroLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Quad noneN a b c p) (someN (fun d0 => both (positive d0) (Arms (Stretch (castZ d0) a) (Stretch (castZ d0) b) (Stretch (castZ d0) c) (Stretch (castZ d0) p))))))))

theorem seeing_law : SeeingLaw := by
  intro m a b c p
  simp [Admits,every,yes,four,Seen,both,iffP]

theorem capture_law : CaptureLaw := by
  intro w a b c p
  constructor
  · rintro ⟨m,⟨d,o,r,s,pos,x,y,cover⟩,ad⟩
    obtain ⟨i,j,k,l⟩ := (seeing_law m a b c p).mp ad
    obtain ⟨a',fa,ga⟩ := cover a i
    obtain ⟨b',fb,gb⟩ := cover b j
    obtain ⟨c',fc,gc⟩ := cover c k
    obtain ⟨p',fp,gp⟩ := cover p l
    exact ⟨d,a',b',c',p',pos,fa,fb,fc,fp,o,r,s,x,y,ga,gb,gc,gp⟩
  rintro ⟨d,e,f,g,j,pos,fa,fb,fc,fp,o,r,s,x,y,ga,gb,gc,gp⟩
  refine ⟨inMask (four a b c p),⟨d,o,r,s,pos,x,y,?_⟩,?_⟩
  · intro z h
    simp [yes,inMask,four] at h
    rcases h with h|h|h|h <;> subst z
    · exact ⟨e,fa,ga⟩
    · exact ⟨f,fb,gb⟩
    · exact ⟨g,fc,gc⟩
    · exact ⟨j,fp,gp⟩
  · apply (support_law _ _).mpr
    exact fun z h => (show decide (z∈four a b c p)=true from decide_eq_true h)

theorem rotate_law : RotateLaw := by
  intro w a b c p
  constructor
  · rintro ⟨m,h,g⟩
    obtain ⟨i,j,k,l⟩ := (seeing_law _ _ _ _ _).mp g
    exact ⟨m,h,(seeing_law _ _ _ _ _).mpr ⟨j,k,i,l⟩⟩
  · rintro ⟨m,h,g⟩
    obtain ⟨i,j,k,l⟩ := (seeing_law _ _ _ _ _).mp g
    exact ⟨m,h,(seeing_law _ _ _ _ _).mpr ⟨k,i,j,l⟩⟩

theorem swap_law : SwapLaw := by
  intro w a b c p
  constructor <;> rintro ⟨m,h,g⟩ <;>
    obtain ⟨i,j,k,l⟩ := (seeing_law _ _ _ _ _).mp g <;>
    exact ⟨m,h,(seeing_law _ _ _ _ _).mpr ⟨j,i,k,l⟩⟩

theorem cycle_law : CycleLaw := by
  intro w a b c p
  constructor
  · rintro ⟨m,h,g⟩
    obtain ⟨i,j,k,l⟩ := (seeing_law _ _ _ _ _).mp g
    exact ⟨m,h,(seeing_law _ _ _ _ _).mpr ⟨j,k,l,i⟩⟩
  · rintro ⟨m,h,g⟩
    obtain ⟨i,j,k,l⟩ := (seeing_law _ _ _ _ _).mp g
    exact ⟨m,h,(seeing_law _ _ _ _ _).mpr ⟨l,i,j,k⟩⟩

theorem in_cell (w d : Nat) (p : Spot) : Cell w d p (Stretch d p) := by
  simp [Cell,Stretch,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod,xx,yy,pt]
  exact Int.mul_nonneg (by omega) (by omega)

theorem center_law : CenterLaw := by
  intro w a b c p h
  apply (capture_law _ _ _ _ _).mpr
  have f (x : Spot) : Cell w 1 x x := by
    simp [Cell,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod]
  exact ⟨1,a,b,c,p,by unfold positive;decide,f a,f b,f c,f p,h⟩

theorem center_only {d : Nat} {a b : Spot} (h : Cell 0 d a b) :
    b=Stretch d a := by
  simp [Cell,Within,both,leZ,mag,double,subZ,mulZ,castZ,prod,xx,yy] at h
  apply Prod.ext <;> simp only [Stretch,pt,mulZ,xx,yy] <;> omega

theorem zero_law : ZeroLaw := by
  intro a b c p h
  obtain ⟨d,e,f,g,i,j,x,y,z,t,m⟩ := (capture_law _ _ _ _ _).mp h
  rw [center_only x,center_only y,center_only z,center_only t] at m
  exact ⟨d,j,m⟩

end SameGaps
