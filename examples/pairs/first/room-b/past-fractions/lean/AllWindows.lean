import StripeLower
open Window.Settling Window.Roots Polynomial
open Stripes.Deep Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option Elab.async false

namespace AllWindows

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def block (b d a x : ℕ) := (Finset.Ico a (a+x)).filter (fun k => k%2^d=b)
def population (b d a x : ℕ) := (block b d a x).card
def low (k e : ℕ) := k % 2^e
def allLists (P : List Nat → Prop) := ∀ xs,P xs
def someList (P : List Nat → Prop) := ∃ xs,P xs
def inList (n : ℕ) (xs : List Nat) := n∈xs
def uniqueRows (xs : List Nat) := xs.Nodup
def lengthN (xs : List Nat) := xs.length

def address (d : ℕ) (z : D) := (view d z).val

def reaches (k d r : ℕ) : Prop :=
  ∀ b : ℕ, ∃ n : ℕ, n%2^d = r ∧ (2:ℤ)^b ∣ (cleared k).eval (n:ℤ)

def Missing : Nat → Prop :=
fun k => allN (fun q => allLists (fun xs => implies (uniqueRows xs)
  (implies (allN (fun r => implies (inList r xs) (reaches k q r)))
    (leN (plusN (lengthN xs) 2) k))))

def Certified : Nat → Nat → Nat → Nat → List Nat → Prop :=
fun b d a x xs => both (uniqueRows xs) (allN (fun k => implies (inList k xs)
  (both (leN a k) (both (ltN k (plusN a x))
    (both (eqN (low k d) b) (Missing k))))))

def Margin : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun b d r s m a x => both (ltN 0 (population b d a x))
  (someList (fun xs => both (Certified b d a x xs)
    (leN (timesN (plusN (timesN m r) 1) (population b d a x))
         (timesN (timesN m s) (lengthN xs)))))

def Prefix : Nat → Nat → Nat → Nat → Prop :=
fun b d r s => someN (fun m => both (ltN 0 m) (someN (fun v =>
  allN (fun x => implies (leN v x) (Margin b d r s m 0 x)))))

def Uniform : Nat → Nat → Nat → Nat → Prop :=
fun b d r s => someN (fun m => both (ltN 0 m) (someN (fun v =>
  allN (fun a => allN (fun x => implies (leN v x) (Margin b d r s m a x))))))

def OriginalLaw : Prop :=
both (Prefix 78 7 11 12) (both (Prefix 59 7 3 4)
  (both (Prefix 14 5 47 48) (Prefix 27 5 15 16)))

def IntervalLaw : Prop :=
both (Uniform 78 7 11 12) (both (Uniform 59 7 3 4)
  (both (Uniform 14 5 47 48) (Uniform 27 5 15 16)))

def shortage (k : ℕ) : Prop :=
  ∀ d : ℕ, ∀ xs : List ℕ, xs.Nodup → (∀ r∈xs, reaches k d r) → xs.length+2≤k

private theorem field (k b n : ℕ) :
    view b (aeval (n:D) (cleared k)) = view b 0 ↔
      (2:ℤ)^b ∣ (cleared k).eval (n:ℤ) := by
  rw [aeval_def,←eval_map]
  change view b ((binaryPolynomial k).eval (n:D)) = view b 0 ↔ _
  rw [eval_nat,map_zero,view_dvd]

private theorem slot (d n : ℕ) : address d (n:D) = n%2^d := by
  rw [address,map_natCast,ZMod.val_natCast]

private theorem lift_iff (k d r : ℕ) :
    reaches k d r ↔ r∈(places k).image (address d) := by
  constructor
  · intro H
    let T := fun b : ℕ => {z : D | view b (aeval z (cleared k))=view b 0 ∧ view d z=view d r}
    have closed (b : ℕ) : IsClosed (T b) :=
      (visible (f:=fun z : D => aeval z (cleared k)) (cleared k).continuous_aeval 0 b).inter
        (visible (f:=id) continuous_id r d)
    have step (b : ℕ) : T (b+1) ⊆ T b := fun _ g => ⟨coarsen (Nat.le_succ b) g.1,g.2⟩
    have occupied (b : ℕ) : (T b).Nonempty := by
      obtain ⟨n,e,p⟩ := H b
      refine ⟨n,(field k b n).mpr p,?_⟩
      rw [map_natCast,map_natCast,←e, ZMod.natCast_mod]
    obtain ⟨z,Z⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T step occupied (closed 0).isCompact closed
    refine Finset.mem_image.mpr ⟨z,(places_iff k z).mpr
       (PadicInt.ext_of_toZModPow.mp fun i => (Set.mem_iInter.mp Z i).1),?_⟩
    obtain ⟨n,e,_⟩ := H 0
    rw [address,(Set.mem_iInter.mp Z 0).2,map_natCast,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (e ▸ Nat.mod_lt n (Nat.two_pow_pos d))
  · intro H
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp H
    intro b
    let n := address (d+b) z
    have same : view (d+b) (n:D) = view (d+b) z := by
      rw [map_natCast]
      exact ZMod.natCast_zmod_val _
    refine ⟨n,?_,(field k b n).mp ?_⟩
    · rw [← slot,address,address,coarsen (Nat.le_add_right _ _) same]
    · have reb := coarsen (Nat.le_add_left _ _) same
      have test : view b (aeval (n:D) (cleared k))=view b (aeval z (cleared k)) := by
        rw [aeval_def,aeval_def,Polynomial.hom_eval₂,Polynomial.hom_eval₂,reb]
      rw [test,(places_iff k z).mp h]

private theorem separate (z : Finset D) :
    ∃ d, Set.InjOn (address d) (z : Set D) := by
  classical
  have pick (x y : D) : ∃ d, view d x=view d y → x=y := by
    by_cases h : x=y
    · exact ⟨0,fun _ => h⟩
    · have t : ¬∀ d, view d x=view d y := fun e => h (PadicInt.ext_of_toZModPow.mp e)
      obtain ⟨d,D0⟩ := not_forall.mp t
      exact ⟨d,fun u => (D0 u).elim⟩
  choose depth agree using pick
  let d := (z ×ˢ z).sup (fun p => depth p.1 p.2)
  refine ⟨d,?_⟩
  intro x X y Y E
  have U : view d x=view d y := by
    have V := congrArg (fun n : ℕ => (n : ZMod (2^d))) E
    simpa only [address,ZMod.natCast_zmod_val] using V
  exact agree x y (coarsen (Finset.le_sup (f:=fun p => depth p.1 p.2)
    (show (x,y) ∈ z ×ˢ z from Finset.mem_product.mpr ⟨X,Y⟩)) U)

private theorem size_iff (k : ℕ) : shortage k ↔ (places k).card+2 ≤ k := by
  constructor
  · intro H
    obtain ⟨d,P⟩ := separate (places k)
    let xs := (places k).image (address d)
    have v := H d xs.toList xs.nodup_toList
      (fun r t => (lift_iff k d r).mpr (Finset.mem_toList.mp t))
    rwa [Finset.length_toList,show xs.card=(places k).card from Finset.card_image_iff.mpr P] at v
  · intro H d xs U V
    have S : xs.toFinset ⊆ (places k).image (address d) :=
      fun r t => (lift_iff k d r).mp (V r (List.mem_toFinset.mp t))
    have l := (Finset.card_le_card S).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup U] at l
    omega

private def marked (b d a X : ℕ) :=
  (block b d a X).filter (fun k => (places k).card + 2 ≤ k)

private theorem documented (b d a X : ℕ) :
    Certified b d a X (marked b d a X).toList := by
  refine ⟨Finset.nodup_toList _,fun k K => ?_⟩
  have h : k ∈ marked b d a X := Finset.mem_toList.mp K
  obtain ⟨V,P⟩ := mem_filter.mp h
  obtain ⟨J,U⟩ := mem_filter.mp V
  obtain ⟨R,L⟩ := mem_Ico.mp J
  exact ⟨R,L,U,(size_iff k).mpr P⟩

private theorem result {b d r s m a X : ℕ} (positive : 0<(block b d a X).card)
    (cost : (m*r+1)*(block b d a X).card ≤ m*s*(marked b d a X).card) :
    Margin b d r s m a X := by
  refine ⟨positive, (marked b d a X).toList, documented _ _ _ _,?_⟩
  change (m*r+1)*(block b d a X).card ≤ m*s*(marked b d a X).toList.length
  rwa [length_toList]

private theorem original {b d r s : ℕ} (H : above b d r s) : Prefix b d r s := by
  obtain ⟨m,M,B,h⟩ := H
  refine ⟨m,M,B,fun X L => ?_⟩
  obtain ⟨P,T⟩ := h X L
  have E : block b d 0 X=members b d X := by
    rw [block,zero_add,Nat.Ico_zero_eq_range]
    rfl
  apply result
  · rwa [E]
  · rwa [marked,E]

theorem original_law : OriginalLaw := by
  obtain ⟨a,b,c,d⟩ := Stripes.Deep.four_ordinary
  exact ⟨original a,original b,original c,original d⟩

private theorem lower_count {b d e : ℕ} {S : Finset ℕ} (c : Covers b d e S)
    {a X i m : ℕ} (fromLeft : a≤2^e*i) (toRight : 2^e*i+2^e*m≤a+X) :
    m*S.card ≤ (marked b d a X).card := by
  rw [←Stripes.RunMass.period c.small]
  apply Finset.card_le_card_of_injOn (fun n => n+2^e*i)
  · intro n H
    obtain ⟨r,T⟩ := mem_filter.mp H
    have h := mem_range.mp r
    have Q := c.sound (n+2^e*i) (by rw [Nat.add_mul_mod_self_left];exact T)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by change a ≤ n+2^e*i ∧ n+2^e*i < a+X;omega),Q.1⟩,Q.2⟩
  · intro n _ j _ E
    exact Nat.add_right_cancel E

private theorem upper_count {b d e : ℕ} (low : b<2^d) (le : d≤e)
    {a X i t : ℕ} (fromLeft : 2^e*i≤a) (toRight : a+X≤2^e*i+2^e*t) :
    (block b d a X).card ≤ t*2^(e-d) := by
  rw [←member_period low le]
  apply Finset.card_le_card_of_injOn (fun n => n-2^e*i)
  · intro n H
    obtain ⟨r,T⟩ := mem_filter.mp H
    obtain ⟨s,g⟩ := mem_Ico.mp r
    refine mem_filter.mpr ⟨mem_range.mpr (by change n-2^e*i < 2^e*t;omega),?_⟩
    have u : 2^e*i ≡ 0 [MOD 2^d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ le) _)
    have p : (n-2^e*i) ≡ n [MOD 2^d] := by
      have x := u.add_left (n-2^e*i)
      rw [Nat.sub_add_cancel (fromLeft.trans s),add_zero] at x
      exact x.symm
    exact Eq.trans p T
  · intro n N j J E
    have L := (mem_Ico.mp (mem_filter.mp N).1).1
    have R := (mem_Ico.mp (mem_filter.mp J).1).1
    change n-2^e*i = j-2^e*i at E
    omega

private theorem edge_price {r s D A m L H : ℕ} (win : r*D < s*A)
    (big : 3*(2*r*D+1) ≤ m) (paid : m*A ≤ L) (bound : H ≤ (m+3)*D) :
    (2*D*r+1)*H ≤ 2*D*s*L := by
  have x := Nat.mul_le_mul_left m (show r*D+1 ≤ s*A from win)
  have y := Nat.mul_le_mul_left s paid
  have q : (2*D*r+1)*(m+3) ≤ 2*s*L := by linarith only [x,y,big]
  calc
    _ ≤ (2*D*r+1)*((m+3)*D) := Nat.mul_le_mul_left _ bound
    _ = (2*D*r+1)*(m+3)*D := by ring
    _ ≤ (2*s*L)*D := Nat.mul_le_mul_right D q
    _ = _ := by ring

private theorem any_start {b d r s : ℕ} (low : b<2^d)
    (H : exceeds b d r s) : Uniform b d r s := by
  obtain ⟨e,S,c,win⟩ := H
  let D := 2^(e-d)
  let cutoff := 3*(2*r*D+1)+1
  refine ⟨2*D, Nat.mul_pos (by decide) (Nat.two_pow_pos _),2^e*cutoff,fun a X L => ?_⟩
  change 2^e*cutoff≤X at L
  let m := X/2^e-1
  let j := a/2^e
  have lb : cutoff ≤ X/2^e :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos e)).mpr (by rwa [mul_comm])
  have big : 3*(2*r*D+1) ≤ m := by unfold m cutoff at *; omega
  have eq : X/2^e=m+1 := by unfold m cutoff at *;omega
  have L₀ : 2^e*j ≤ a := Nat.mul_div_le _ _
  have L₁ : a < 2^e*(j+1) := Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  have R₀ := Nat.mul_div_le X (2^e)
  have R₁ := Nat.lt_mul_div_succ X (Nat.two_pow_pos e)
  rw [eq, mul_add, mul_one] at R₀
  rw [eq,show m+1+1=m+2 by omega,mul_add] at R₁
  have start : 2^e*(j+1)+2^e*m≤a+X := by
    rw [mul_add,mul_one]
    omega
  have stop : a+X≤2^e*j+2^e*(m+3) := by
    rw [mul_add,mul_one] at L₁
    rw [mul_add (2^e) m 3]
    omega
  have lo := lower_count c L₁.le start
  have hi := upper_count low c.fits L₀ stop
  apply result
  · have P := Nat.mul_pos (show 0<m by omega)
        (show 0<S.card by by_contra! n;rw [Nat.eq_zero_of_le_zero n,mul_zero] at win;omega)
    have e' : (marked b d a X).card ≤ (block b d a X).card :=
      Finset.card_filter_le _ _
    omega
  · exact edge_price win big lo hi

theorem interval_law : IntervalLaw := by
  obtain ⟨a,b,c,d⟩ := Stripes.Deep.four_strict
  exact ⟨any_start (by decide) a,any_start (by decide) b,
         any_start (by decide) c,any_start (by decide) d⟩

end AllWindows
