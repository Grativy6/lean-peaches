import HighClocks
noncomputable section
namespace AllDigits
open Guard EverySquare SevenExactly HighClocks
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192



def factor (n : Nat) : K := (2*(scale n:K))/500000000000
def near (x : K) (i : Int) := (2*i-1:K) ≤ 1000000000000*x ∧ 1000000000000*x ≤ (2*i+1:K)
def ready (r : K) (p : Report) := near (posX r) p.1 ∧ near (posY r) p.2

theorem schedule_law :
    ready t110 p120 ∧ ready t111 p121 ∧ ready t112 p122 ∧ ready t113 p123 ∧ ready t114 p124 := by
  norm_num [ready,near,t110,t111,t112,t113,t114,ratio,p120,p121,p122,p123,p124,
    centerI,posX,posY,numerX,numerY,denom]

theorem sample_law (n : Nat) (r : K) (lo : 0 ≤ r) (hi : r ≤ 1) : ∃ f : Report, Correct n r f := by
  have nearest (v : K) : ∃ i : Int, (2*i-1:K) ≤ 2*scale n*v ∧ 2*scale n*v ≤ (2*i+1:K) := by
    let x : K := (scale n:K)*v+1/2
    have h := Int.floor_le x
    have g := Int.lt_floor_add_one x
    refine ⟨⌊x⌋,?_,?_⟩
    all_goals unfold x at *;linarith
  obtain ⟨i,a,b⟩ := nearest (posX r)
  obtain ⟨j,c,d⟩ := nearest (posY r)
  exact ⟨(i,j),lo,hi,a,b,c,d⟩

theorem scale_law (n : Nat) (h : 12 ≤ n) : 4 ≤ factor n := by
  have z : (10:Int)^12 ≤ (10:Int)^n := by exact pow_le_pow_right₀ (by decide) h
  have r : (1000000000000:K) ≤ (scale n:K) := by
    norm_num at z
    unfold scale;exact_mod_cast z
  unfold factor;linarith

theorem band_law (n : Nat) (hi : 12 ≤ n) (x z : K) (i j : Int)
    (q : near x i) (p : (2*j-1:K) ≤ 2*scale n*x ∧ 2*scale n*x ≤ (2*j+1:K))
    (cell : inBand (unitBox (2*j)) z) : inBand (unitBox i) (z/factor n) := by
  have s := scale_law n hi
  have g : 0<factor n := by linarith
  obtain ⟨a,b⟩ := q
  have l := mul_le_mul_of_nonneg_right a g.le
  have u := mul_le_mul_of_nonneg_right b g.le
  simp only [inBand,unitBox,lo,Guard.hi,iv,addI,subI,unitI] at cell ⊢
  push_cast at cell ⊢
  rw [le_div_iff₀ g,div_le_iff₀ g]
  unfold factor at *
  constructor <;> linarith

def moved (n : Nat) (z : XY K) := (z.1/factor n,z.2/factor n)

theorem mapped_law (n : Nat) (top : 12 ≤ n) (r : K) (p q : Report) (z : XY K)
    (check : Correct n r q) (cal : ready r p) (h : Coordinates q z) :
    inside p (moved n z) :=
  ⟨band_law n top _ _ _ _ cal.1 ⟨check.2.2.1,check.2.2.2.1⟩ h.1,
   band_law n top _ _ _ _ cal.2 check.2.2.2.2 h.2⟩

theorem normalize_law (n : Nat) (top : 12 ≤ n) (p : XY K) (a b c d e f : K)
    (obs : OneEllipse.through a b c d e f p = 0) :
    OneEllipse.through a b c (d/factor n) (e/factor n) (f/(factor n)^2) (moved n p)=0 := by
  have s := scale_law n top
  have g : factor n ≠ 0 := by linarith
  have eq : OneEllipse.through a b c (d/factor n) (e/factor n) (f/(factor n)^2) (moved n p) =
      OneEllipse.through a b c d e f p / (factor n)^2 := by
    simp only [OneEllipse.through,OneEllipse.value,evalQ,moved,x,y]
    field_simp
  rw [eq,obs,zero_div]

theorem restore_law (n : Nat) (top : 12 ≤ n) (a b c d e f : K)
    (ok : OneEllipse.Proper a b c (d/factor n) (e/factor n) (f/(factor n)^2)) :
    OneEllipse.Proper a b c d e f := by
  refine ⟨ok.1,?_⟩
  have g : factor n ≠ 0 := by have := scale_law _ top;linarith
  have eq : OneEllipse.full a b c (d/factor n) (e/factor n) (f/(factor n)^2) =
      OneEllipse.full a b c d e f / (factor n)^2 := by
    unfold OneEllipse.full OneEllipse.sized detQ;field_simp
  intro k
  apply ok.2
  rw [eq,k,zero_div]

theorem envelope_law (n : Nat) (top : 12 ≤ n) : Possible n := by
  have times : 0 ≤ t110 ∧ t110<t111 ∧ t111<t112 ∧ t112<t113 ∧ t113<t114 ∧ t114 ≤ 1 := by
    norm_num [t110,t111,t112,t113,t114,ratio]
  obtain ⟨l,a1,a2,a3,a4,h⟩ := times
  obtain ⟨p,hp⟩ := sample_law n t110 l (by linarith)
  obtain ⟨q,hq⟩ := sample_law n t111 (by linarith) (by linarith)
  obtain ⟨r,hr⟩ := sample_law n t112 (by linarith) (by linarith)
  obtain ⟨s,hs⟩ := sample_law n t113 (by linarith) (by linarith)
  obtain ⟨t,ht⟩ := sample_law n t114 (by linarith) h
  refine ⟨_,_,_,_,_,_,_,_,_,_,a1,a2,a3,a4,hp,hq,hr,hs,ht,?_⟩
  intro a b c d e f nz h1 h2 h3 h4 h5
  obtain ⟨p1,p2,p3,p4,p5⟩ := schedule_law
  obtain ⟨z1,o1,v1⟩ := h1
  obtain ⟨z2,o2,v2⟩ := h2
  obtain ⟨z3,o3,v3⟩ := h3
  obtain ⟨z4,o4,v4⟩ := h4
  obtain ⟨z5,o5,v5⟩ := h5
  have cert := BandCases.box_law fine_law (mapped_law n top _ _ _ _ hp p1 o1)
    (mapped_law n top _ _ _ _ hq p2 o2) (mapped_law n top _ _ _ _ hr p3 o3)
    (mapped_law n top _ _ _ _ hs p4 o4) (mapped_law n top _ _ _ _ ht p5 o5)
  have nz2 : OneEllipse.Nonzero a b c (d/factor n) (e/factor n) (f/(factor n)^2) := by
    have g : factor n≠0 := by have := scale_law _ top;linarith
    simpa [OneEllipse.Nonzero,div_eq_zero_iff,g] using nz
  apply restore_law n top
  exact OneEllipse.anchor_law _ _ _ _ _ _ _ _ _ _ _ cert nz2
    (normalize_law _ top _ _ _ _ _ _ _ v1) (normalize_law _ top _ _ _ _ _ _ _ v2)
    (normalize_law _ top _ _ _ _ _ _ _ v3) (normalize_law _ top _ _ _ _ _ _ _ v4)
    (normalize_law _ top _ _ _ _ _ _ _ v5)

theorem five_law (n : Nat) : Possible n ↔ 7 ≤ n := by
  refine ⟨minimum_law.2.2 n,?_⟩
  intro h
  by_cases h7 : n=7
  · subst n;exact upper_law
  by_cases h8 : n=8
  · subst n;exact eight_law
  by_cases h9 : n=9
  · subst n;exact nine_law
  by_cases h10 : n=10
  · subst n;exact ten_law
  by_cases h11 : n=11
  · subst n;exact eleven_law
  exact envelope_law n (by omega)
end AllDigits
