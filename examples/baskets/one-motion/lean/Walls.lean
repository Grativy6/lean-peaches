import Glide
noncomputable section
namespace Walls
open CommonCell Lattice SamePoint MotionArc Glide
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192



theorem gap_law (x y : K) : Gap x y ∨ ¬Gap x y := by
  let i := ⌊2000000*x⌋
  have a : (i:ℝ) ≤ 2000000*x := Int.floor_le _
  have b : 2000000*x < (i:ℝ)+1 := Int.lt_floor_add_one _
  by_cases h : wall (i+1)<y
  · left;refine ⟨i+1,?_,h⟩
    unfold wall embed;push_cast;linarith
  · right
    rintro ⟨k,l,u⟩
    by_cases p : k ≤ i
    · have v := wall_law _ _ p;unfold wall embed at v l;linarith
    · have v := wall_law (i+1) k (by omega)
      exact h (lt_of_le_of_lt v u)

theorem meeting_law (a b c : K) (f g : K → K) (cont : Continuous g)
    (agree : ∀ t, 0 ≤ t → t ≤ 1 → g t=f t) (lo : 0 ≤ a) (ab : a<b) (hi : b ≤ 1)
    (x : f a < c) (y : c < f b) : ∃ t, a<t ∧ t<b ∧ f t = c := by
  have u := agree a lo (by linarith)
  have v := agree b (by linarith) hi
  obtain ⟨t,⟨l,r⟩,hit⟩ := intermediate_value_Icc ab.le cont.continuousOn
    (show c ∈ Set.Icc (g a) (g b) from ⟨by linarith,by linarith⟩)
  have lt0 : a<t := lt_of_le_of_ne l (by intro e;rw [←e] at hit;linarith)
  have rt0 : t<b := lt_of_le_of_ne r (by intro e;rw [e] at hit;linarith)
  exact ⟨t,lt0,rt0,(agree t (by linarith) (by linarith)).symm.trans hit⟩

theorem separator_law (a b x y t u : K) (j : Int)
    (l : a < wall j) (r : wall j < b) (p : Same a x) (q : Same b y)
    (w : Same t u) (eq : t=wall j) : x<u ∧ u<y := by
  have one := (p j).2
  have two := (q j).1
  have lo := (w j).2.mp (by rw [eq])
  have hi := (w j).1.mp (by rw [eq])
  have x0 : x < wall j := lt_of_not_ge (fun n => (not_le.mpr l) (one.mpr n))
  have y0 : wall j < y := lt_of_not_ge (fun n => (not_le.mpr r) (two.mpr n))
  exact ⟨lt_of_lt_of_le x0 lo,lt_of_le_of_lt hi y0⟩

theorem indices_law (x y : K) (i j k : Int) (a : wall i ≤ x) (b : y ≤ wall k)
    (p : x < wall j) (q : wall j < y) : i<j ∧ j<k := by
  by_cases h : j ≤ i
  · have c := wall_law _ _ h;linarith
  by_cases g : k ≤ j
  · have c := wall_law _ _ g;linarith
  omega

theorem travel_law (n : Nat) (a b x y u v : K) (i j k l : Int)
    (lo : 0 ≤ a) (ab : a<b) (hi : b ≤ 1)
    (p : MatchAt a x y) (q : MatchAt b u v) (xu : x<u)
    (xl : wall i ≤ posX a) (xh : posX b ≤ wall j)
    (yl : wall k ≤ posY a) (yh : posY b ≤ wall l)
    (size : j-i+(l-k)<(n:Int)) : Travel a b x u := by
  induction n generalizing a b x y u v i j k l with
  | zero =>
    obtain ⟨h,g⟩ := progress_law a b lo ab hi
    by_cases bad : j ≤ i
    · have c := wall_law _ _ bad;linarith
    by_cases fail : l ≤ k
    · have c := wall_law _ _ fail;linarith
    omega
  | succ n ih =>
    rcases gap_law (posX a) (posX b) with ⟨d,h1,h2⟩|gx
    · obtain ⟨m,am,mb,eq⟩ := meeting_law a b (wall d) posX trueX continuous_law.1
        (fun t h w => (source_law t h w).1) lo ab hi h1 h2
      obtain ⟨x0,y0,mid⟩ := point_law m (by linarith) (by linarith)
      obtain ⟨xx,xu0⟩ := separator_law _ _ _ _ _ _ d h1 h2 p.2.1 q.2.1 mid.2.1 eq
      obtain ⟨b1,b2⟩ := indices_law _ _ i d j xl xh h1 h2
      have g1 := (progress_law a m lo am (by linarith)).2
      have g2 := (progress_law m b (by linarith) mb hi).2
      exact glue_law a m b x x0 u am mb
        (ih a m x y x0 y0 i d k l lo am (by linarith) p mid xx xl eq.le yl (by linarith) (by omega))
        (ih m b x0 y0 u v d j k l (by linarith) mb hi mid q xu0 eq.ge xh (by linarith) yh (by omega))
    rcases gap_law (posY a) (posY b) with ⟨d,h1,h2⟩|gy
    · obtain ⟨m,am,mb,eq⟩ := meeting_law a b (wall d) posY trueY continuous_law.2.1
        (fun t h w => (source_law t h w).2) lo ab hi h1 h2
      obtain ⟨x0,y0,mid⟩ := point_law m (by linarith) (by linarith)
      obtain ⟨yy,yv⟩ := separator_law _ _ _ _ _ _ d h1 h2 p.2.2 q.2.2 mid.2.2 eq
      have xx := (increasing_law p.1 mid.1).mpr yy
      have xu0 := (increasing_law mid.1 q.1).mpr yv
      obtain ⟨b1,b2⟩ := indices_law _ _ k d l yl yh h1 h2
      have g1 := (progress_law a m lo am (by linarith)).1
      have g2 := (progress_law m b (by linarith) mb hi).1
      exact glue_law a m b x x0 u am mb
        (ih a m x y x0 y0 i j k d lo am (by linarith) p mid xx xl (by linarith) yl eq.le (by omega))
        (ih m b x0 y0 u v i j d l (by linarith) mb hi mid q xu0 (by linarith) xh eq.ge yh (by omega))
    exact straight_law _ _ _ _ _ _ lo ab hi p q xu gx gy
end Walls
