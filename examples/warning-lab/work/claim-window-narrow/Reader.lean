import Cache

namespace Window.Narrow
open Window.K Window.Warning

structure Desk where
  here : List Cache
  found : List ℕ
deriving Repr, DecidableEq

def splitCache (k d : ℕ) (f : ℕ → Tag) (xs : List Cache) :=
  let ps := xs.map (expand k d f)
  ps.map Prod.fst ++ ps.map Prod.snd

def report (k d : ℕ) (xs : List Cache) :=
  (xs.filter (ringAt k d)).map fun z => z.base+2^d

def next (k d : ℕ) (f : ℕ → Tag) (w : Desk) : Desk :=
  ⟨(splitCache k d f w.here).filter (keep k), w.found ++ report k d w.here⟩

-- d counts refinements. At d=0 the first band [1,2) is already
-- ready to read. The last band is reported without another split.
def run (k : ℕ) (f : ℕ → Tag) : ℕ → Desk
  | 0 => ⟨[⟨0,(List.range (k+1)).map f⟩],[]⟩
  | d+1 => next k d f (run k f d)

def read (k : ℕ) (f : ℕ → Tag) (d : ℕ) :=
  let w := run k f d
  w.found ++ report k d w.here

def solve (k d : ℕ) := read k (sample k) d

def full (k d : ℕ) := (active k d).map fun r => strip k d r (sample k)

theorem split_full (k d : ℕ) :
    splitCache k d (sample k) (full k d) =
      (splitAt d (active k d)).map (fun r => strip k (d+1) r (sample k)) := by
  simp only [splitCache,full,List.map_map,Function.comp_def,expand_exact,splitAt,List.map_append]

theorem here_full (k d : ℕ) : (run k (sample k) d).here = full k d := by
  induction d with
  | zero => simp [run,full,active,strip]
  | succ d ih =>
    rw [run,next]
    dsimp only
    rw [ih,split_full,List.filter_map,show full k (d+1) =
      ((splitAt d (active k d)).filter (openAt k (d+1))).map
        (fun r => strip k (d+1) r (sample k)) from rfl]
    simp only [Function.comp_def,keep_exact]

theorem report_exact {k : ℕ} (hk : 0<k) (d n : ℕ) :
    n∈report k d (full k d) ↔ (2^d≤n ∧ n<2^(d+1)) ∧ Extra n k := by
  rw [report,full,List.mem_map]
  constructor
  · rintro ⟨z,mem,rfl⟩
    obtain ⟨prev,good⟩ := List.mem_filter.mp mem
    obtain ⟨r,inA,rfl⟩ := List.mem_map.mp prev
    exact ⟨bands hk (List.mem_map.mpr ⟨r,inA,rfl⟩),(ring_exact hk d r).mp good⟩
  · rintro ⟨⟨l,u⟩,h⟩
    obtain ⟨r,inA,rfl⟩ := List.mem_map.mp (include_hit hk h l u)
    exact ⟨strip k d r (sample k),List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_,inA,rfl⟩,(ring_exact hk _ _).mpr h⟩,rfl⟩

theorem found_exact {k : ℕ} (hk : 0<k) (d n : ℕ) :
    n∈(run k (sample k) d).found ↔ n<2^d ∧ Extra n k := by
  induction d with
  | zero =>
    simp only [run,List.not_mem_nil,false_iff]
    rintro ⟨l,h⟩
    have := (power_iff _ _).mp h
    omega
  | succ d ih =>
    rw [run,next]
    dsimp only
    rw [List.mem_append,ih,here_full,report_exact hk,pow_succ]
    constructor
    · rintro (⟨l,h⟩|⟨⟨_,l⟩,h⟩) <;> exact ⟨by omega,h⟩
    · rintro ⟨l,h⟩
      rcases lt_or_ge n (2^d) with g|g
      · exact Or.inl ⟨g,h⟩
      · exact Or.inr ⟨⟨g,l⟩,h⟩

theorem solve_iff {k : ℕ} (hk : 0<k) (d n : ℕ) :
    n∈solve k d ↔ n<2^(d+1) ∧ Extra n k := by
  change n∈(run k (sample k) (d+1)).found ↔ _
  exact found_exact hk _ _

theorem report_size {k : ℕ} (hk : 0<k) (d : ℕ) : (report k d (full k d)).length≤k := by
  rw [report,List.length_map]
  apply (List.length_filter_le _ _).trans
  rw [full,List.length_map]
  exact (narrow hk d).trans (min_le_left _ _)

end Window.Narrow
