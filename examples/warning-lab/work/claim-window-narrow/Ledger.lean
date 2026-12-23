import Reader

namespace Window.Narrow
open Window.K Window.Warning

-- These are the rows the cached implementation requests.
def batch (k d : ℕ) (xs : List Cache) := xs.flatMap fun c => added k d c.base

def request (k : ℕ) (f : ℕ → Tag) : ℕ → List ℕ
  | 0 => List.range (k+1)
  | d+1 => request k f d ++ batch k d (run k f d).here

def ledger (k d : ℕ) := request k (sample k) d

theorem batch_rows (k d : ℕ) :
    batch k d (full k d) = (active k d).flatMap (added k d) := by
  simp only [batch,full,List.flatMap_map,strip]

theorem same_step {k d : ℕ} {f g : ℕ → Tag} (xs : List Cache)
    (same : ∀ n∈batch k d xs, f n=g n) :
    splitCache k d f xs=splitCache k d g xs := by
  have e : xs.map (expand k d f)=xs.map (expand k d g) := by
    apply List.map_congr_left
    intro z hz
    have a : (added k d z.base).map f=(added k d z.base).map g := by
      apply List.map_congr_left
      exact fun n hn => same n (List.mem_flatMap.mpr ⟨z,hz,hn⟩)
    simp only [expand,a]
  rw [splitCache,splitCache,e]

-- A reader that agrees at the observed rows takes the same path and
-- returns the same results, regardless of its answers everywhere else.
theorem replay {k d : ℕ} {f g : ℕ → Tag}
    (same : ∀ n∈request k f d, f n=g n) :
    run k g d=run k f d ∧ request k g d=request k f d := by
  induction d with
  | zero =>
    have e : (List.range (k+1)).map f=(List.range (k+1)).map g := List.map_congr_left same
    simp only [run,request,e,and_self]
  | succ d ih =>
    rw [request] at same
    obtain ⟨u,l⟩ := ih (fun n mem => same n (List.mem_append_left _ mem))
    have t := same_step (k:=k) (d:=d) (f:=f) (g:=g) (run k f d).here
      (fun n mem => same n (List.mem_append_right _ mem))
    simp only [run,next,request,u,l,t,and_self]

theorem read_same {k d : ℕ} {f g : ℕ → Tag}
    (same : ∀ n∈request k f d, f n=g n) :
    read k g d=read k f d := by
  simp only [read,(replay same).1]

theorem within {k d r n : ℕ} (sm : r<2^d) (mem : n∈added k d r) :
    2^d*(k+1)≤n ∧ n<2^(d+1)*(k+1) ∧ n%2^d=r := by
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp mem
  have l := Nat.mul_le_mul_left (2^d) (Nat.le_add_right (k+1) i)
  have u := Nat.mul_le_mul_left (2^d) (show k+1+i+1≤2*(k+1) from by
    have := List.mem_range.mp a
    omega)
  rw [pow_succ,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm]
  rw [Nat.mul_succ] at u
  omega

theorem batch_unique {k : ℕ} (hk : 0<k) (d : ℕ) :
    (batch k d (full k d)).Nodup := by
  rw [batch_rows,List.nodup_flatMap]
  constructor
  · intro r _
    exact List.nodup_range.map (fun _ _ eq =>
      Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) (Nat.add_left_cancel eq)))
  · apply List.Pairwise.imp_of_mem _ (distinct hk d)
    intro r q hr hq ne x a b
    exact ne ((within (active_lt hk hr) a).2.2.symm.trans (within (active_lt hk hq) b).2.2)

theorem limited {k : ℕ} (hk : 0<k) (d : ℕ) (n : ℕ) (mem : n∈ledger k d) :
    n<2^d*(k+1) := by
  induction d generalizing n with
  | zero => simpa using (List.mem_range.mp (show n ∈ List.range (k+1) from mem))
  | succ d ih =>
    rw [ledger,request,here_full,batch_rows,List.mem_append] at mem
    rcases mem with old|new
    · have := ih n old
      rw [pow_succ,Nat.mul_right_comm]
      omega
    obtain ⟨r,h,a⟩ := List.mem_flatMap.mp new
    exact (within (active_lt hk h) a).2.1

theorem once {k : ℕ} (hk : 0<k) (d : ℕ) : (ledger k d).Nodup := by
  induction d with
  | zero => exact List.nodup_range
  | succ d ih =>
    rw [ledger,request,here_full,List.nodup_append]
    refine ⟨ih,batch_unique hk _,?_⟩
    intro x hx y hy
    have low := limited hk d x hx
    rw [batch_rows] at hy
    obtain ⟨r,mem,e⟩ := List.mem_flatMap.mp hy
    exact (low.trans_le (within (active_lt hk mem) e).1).ne

end Window.Narrow
