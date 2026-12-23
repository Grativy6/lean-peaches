import DrawLimit
namespace DrawBatches
open TheSameDraw

def Endings (N a R : Nat) (live : Nat → Prop) :=
  ∀ p, live p → p≤N ∧ a≤p ∧ p < a+R

def probes (N a c b : Nat) :=
  ((List.range b).map (fun i => a+(i+1)*c-1)).filter (fun d => decide (d < N))

def block (a c p : Nat) := (p-a)/c

theorem legal (N a c b : Nat) :
    (probes N a c b).length≤b ∧ ∀ d∈probes N a c b, d < N := by
  constructor
  · have h := List.length_filter_le (fun d => decide (d < N))
      ((List.range b).map (fun i => a+(i+1)*c-1))
    rw [List.length_map,List.length_range] at h
    exact h
  · intro d mem
    exact of_decide_eq_true (List.mem_filter.mp mem).2

theorem inside {p a c : Nat} (pos : 0<c) (above : a≤p) :
    a+block a c p*c≤p ∧ p < a+(block a c p+1)*c := by
  have lo : block a c p*c≤p-a := Nat.div_mul_le_self _ _
  have hi : p-a<(block a c p+1)*c := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ pos
  omega

theorem separated {p r a c b N : Nat} (pos : 0<c) (lo : a≤p) (top : r≤N)
    (size : r < a+(b+1)*c) (lt : block a c p < block a c r) :
    output (probes N a c b) p ≠ output (probes N a c b) r := by
  let i := block a c p
  let j := block a c r
  have step : (i+1)*c≤j*c := Nat.mul_le_mul_right c lt
  have ordered : p < a+(i+1)*c := (inside pos lo).2
  have lower : a≤r := by
    by_cases h : a≤r
    · exact h
    have zero : block a c r=0 := by unfold block;rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_div]
    omega
  have s : a+j*c≤r := (inside pos lower).1
  have enough : i < b := by
    apply Classical.byContradiction
    intro miss
    have t := Nat.mul_le_mul_right c (by omega : b+1≤i+1)
    omega
  let t := a+(i+1)*c-1
  have mem : t∈probes N a c b :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,List.mem_range.mpr enough,rfl⟩,
      decide_eq_true (by unfold t;omega)⟩
  intro eq
  have diff := (flip_iff p r t).mpr (by unfold t;omega)
  exact diff ((same_output _ _ _).mp eq _ mem)

theorem bucket {p r a c b N : Nat} (pos : 0<c) (pl : a≤p) (ph : p≤N)
    (ps : p < a+(b+1)*c) (rl : a≤r) (rh : r≤N) (rs : r < a+(b+1)*c)
    (eq : output (probes N a c b) p = output (probes N a c b) r) :
    block a c p=block a c r := by
  rcases Nat.lt_trichotomy (block a c p) (block a c r) with lt|same|gt
  · exact (separated pos pl rh rs lt eq).elim
  · exact same
  · exact (separated pos rl ph ps gt eq.symm).elim

theorem works (bs : List Nat) {N a : Nat} {live : Nat → Prop}
    (fits : Endings N a (capacity bs) live) : Solves N bs live := by
  induction bs generalizing live a with
  | nil =>
    rw [Solves]
    intro x y hx hy
    have p := fits x hx
    have r := fits y hy
    rw [capacity] at p r
    omega
  | cons b bs ih =>
    let c := capacity bs
    rw [Solves]
    refine ⟨probes N a c b,(legal _ _ _ _).1,(legal _ _ _ _).2,?_⟩
    intro p h
    apply ih (a:=a+block a c p*c)
    rintro r ⟨hr,t⟩
    obtain ⟨up,l,s⟩ := fits p h
    obtain ⟨ur,ll,ss⟩ := fits r hr
    have eq := bucket (positive bs) ll ur (by exact ss : r < a+(b+1)*capacity bs)
      l up s t
    have v := inside (positive bs) ll
    change r≤N ∧ a+block a c p*c≤r ∧ r < a+block a c p*c+c
    rw [eq,Nat.succ_mul] at v
    unfold c
    omega

theorem capacity_iff (N : Nat) (bs : List Nat) :
    Universal N bs ↔ N+1≤capacity bs := by
  refine ⟨necessary,?_⟩
  intro h
  exact works bs (a:=0) (by intro p hp;change p≤N at hp;omega)

end DrawBatches
