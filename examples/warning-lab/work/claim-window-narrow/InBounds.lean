import LastStrip
namespace Window.Narrow
open Window.K Window.Warning

def extras (k d N : ℕ) := (active k d).flatMap (fresh k d N)
def closedLedger (k d N : ℕ) := ledger k d ++ extras k d N

theorem is_fresh (k d N r n : ℕ) :
    n∈fresh k d N r ↔ ∃ i, k+1 ≤ i ∧ i < N ∧ n=r+2^d*i := by
  rw [fresh,List.mem_map]
  constructor
  · rintro ⟨i,mem,rfl⟩
    have := List.mem_range.mp mem
    exact ⟨k+1+i,by omega,by omega,rfl⟩
  · rintro ⟨i,lo,hi,rfl⟩
    exact ⟨i-(k+1),List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le lo]⟩

theorem bounded {k N : ℕ} (hk : 0<k) (fits : k+1≤N) (d n : ℕ)
    (mem : n∈closedLedger k d N) : n<2^d*N := by
  rcases List.mem_append.mp mem with h|h
  · exact (limited hk _ _ h).trans_le (Nat.mul_le_mul_left _ fits)
  obtain ⟨r,a,x⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,lt,rfl⟩ := (is_fresh _ _ _ _ _).mp x
  have top := Nat.mul_le_mul_left (2^d) (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at top
  have := active_lt hk a
  omega

theorem part_of_batch {k N : ℕ} (short : N≤2*(k+1)) (d r : ℕ) :
    List.Sublist (fresh k d N r) (added k d r) := by
  rw [fresh,added]
  exact (List.range_sublist.mpr (by omega)).map _

theorem subset_next {k N : ℕ} (short : N≤2*(k+1)) (d : ℕ) :
    List.Sublist (closedLedger k d N) (ledger k (d+1)) := by
  rw [closedLedger,ledger,ledger,request,here_full,batch_rows,extras]
  apply List.Sublist.append_left
  induction active k d with
  | nil => exact List.Sublist.refl _
  | cons r rs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (part_of_batch short d r).append ih

theorem in_once {k N : ℕ} (hk : 0<k) (short : N≤2*(k+1)) (d : ℕ) :
    (closedLedger k d N).Nodup := (once hk (d+1)).sublist (subset_next short d)

theorem flag_same {k d N : ℕ} {g : ℕ → Bool}
    (agree : ∀ n∈extras k d N, bell k n=g n) :
    (full k d).flatMap (finish k d N g) =
    (full k d).flatMap (finish k d N (bell k)) := by
  unfold full
  apply List.flatMap_congr
  intro c hc
  obtain ⟨r,a,rfl⟩ := List.mem_map.mp hc
  have eq : (fresh k d N r).map g=(fresh k d N r).map (bell k) :=
    List.map_congr_left fun n mem => (agree n (List.mem_flatMap.mpr ⟨_,a,mem⟩)).symm
  simp only [finish,flags,strip,eq]

theorem closed_replay {k d N : ℕ} {f : ℕ → Tag} {g : ℕ → Bool}
    (regular : ∀ n∈ledger k d, sample k n=f n)
    (one : ∀ n∈extras k d N, bell k n=g n) :
    sealedRead k d N f g=inside k d N := by
  have eq := (replay (d:=d) (f:=sample k) regular).1
  simp only [inside,sealedRead,eq,here_full,flag_same one]

theorem extra_size (k d N : ℕ) : (extras k d N).length=(N-(k+1))*(active k d).length := by
  rw [extras]
  induction active k d with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp [fresh,Nat.add_comm]

end Window.Narrow
