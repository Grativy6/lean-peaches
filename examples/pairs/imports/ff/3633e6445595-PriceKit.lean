import Twelfth
import OneLamp

/- Room A. Let the precision of the public reading differ from
   the precision owed on restart. The proof follows Cover.given_iff,
   choosing a compatible start for each reachable phase. -/
noncomputable section
namespace PriceKit
open Window.K Window.Warning Window.Warning.Lift Window.Binary Window.Cover Finset
open scoped Classical

def phases (A : ℕ → Prop) (q : ℕ) :=
  (range q).filter fun r => ∃ n, A n ∧ n%q=r
def tells {T : Type} (g : ℕ → ℕ → T) (q : ℕ) :=
  ∀ u v, g u=g v ↔ u%q=v%q
def can {T : Type} (A : ℕ → Prop) (g : ℕ → ℕ → T) (c : ℕ) :=
  ∃ save : ℕ → Fin (2^c), ∃ read : Fin (2^c) → ℕ → T, ∀ n, A n → read (save n)=g n
def lights (k d n t : ℕ) := OneLamp.signal OneLamp.zeroLamp k d (n+t)
def cost (k b d y c : ℕ) := can (Slice k b y) (Trace k d) c
def glow (k b d y c : ℕ) := can (Slice k b y) (lights k d) c
def possible (k b d y : ℕ) := phases (Slice k b y) (span k d)

theorem mem {A : ℕ → Prop} {q r : ℕ} (hq : 0<q) :
    r ∈ phases A q ↔ ∃ n, A n ∧ n%q=r := by
  rw [phases,mem_filter,mem_range]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨n,_,rfl⟩ := h
  exact Nat.mod_lt n hq

theorem measure {T : Type} [Inhabited T] (A : ℕ → Prop) (g : ℕ → ℕ → T) (q c : ℕ)
    (pos : 0<q) (h : tells g q) : can A g c ↔ (phases A q).card ≤ 2^c := by
  let s := phases A q
  rw [← Fintype.card_coe s,← Fintype.card_fin (2^c)]
  constructor
  · rintro ⟨save,read,R⟩
    have inp (i : s) : ∃ n, A n ∧ n%q=i.val := (mem pos).mp i.property
    choose n ok val using inp
    apply Fintype.card_le_of_injective (fun i : s => save (n i))
    intro i j eq
    have same := (R (n i) (ok i)).symm.trans ((congrArg read eq).trans (R (n j) (ok j)))
    exact Subtype.ext ((val i).symm.trans (((h _ _).mp same).trans (val j)))
  · intro size
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
    let code (n : ℕ) : Fin (2^c) :=
      if e : n%q ∈ s then f ⟨n%q,e⟩ else ⟨0,Nat.two_pow_pos _⟩
    refine ⟨code,Function.extend f (fun i : s => g i.val) (fun _ _ => default),?_⟩
    intro n inp
    have ok : n%q ∈ s := (mem pos).mpr ⟨n,inp,rfl⟩
    unfold code
    rw [dite_eq_left ok,Function.Injective.extend_apply f.injective]
    exact (h _ _).mpr (Nat.mod_mod _ _)

theorem full_period (k d : ℕ) (p : 0<k) : tells (Trace k (d+1)) (span k (d+1)) :=
  fun n r => trace_iff _ _ _ n r (top k p).1 (top k p).2

theorem glow_period (k d : ℕ) (p : 0<k) : tells (lights k (d+1)) (span k (d+1)) := by
  intro n r
  exact Iff.trans (show lights k (d+1) n=lights k (d+1) r ↔
      OneLamp.same (OneLamp.signal OneLamp.zeroLamp k (d+1)) n r from
      ⟨fun h => congrFun h,fun h => funext h⟩)
    ((OneLamp.test_iff k d OneLamp.zeroLamp p).mpr (OneLamp.zero_on d) n r)

theorem cost_iff (k b d y c : ℕ) (p : 0<k) :
    cost k b (d+1) y c ↔ (possible k b (d+1) y).card ≤ 2^c :=
  measure _ _ _ _ (Nat.two_pow_pos _) (full_period k d p)

theorem glow_iff (k b d y c : ℕ) (p : 0<k) :
    glow k b (d+1) y c ↔ cost k b (d+1) y c :=
  (measure _ _ _ _ (Nat.two_pow_pos _) (glow_period k d p)).trans (cost_iff k b d y c p).symm

theorem diagonal (k b y : ℕ) (p : 0<k) : possible k b b y=Window.Cover.rows k b y := by
  ext r
  rw [possible,mem (show 0 < span k b from Nat.two_pow_pos _),mem_rows]
  constructor
  · rintro ⟨n,h,rfl⟩
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _),stable_slice _ _ _ p _ h _ (Nat.mod_mod _ _).symm⟩
  · rintro ⟨a,h⟩
    exact ⟨r,h,Nat.mod_eq_of_lt a⟩
end PriceKit
