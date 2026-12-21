import MiddleDates
import WindowDeal

/- Use the earlier one-date construction where every affected group
   sees enough changes to overwrite the additional date slots. -/
noncomputable section
namespace Align
open Watch GapWord Calendar WindowPeriod MiddleDates Finset
variable {n k c b : ℕ} {p q : Word}

/-- b extra dates beyond the single date already on the screen. -/
def full (h k b : ℕ) := ∀ d, 2≤d → d<h → d∣h → (b+2)*d≤k

theorem cut (g : full (n+2) k b) :
    ∃ c, c≤k ∧ late (n+2) c ∧
      ∀ d, 2≤d → d<n+2 → d∣n+2 → c+b*d≤k := by
  let z := k/(b+2)
  have lower (d : ℕ) (l : 2≤d) (u : d<n+2) (m : d∣n+2) : d≤z :=
    (Nat.le_div_iff_mul_le (by omega : 0<b+2)).mpr
      ((Nat.mul_comm d _).le.trans (g d l u m))
  have h : (b+2)*z≤k := Nat.mul_div_le _ _
  rw [Nat.add_mul] at h
  exact ⟨2*z,by omega,fun d l u m => Nat.mul_le_mul_left _ (lower d l u m),
    fun d l u m => by have := Nat.mul_le_mul_left b (lower d l u m);omega⟩

theorem common (eq : tag (n-c) p=tag (n-c) q)
    (l : k≤n) (v : c≤k) : inside n k c p=inside n k c q := by
  have e := congrArg Prod.fst eq
  change p.take (n-c)=q.take (n-c) at e
  have y := congrArg (List.drop (n-k)) e
  rwa [List.drop_take,List.drop_take,show n-c-(n-k)=k-c by omega] at y

theorem split_record (t : p.length=n) (len : q.length=n)
    (l : k≤n) (v : c≤k) (e : tag (n-c) p=tag (n-c) q)
    (room : b≤changes (inside n k c p)) :
    record (b+1) (n-k) p=record (b+1) (n-k) q := by
  have eq := common e l v
  rw [tag,tag,Prod.mk.injEq] at e
  have x := congrArg (List.take (n-k)) e.1
  rw [List.take_take,List.take_take,min_eq_left (by omega)] at x
  have f : ∀ r : Word, r.drop (n-k)=inside n k c r ++ r.drop (n-c) := by
    intro r
    have m := List.take_append_drop (k-c) (r.drop (n-k))
    rw [List.drop_drop,show n-k+(k-c)=n-c by omega] at m
    exact m.symm
  rw [records]
  refine ⟨x,?_⟩
  rw [f p,f q,← eq]
  exact more (by simp [t,len]) ((one_date _ _).mpr e.2) _ (by omega)

theorem busy {e : Bool} (t : p.length=n) (l : k≤n) (v : c≤k)
    (width : ∀ d, 2≤d → d<n+2 → d∣n+2 → c+b*d≤k)
    (a : Partners.repeated n e p) : b≤changes (inside n k c p) := by
  obtain ⟨s,m,r,d⟩ := fundamental a
  exact enough t l v s m (by omega) (width _ r s.isLt d)

end Align
