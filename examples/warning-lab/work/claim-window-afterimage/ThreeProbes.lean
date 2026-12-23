import QuadraticLift
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

structure Plan where
  k : ℕ
  w : ℕ
  xs : List ℕ
  u : ℕ
  v : ℕ
  m : ℕ
  E : ℕ
  deriving Repr

def Plan.S (p : Plan) := p.xs.toFinset

def off (xs : List ℕ) (x : ℕ) := (xs.map fun i => i-x).prod

variable {xs : List ℕ} {p : Plan} {x i h b v : ℕ} {Q T : R[X]}

theorem off_cast (unique : xs.Nodup) (low : ∀ i∈xs, x≤ i) :
    (rootsAt xs.toFinset).eval (x:R)=(-1:R)^xs.length*(off xs x:R) := by
  rw [product_at,off,←List.prod_toFinset _ unique,Nat.cast_prod]
  calc
    _ = ∏ j ∈ xs.toFinset, (-1:R)*((j-x:ℕ):R) := by
      apply prod_congr rfl
      intro j hj
      rw [Nat.cast_sub (low _ (List.mem_toFinset.mp hj))];ring
    _ = _ := by rw [Finset.prod_mul_distrib,prod_const,List.toFinset_card_of_nodup unique]

def Probe (p : Plan) (h j : ℕ) :=
  ¬2^(h+1) ∣ off p.xs j ∧
  let F := p.k.factorial*(along j p.k).2
  let value := off p.xs j * val p.u p.v j
  let m := 2^(p.m+1+h)
  if Even p.xs.length then F≡value [MOD m] else m∣F+value

instance (p : Plan) (h j : ℕ) : Decidable (Probe p h j) := by
  unfold Probe;infer_instance

theorem probe_close (unique : p.xs.Nodup) (low : ∀ i∈p.xs, x≤ i) (q : Probe p h x) :
    (2:R)^(p.m+1+h)∣(reports p.k).eval (x:R)-
      (rootsAt p.S).eval (x:R)*form p.u p.v (x:R) := by
  rw [reports_at,Plan.S,off_cast unique low,←cast_val, mul_assoc,←Nat.cast_mul]
  have test := q.2
  dsimp only at test
  rw [along_exact] at test
  by_cases pa : Even p.xs.length
  · rw [pa.neg_one_pow,one_mul,cast_same]
    rwa [ite_eq_left pa] at test
  · rw [(Nat.not_even_iff_odd.mp pa).neg_one_pow,neg_one_mul,sub_neg_eq_add,
      ←Nat.cast_add,cast_dvd]
    rwa [ite_eq_right pa] at test

theorem observed (unique : p.xs.Nodup) (low : ∀ i∈p.xs, x≤ i) (q : Probe p h x)
    (enough : p.m+1+h≤p.E)
    (split : reports p.k=rootsAt p.S*Q+C (2^p.E)*T) :
    (2:R)^(p.m+1)∣Q.eval (x:R)-form p.u p.v x := by
  have d := probe_close unique low q
  rw [split,eval_add,eval_mul,eval_mul,eval_C,add_sub_right_comm,←mul_sub] at d
  have e := (dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow (2:R) enough)
    (T.eval (x:R)))).mp d
  rw [Plan.S,off_cast unique low,mul_assoc,pow_add (2:R) (p.m+1)] at e
  have one : IsUnit ((-1:R)^p.xs.length) := (isUnit_one.neg).pow _
  have u := (one.dvd_mul_left).mp e
  obtain ⟨f,F⟩ := small_dvd _ _ q.1
  have nz : (off p.xs x:R)≠0 := by
    rw [Nat.cast_ne_zero]
    exact fun z => q.1 (by rw [z];exact dvd_zero _)
  rw [mul_comm,F,mul_assoc] at u
  exact dvd_trans (dvd_mul_left _ _) ((mul_dvd_mul_iff_left nz).mp u)

def Proof (p : Plan) (b v h : ℕ) :=
  HasDepth p.k.factorial p.w ∧
  p.xs.length+2=p.k ∧ p.xs.Nodup ∧ p.E+v=b+p.w ∧
  p.m+1+h≤p.E ∧
  p.xs.all (fun j => decide (2≤j ∧ Pass p.k b v j p.xs))=true ∧
  ∀ j : Fin 3, Probe p h j.val

instance (p : Plan) (b v h : ℕ) : Decidable (Proof p b v h) := by
  unfold Proof HasDepth;infer_instance

structure Fits (p : Plan) (Q T : R[X]) : Prop where
  fact : HasDepth p.k.factorial p.w
  approx : Approx Q p.u p.v p.m
  split : reports p.k=rootsAt p.S*Q+C (2^p.E)*T

theorem Proof.fits (a : Proof p b v h) : ∃ Q T, Fits p Q T := by
  obtain ⟨fact,deg,uniq,eq,high,nodes,three⟩ := a
  have checks (i) (hi : i∈p.S) : 2≤ i ∧ Pass p.k b v i p.xs :=
    of_decide_eq_true ((List.all_eq_true.mp nodes) _ (List.mem_toFinset.mp hi))
  have cost (i) (hi : i∈p.S) : differences p.S i∣(2:R)^v :=
    dvd_trans (pay_price uniq i) (small_dvd _ _ (checks _ hi).2.2)
  have paid (i) (hi : i∈p.S) :=
    scaled_value fact.1 eq ((clears_iff ..).mp (checks _ hi).2.1)
  obtain ⟨Q,f,dq,e⟩ := error_split p.S _ cost paid (by
    rw [(reports_monic _).2,Plan.S,List.toFinset_card_of_nodup uniq,deg])
  have link := sub_eq_iff_eq_add.mp e
  exact ⟨Q,adjust p.S f,fact,recover dq (fun j l => observed uniq
    (fun i hi => l.trans (checks _ (List.mem_toFinset.mpr hi)).1) (three ⟨j,by omega⟩) high link),link⟩

end Window.Spill
