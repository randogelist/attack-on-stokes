import RoyalCourtWOB.Spine.Basic

/-!
BX02. Finite rational counts. Each finite set of digits may use its own
finite probability space. No measure on infinite products is an input.
-/

namespace RoyalCourtWOB.ProductModel

set_option autoImplicit false

def Often (p : ℕ → Prop) : Prop := ∀ k : ℕ, ∃ n ≥ k, p n

theorem Often.mono {p q : ℕ → Prop} (hp : Often p) (h : ∀ n, p n → q n) :
    Often q := by
  intro k
  obtain ⟨n,hn,hm⟩ := hp k
  exact ⟨n,hn,h n hm⟩

theorem Often.from_index {p : ℕ → Prop} (hp : Often p) (k : ℕ) :
    Often (fun n => k ≤ n ∧ p n) := by
  intro l
  obtain ⟨n,hn,hm⟩ := hp (max k l)
  exact ⟨n,le_trans (le_max_right _ _) hn,le_trans (le_max_left _ _) hn,hm⟩

theorem eventually_absent {p : ℕ → Prop} (h : ¬ Often p) :
    ∃ k, ∀ n ≥ k, ¬ p n := by
  by_contra hn
  apply h
  intro k
  by_contra hno
  exact hn ⟨k,fun n hnk hp => hno ⟨n,hnk,hp⟩⟩

theorem often_finite {α : Type} [Fintype α] {p : α → ℕ → Prop}
    (h : Often (fun n => ∃ j, p j n)) : ∃ j, Often (p j) := by
  classical
  by_contra hf
  have hb : ∀ j, ∃ k, ∀ n ≥ k, ¬ p j n :=
    fun j => eventually_absent (fun hj => hf ⟨j,hj⟩)
  choose u hu using hb
  obtain ⟨n,hn,j,hj⟩ := h (Finset.univ.sup u)
  exact hu j n (le_trans (Finset.le_sup (f := u) (Finset.mem_univ j)) hn) hj

structure Weights (m : ℕ) where
  w : Fin m → ℚ
  nonneg : ∀ i, 0 ≤ w i
  total : (∑ i, w i) = 1

variable {m : ℕ}

def Weights.mean (W : Weights m) (x : Fin m → ℚ) : ℚ := ∑ i, W.w i * x i

theorem Weights.mean_mul (W : Weights m) (x : Fin m → ℚ) (z : ℚ) :
    W.mean (fun i => x i * z) = W.mean x * z := by
  unfold Weights.mean
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem Weights.mul_mean (W : Weights m) (x : Fin m → ℚ) (z : ℚ) :
    W.mean (fun i => z * x i) = z * W.mean x := by
  unfold Weights.mean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Two independent samples of the same variable, conditional on one
fixed assignment of all remaining variables. -/
theorem Weights.duplicate (W : Weights m) (x : Fin m → ℚ) :
    W.mean (fun i => W.mean (fun j => x i * x j)) = (W.mean x)^2 := by
  have h : (fun i => W.mean (fun j => x i * x j)) =
      (fun i => x i * W.mean x) := funext (fun i => W.mul_mean x (x i))
  rw [h, W.mean_mul, pow_two]

theorem Weights.mean_square (W : Weights m) (x : Fin m → ℚ) :
    (W.mean x)^2 ≤ W.mean (fun i => (x i)^2) := by
  let z := W.mean x
  have lin : ∀ i, W.w i * (2*z*x i - z^2) = 2*z*(W.w i*x i) - W.w i*z^2 := by
    intro i
    ring
  calc
    (W.mean x)^2 = ∑ i, W.w i * (2*z*x i - z^2) := by
      simp_rw [lin]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, W.total]
      change z^2 = 2*z*z - 1*z^2
      ring
    _ ≤ W.mean (fun i => (x i)^2) := by
      unfold Weights.mean
      refine Finset.sum_le_sum ?_
      intro i _
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x i - z)]) (W.nonneg i)

/-- Subprobability weights allow discarded cells. -/
def Cover (u : ℚ) (v : Fin m → ℚ) : Prop :=
  ∃ w : Fin m → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧ u ≤ ∑ i, w i * v i

theorem Cover.pick {u c : ℚ} {v : Fin m → ℚ} (h : Cover u v)
    (hc : 0 ≤ c) (hu : c < u) : ∃ i, c ≤ v i := by
  obtain ⟨w,hw,ht,hv⟩ := h
  by_contra hn
  apply (not_le_of_gt hu)
  calc
    u ≤ ∑ i, w i * v i := hv
    _ ≤ ∑ i, w i * c := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge (fun hci => hn ⟨i,hci⟩)).le (hw i)
    _ = (∑ i, w i) * c := by rw [Finset.sum_mul]
    _ ≤ 1*c := mul_le_mul_of_nonneg_right ht hc
    _ = c := one_mul _

/-- Each row of x fixes the shared variables. The columns vary the
selected cylinder. The cell counts after rejecting equal prefixes
cover the double-sample count less the collision bound. -/
def SplitTable (p ε : ℚ) (v : Fin m → ℚ) : Prop :=
  ∃ (l r : ℕ) (W : Weights l) (V : Weights r) (x : Fin l → Fin r → ℚ),
    p = W.mean (fun i => V.mean (x i)) ∧
      Cover (W.mean (fun i => V.mean (fun j => V.mean (fun k => x i j * x i k))) - ε) v

theorem BX02_split {δ p : ℚ} {v : Fin m → ℚ} (hd : 0 < δ) (hp : δ ≤ p)
    (h : SplitTable p (δ^2/2) v) : ∃ i, δ^2/4 ≤ v i := by
  obtain ⟨l,r,W,V,x,hx,hc⟩ := h
  have heq : (fun i => V.mean (fun j => V.mean (fun k => x i j * x i k))) =
      (fun i => (V.mean (x i))^2) := funext (fun i => V.duplicate (x i))
  rw [heq] at hc
  apply hc.pick (c := δ^2/4) (by positivity)
  have he := W.mean_square (fun i => V.mean (x i))
  rw [← hx] at he
  nlinarith [sq_pos_of_pos hd, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p + δ by linarith)]

/-- A common finite sample table for each finite list of digits.
The only size bound needed is the diagonal bound. -/
structure Moments where
  mass : ℕ → ℚ
  joint : ℕ → ℕ → ℚ
  diag : ∀ n, joint n n ≤ 1
  table : ∀ s : Finset ℕ, ∃ (l : ℕ) (W : Weights l) (x : ℕ → Fin l → ℚ),
    (∀ n ∈ s, mass n = W.mean (x n)) ∧
    ∀ n ∈ s, ∀ k ∈ s, joint n k = W.mean (fun i => x n i * x k i)

namespace Moments

variable (M : Moments)

theorem symm (n k : ℕ) : M.joint n k = M.joint k n := by
  obtain ⟨l,W,x,_,hj⟩ := M.table {n,k}
  rw [hj n (by simp) k (by simp), hj k (by simp) n (by simp)]
  exact congrArg W.mean (funext (fun i => mul_comm (x n i) (x k i)))

theorem second_moment (s : Finset ℕ) :
    (∑ n ∈ s, M.mass n)^2 ≤ ∑ n ∈ s, ∑ k ∈ s, M.joint n k := by
  obtain ⟨l,W,x,hm,hj⟩ := M.table s
  let Y : Fin l → ℚ := fun i => ∑ n ∈ s, x n i
  have h₁ : (∑ n ∈ s, M.mass n) = W.mean Y := by
    calc
      _ = ∑ n ∈ s, W.mean (x n) := Finset.sum_congr rfl hm
      _ = _ := by
        unfold Weights.mean
        rw [Finset.sum_comm]
        simp only [Y, Finset.mul_sum]
  have h₂ : (∑ n ∈ s, ∑ k ∈ s, M.joint n k) = W.mean (fun i => (Y i)^2) := by
    calc
      _ = ∑ n ∈ s, ∑ i, W.w i * (x n i * Y i) := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        calc
          _ = ∑ k ∈ s, W.mean (fun i => x n i * x k i) := Finset.sum_congr rfl (hj n hn)
          _ = _ := by
            unfold Weights.mean
            rw [Finset.sum_comm]
            simp only [Y, Finset.mul_sum]
      _ = _ := by
        unfold Weights.mean
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        exact congrArg (fun z : ℚ => W.w i * z) (pow_two (Y i)).symm
  rw [h₁,h₂]
  exact W.mean_square Y

private theorem sparse_family {p : ℕ → Prop} {r : ℚ} (hp : Often p)
    (h : ∀ n, p n → ¬ Often (fun k => p k ∧ r ≤ M.joint n k)) (m : ℕ) :
    ∃ s : Finset ℕ, s.card = m ∧ (∀ n ∈ s, p n) ∧
      ∀ n ∈ s, ∀ k ∈ s, n ≠ k → M.joint n k ≤ r := by
  have hb : ∀ n, ∃ u : ℕ, n < u ∧ (p n → ∀ k ≥ u, p k → M.joint n k ≤ r) := by
    intro n
    by_cases hn : p n
    · obtain ⟨u,hu⟩ := eventually_absent (h n hn)
      refine ⟨max (n+1) u, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), ?_⟩
      intro _ k hk hpk
      exact (lt_of_not_ge (fun hr => hu k (le_trans (le_max_right _ _) hk) ⟨hpk,hr⟩)).le
    · exact ⟨n+1,Nat.lt_succ_self n,fun hpn => (hn hpn).elim⟩
  choose u hu using hb
  induction m with
  | zero => exact ⟨∅,by simp⟩
  | succ m ih =>
    obtain ⟨s,hs,hm,ht⟩ := ih
    obtain ⟨k,hk,hpk⟩ := hp (s.sup u)
    have hle : ∀ n ∈ s, u n ≤ k := fun n hn => le_trans (Finset.le_sup (f := u) hn) hk
    have hnot : k ∉ s := fun hmem => not_lt_of_ge (hle k hmem) (hu k).1
    have hrow : ∀ n ∈ s, M.joint n k ≤ r :=
      fun n hn => (hu n).2 (hm n hn) k (hle n hn) hpk
    refine ⟨insert k s,by simp [hnot,hs],?_,?_⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact hpk
      · exact hm n hn
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with hik | his
      · rcases Finset.mem_insert.mp hj with hjk | hjs
        · exact (hij (hik.trans hjk.symm)).elim
        · rw [hik, M.symm]
          exact hrow j hjs
      · rcases Finset.mem_insert.mp hj with hjk | hjs
        · rw [hjk]
          exact hrow i his
        · exact ht i his j hjs hij

private theorem row_bound {r : ℚ} (hr : 0 ≤ r) (s : Finset ℕ) (n : ℕ) (hn : n ∈ s)
    (h : ∀ k ∈ s, n ≠ k → M.joint n k ≤ r) :
    (∑ k ∈ s, M.joint n k) ≤ 1 + (s.card : ℚ)*r := by
  calc
    _ ≤ ∑ k ∈ s, ((if n = k then (1:ℚ) else 0) + r) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      by_cases he : n = k
      · subst k
        simpa using le_trans (M.diag n) (le_add_of_nonneg_right hr)
      · simpa only [if_neg he,zero_add] using h k hk he
    _ = _ := by simp [Finset.sum_add_distrib, hn, nsmul_eq_mul]

theorem frequent_pair {p : ℕ → Prop} {δ : ℚ} (hd : 0 < δ) (hp : Often p)
    (hm : ∀ n, p n → δ ≤ M.mass n) :
    ∃ n, p n ∧ Often (fun k => p k ∧ δ^2/2 ≤ M.joint n k) := by
  by_contra hn
  obtain ⟨m,hm'⟩ := exists_nat_gt (2 / δ^2)
  have hbad : ∀ n, p n → ¬ Often (fun k => p k ∧ δ^2/2 ≤ M.joint n k) :=
    fun n hpn h => hn ⟨n,hpn,h⟩
  obtain ⟨s,hs,hin,hlo⟩ := M.sparse_family hp hbad m
  have hδ : (m:ℚ)*δ ≤ ∑ n ∈ s, M.mass n := by
    have hsum : (∑ _n ∈ s, δ) ≤ ∑ n ∈ s, M.mass n :=
      Finset.sum_le_sum (fun n h => hm n (hin n h))
    simpa [hs,nsmul_eq_mul] using hsum
  have hpos : 0 < (m:ℚ) := lt_trans (by positivity) hm'
  have hu : (∑ n ∈ s, ∑ k ∈ s, M.joint n k) ≤ (m:ℚ)*(1+(m:ℚ)*(δ^2/2)) := by
    calc
      _ ≤ ∑ _n ∈ s, (1+(s.card:ℚ)*(δ^2/2)) :=
        Finset.sum_le_sum (fun n h => M.row_bound (by positivity) s n h (hlo n h))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hs]
  have hl : ((m:ℚ)*δ)^2 ≤ (m:ℚ)*(1+(m:ℚ)*(δ^2/2)) :=
    le_trans (pow_le_pow_left₀ (by positivity) hδ 2) (le_trans (M.second_moment s) hu)
  have hbig := (div_lt_iff₀ (sq_pos_of_pos hd)).mp hm'
  nlinarith only [hl, mul_lt_mul_of_pos_left hbig hpos]

end Moments

/-- Selection inside a finite partition of the event at a fixed digit.
The predicate ok records which children actually force that digit. -/
theorem BX02 (M : Moments) {p : ℕ → Prop} {δ : ℚ} (hd : 0 < δ)
    (hp : Often p) (hm : ∀ n, p n → δ ≤ M.mass n)
    (v : ℕ → ℕ → ℚ) (ok : ℕ → ℕ → Prop)
    (boxes : ∀ n, ∃ (l : ℕ) (t : Fin l → ℕ), (∀ j, ok n (t j)) ∧
      ∀ k, Cover (M.joint n k) (fun j => v (t j) k)) :
    ∃ n, p n ∧ ∃ t, ok n t ∧ Often (fun k => p k ∧ δ^2/4 ≤ v t k) := by
  obtain ⟨n,hn,hf⟩ := M.frequent_pair hd hp hm
  obtain ⟨l,t,ht,hv⟩ := boxes n
  have hex : Often (fun k => ∃ j, p k ∧ δ^2/4 ≤ v (t j) k) := by
    apply hf.mono
    rintro k ⟨hk,hb⟩
    obtain ⟨j,hj⟩ := (hv k).pick (c := δ^2/4) (by positivity)
      (by nlinarith [sq_pos_of_pos hd])
    exact ⟨j,hk,hj⟩
  obtain ⟨j,hj⟩ := often_finite (p := fun j k => p k ∧ δ^2/4 ≤ v (t j) k) hex
  exact ⟨n,hn,t j,ht j,hj⟩

end RoyalCourtWOB.ProductModel
