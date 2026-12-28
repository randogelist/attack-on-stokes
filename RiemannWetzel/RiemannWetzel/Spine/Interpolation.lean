import RiemannWetzel.Spine.Common

/-!
BX07–09. Real-root stability, one Hermite adjustment, and countable fusion.

The inputs interface with the product construction through `LocalBlock` and
`JetContinuity`. No closedness of the Gaussian rationals is used.
-/

noncomputable section

open Set Filter Topology

namespace RiemannWetzel
set_option autoImplicit false

section RootStability

open Polynomial

/-- An isolated simple crossing in each of a disjoint family of intervals.
The polynomial `base` is the movable monic part of the current product. -/
structure RootBlock where
  size : ℕ
  base : ℝ[X]
  mask : ℝ[X]
  monic : base.Monic
  degree : base.natDegree = size
  room : mask.natDegree + 1 < size
  lo : Fin size → ℝ
  hi : Fin size → ℝ
  ordered : ∀ i, lo i ≤ hi i
  separated : Pairwise (fun i j => Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j) (hi j)))
  crossing : ∀ i, base.eval (lo i) * base.eval (hi i) < 0

def RootBlock.adjust (B : RootBlock) (t : ℝ × ℝ) : ℝ[X] :=
  B.base + B.mask * (C t.1 + C t.2 * X)

/-- The roots are the negatives of the new movable squared ordinates. -/
def RootBlock.Factors (B : RootBlock) (t : ℝ × ℝ) (r : Fin B.size → ℝ) : Prop :=
  (∀ i, r i ∈ Ioo (B.lo i) (B.hi i)) ∧
  B.adjust t = ∏ i, (X - C (r i))

private theorem interval_root {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (h : p.eval a * p.eval b < 0) : ∃ t ∈ Ioo a b, p.eval t = 0 := by
  rcases mul_neg_iff.mp h with h | h
  · exact intermediate_value_Ioo' hab p.continuousOn ⟨h.2, h.1⟩
  · exact intermediate_value_Ioo hab p.continuousOn ⟨h.1, h.2⟩

private theorem factor_of_crossings (B : RootBlock) (t : ℝ × ℝ)
    (h : ∀ i, (B.adjust t).eval (B.lo i) * (B.adjust t).eval (B.hi i) < 0) :
    ∃ r, B.Factors t r := by
  classical
  have hd : (B.mask * (C t.1 + C t.2 * X)).natDegree < B.base.natDegree := by
    have ha : (C t.1 + C t.2 * X : ℝ[X]).natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le
      · simp
      · exact (natDegree_mul_le (p := C t.2) (q := X)).trans (by simp)
    rw [B.degree]
    exact lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add le_rfl ha)) B.room
  have hm : (B.adjust t).Monic := B.monic.add_of_left (degree_lt_degree hd)
  have he : (B.adjust t).natDegree = B.size :=
    (natDegree_add_eq_left_of_natDegree_lt hd).trans B.degree
  choose r hr hz using (fun i => interval_root (B.ordered i) (h i))
  have hi : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (B.separated hne) (hr i) (hij.symm ▸ hr j)
  refine ⟨r, hr, ?_⟩
  have hdiv : (∏ i, (X - C (r i))) ∣ B.adjust t :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
      (fun i => dvd_iff_isRoot.mpr (hz i))
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C r Finset.univ) hm hdiv
  rw [he, natDegree_prod_of_monic Finset.univ (fun i => X - C (r i))
    (fun i _ => monic_X_sub_C (r i))]
  simp

/-- BX07. All parameters in a whole neighborhood of the origin admit a
factorization, with no change of leading coefficient. -/
theorem bx07 (B : RootBlock) :
    ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∃ r, B.Factors t r := by
  have heval (a : ℝ) : Continuous (fun t => (B.adjust t).eval a) := by
    simp only [RootBlock.adjust, eval_add, eval_mul, eval_C, eval_X]
    fun_prop
  have hcross : ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∀ i,
      (B.adjust t).eval (B.lo i) * (B.adjust t).eval (B.hi i) < 0 := by
    refine Filter.eventually_all.mpr fun i => ?_
    have hc := (heval (B.lo i)).mul (heval (B.hi i))
    exact (hc.tendsto 0).eventually
      (gt_mem_nhds (by simpa [RootBlock.adjust] using B.crossing i))
  exact hcross.mono (fun t ht => factor_of_crossings B t ht)

end RootStability

section Approximation

/-- Exactly the three admissible real-linear images in the one-node step.
In the complex case the two directions are independent. -/
def AdmissibleDirections (y c x : ℂ) : Prop :=
  c ≠ 0 ∧ (x.im ≠ 0 ∨ (y.im = 0 ∧ c.im = 0) ∨ (y.re = 0 ∧ c.re = 0))

private theorem nearby_rationals {a b : ℝ} {Q : ℝ × ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 (a, b), Q t) :
    ∃ p q : ℚ, Q ((p : ℝ), (q : ℝ)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (show a < a + ε by linarith)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show b < b + ε by linarith)
  refine ⟨p, q, hball ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
  constructor <;> constructor <;> linarith

private theorem nearby_rational {a : ℝ} {Q : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 a, Q t) : ∃ p : ℚ, Q (p : ℝ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (show a < a + ε by linarith)
  refine ⟨p, hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The target is chosen *after* obtaining an open neighborhood of feasible
real parameters. This lemma makes no large-value interpolation assumption. -/
theorem gaussian_perturbation {y c x : ℂ} (h : AdmissibleDirections y c x)
    {Q : ℝ × ℝ → Prop} (hq : ∀ᶠ t in 𝓝 (0 : ℝ × ℝ), Q t) :
    ∃ t : ℝ × ℝ, Q t ∧ Gaussian (y + c * ((t.1 : ℂ) + (t.2 : ℂ) * x)) := by
  rcases h with ⟨hc, hx | hr | hi⟩
  · let target (v : ℝ × ℝ) : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * Complex.I
    let d (v : ℝ × ℝ) := (target v - y) / c
    let solve (v : ℝ × ℝ) : ℝ × ℝ :=
      ((d v).re - (d v).im / x.im * x.re, (d v).im / x.im)
    have hsolve : Continuous solve := by
      unfold solve d target
      fun_prop
    have horigin : solve (y.re, y.im) = 0 := by
      simp [solve, d, target, Complex.re_add_im]
    have ht : Tendsto solve (𝓝 (y.re, y.im)) (𝓝 0) := by
      simpa only [horigin] using hsolve.tendsto (y.re, y.im)
    obtain ⟨p, q, hpq⟩ := nearby_rationals (Q := fun v => Q (solve v)) (ht.eventually hq)
    let v : ℝ × ℝ := ((p : ℝ), (q : ℝ))
    have hrepr : ((solve v).1 : ℂ) + ((solve v).2 : ℂ) * x = d v := by
      apply Complex.ext
      · simp [solve]
      · simp [solve, div_mul_cancel₀ _ hx]
    refine ⟨solve v, hpq, p, q, ?_⟩
    rw [hrepr, show d v = (target v - y) / c from rfl, mul_div_cancel₀ _ hc]
    simp [target, v] <;> ring
  · have hcr : c.re ≠ 0 := by
      intro hz
      exact hc (Complex.ext hz hr.2)
    let solve (u : ℝ) : ℝ × ℝ := ((u - y.re) / c.re, 0)
    have ht : Tendsto solve (𝓝 y.re) (𝓝 0) := by
      have hs : Continuous solve := by unfold solve; fun_prop
      have hzero : solve y.re = (0 : ℝ × ℝ) := by
        change ((y.re - y.re) / c.re, (0 : ℝ)) = ((0 : ℝ), (0 : ℝ))
        rw [sub_self, zero_div]
      rw [← hzero]
      exact hs.tendsto _
    obtain ⟨p, hp⟩ := nearby_rational (Q := fun u => Q (solve u)) (ht.eventually hq)
    refine ⟨solve p, hp, p, 0, ?_⟩
    apply Complex.ext
    · simp [solve, mul_div_cancel₀ _ hcr] <;> ring
    · simp [solve, hr.1, hr.2]
  · have hci : c.im ≠ 0 := by
      intro hz
      exact hc (Complex.ext hi.2 hz)
    let solve (u : ℝ) : ℝ × ℝ := ((u - y.im) / c.im, 0)
    have ht : Tendsto solve (𝓝 y.im) (𝓝 0) := by
      have hs : Continuous solve := by unfold solve; fun_prop
      have hzero : solve y.im = (0 : ℝ × ℝ) := by
        change ((y.im - y.im) / c.im, (0 : ℝ)) = ((0 : ℝ), (0 : ℝ))
        rw [sub_self, zero_div]
      rw [← hzero]
      exact hs.tendsto _
    obtain ⟨p, hp⟩ := nearby_rational (Q := fun u => Q (solve u)) (ht.eventually hq)
    refine ⟨solve p, hp, 0, p, ?_⟩
    apply Complex.ext
    · simp [solve, hi.1, hi.2]
    · simp [solve, mul_div_cancel₀ _ hci] <;> ring

end Approximation

/-- Pair the node number with the derivative order. Repetitions in the
enumeration are harmless since a task already solved can be skipped. -/
def jetAt (φ : Config → Fn) (e : ℕ → ℂ) (n : ℕ) (b : Config) : ℂ :=
  iteratedDeriv (Nat.unpair n).2 (φ b) (e (Nat.unpair n).1)

@[simp] theorem jetAt_pair (φ : Config → Fn) (e : ℕ → ℂ)
    (j k : ℕ) (b : Config) :
    jetAt φ e (Nat.pair j k) b = iteratedDeriv k (φ b) (e j) := by
  simp [jetAt]

/-- Every lower order at the same occurrence precedes the current task. -/
theorem jetAt_prior {φ : Config → Fn} {e : ℕ → ℂ} {n : ℕ} {b : Config}
    (h : ∀ j < n, Gaussian (jetAt φ e j b)) (k : ℕ) (hk : k < (Nat.unpair n).2) :
    Gaussian (iteratedDeriv k (φ b) (e (Nat.unpair n).1)) := by
  have lt : Nat.pair (Nat.unpair n).1 k < n :=
    (Nat.pair_lt_pair_right (Nat.unpair n).1 hk).trans_eq (Nat.pair_unpair n)
  simpa only [jetAt_pair] using h _ lt

/-- The finite analytic input. The caller supplies the extracted monic
factor, a vanishing mask, and the response identity after replacing its
roots. This does not assume the perturbation splits or hits a rational jet. -/
structure BlockPresentation (ok : Config → Prop) (φ : Config → Fn)
    (e : ℕ → ℂ) (n N : ℕ) (b : Config) where
  block : RootBlock
  slot : Fin block.size → ℕ
  distinct : Function.Injective slot
  last : ℕ
  fresh : ∀ i, N < slot i
  bounded : ∀ i, slot i ≤ last
  slope : ℂ
  point : ℂ
  directions : AdmissibleDirections (jetAt φ e n b) slope point
  replace : ∀ (t : ℝ × ℝ) (r : Fin block.size → ℝ), block.Factors t r →
    ∃ c : Config, ok c ∧
      (∀ j, j ∉ Set.range slot → c j = b j) ∧
      (∀ i, c (slot i) = -r i) ∧
      (∀ j < n, jetAt φ e j c = jetAt φ e j b) ∧
      jetAt φ e n c = jetAt φ e n b + slope * ((t.1 : ℂ) + (t.2 : ℂ) * point)

/-- A forced zero, or a repeated task, needs no fresh block. -/
def LocalBlock (ok : Config → Prop) (φ : Config → Fn) : Prop :=
  ∀ (e : ℕ → ℂ) (n N : ℕ) (b : Config), ok b →
    (∀ j < n, Gaussian (jetAt φ e j b)) →
    Gaussian (jetAt φ e n b) ∨ Nonempty (BlockPresentation ok φ e n N b)

/-- Only continuity relative to the admissible configurations is needed. -/
def JetContinuity (ok : Config → Prop) (φ : Config → Fn) : Prop :=
  ∀ b, ok b → ∀ (z : ℂ) (k : ℕ),
    ContinuousWithinAt (fun c => iteratedDeriv k (φ c) z) {c | ok c} b

structure BlockData (ok : Config → Prop) (φ : Config → Fn) : Prop where
  reserved : ∃ i : ℕ, ∃ tag : Fn → ℝ, (∀ t : ℝ, ∃ b, ok b ∧ tag (φ b) = t) ∧
    ∀ b c, ok b → ok c → b i = c i → tag (φ b) = tag (φ c)
  coordinatewise : ∀ b : Config, (∀ i, ∃ c, ok c ∧ b i = c i) → ok b
  observations : JetContinuity ok φ
  localBlock : LocalBlock ok φ

variable {ok : Config → Prop} {φ : Config → Fn}

/-- BX08. All modified entries lie in the fresh finite interval (N,M].
After the adjustment, earlier observations agree exactly, even when the
enumeration repeats a node. -/
theorem bx08 (h : LocalBlock ok φ) (e : ℕ → ℂ) (n N : ℕ) (b : Config)
    (hb : ok b) (hprev : ∀ j < n, Gaussian (jetAt φ e j b)) :
    ∃ M : ℕ, N < M ∧ ∃ c : Config, ok c ∧
      (∀ j, j ≤ N ∨ M < j → c j = b j) ∧
      (∀ j < n, jetAt φ e j c = jetAt φ e j b) ∧ Gaussian (jetAt φ e n c) := by
  rcases h e n N b hb hprev with hg | hw
  · exact ⟨N + 1, Nat.lt_succ_self _, b, hb, fun _ _ => rfl, fun _ _ => rfl, hg⟩
  let w : BlockPresentation ok φ e n N b := Classical.choice hw
  obtain ⟨t, ⟨r, hr⟩, hg⟩ := gaussian_perturbation w.directions (bx07 w.block)
  obtain ⟨c, hc, hoff, _, heq, hnew⟩ := w.replace t r hr
  refine ⟨max (N + 1) w.last, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
    c, hc, ?_, heq, hnew.symm ▸ hg⟩
  intro j hj
  apply hoff
  rintro ⟨i, rfl⟩
  rcases hj with hj | hj
  · exact (not_lt_of_ge hj) (w.fresh i)
  · exact (not_lt_of_ge ((w.bounded i).trans (le_max_right _ _))) hj

namespace Fusion

/-- The saved prefix includes all future distinguishing coordinates with
index at most `reserved`. It also grows at least as fast as the task index. -/
structure Stage (ok : Config → Prop) (φ : Config → Fn)
    (e : ℕ → ℂ) (reserved n : ℕ) where
  cfg : Config
  valid : ok cfg
  stop : ℕ
  protects : reserved ≤ stop
  progress : n ≤ stop
  solved : ∀ j < n, Gaussian (jetAt φ e j cfg)

variable {e : ℕ → ℂ} {r n : ℕ}

def Extends (s : Stage ok φ e r n) (u : Stage ok φ e r (n+1)) : Prop :=
  s.stop < u.stop ∧ (∀ i, i ≤ s.stop ∨ u.stop < i → u.cfg i = s.cfg i) ∧
    ∀ j < n, jetAt φ e j u.cfg = jetAt φ e j s.cfg

theorem advance (h : LocalBlock ok φ) (s : Stage ok φ e r n) :
    ∃ u : Stage ok φ e r (n+1), Extends s u := by
  obtain ⟨M, hM, c, hc, hfixed, heq, hg⟩ := bx08 h e n s.stop s.cfg s.valid s.solved
  have hall (j : ℕ) (hj : j < n + 1) : Gaussian (jetAt φ e j c) := by
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with hje | hjl
    · rw [hje]
      exact hg
    · rw [heq j hjl]
      exact s.solved j hjl
  exact ⟨⟨c, hc, M, s.protects.trans hM.le, Nat.succ_le_of_lt (s.progress.trans_lt hM),
    hall⟩, hM, hfixed, heq⟩

/-- Passage to a permanent configuration. The diagonal is admissible
coordinate by coordinate, without taking a closure of any open interval. -/
theorem finish (h : BlockData ok φ) (s : ∀ n, Stage ok φ e r n)
    (links : ∀ n, Extends (s n) (s (n+1))) :
    ∃ b, ok b ∧ b r = (s 0).cfg r ∧ ∀ j, Gaussian (jetAt φ e j b) := by
  let b : Config := fun i => (s i).cfg i
  have hb : ok b := h.coordinatewise b (fun i => ⟨(s i).cfg, (s i).valid, rfl⟩)
  have diagonal (i m : ℕ) (him : i ≤ m) : (s m).cfg i = b i := by
    induction m, him using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact ((links m).2.1 i (Or.inl (hm.trans (s m).progress))).trans ih
  have reserved_eq (m : ℕ) : (s m).cfg r = (s 0).cfg r := by
    induction m with
    | zero => rfl
    | succ m ih => exact ((links m).2.1 r (Or.inl (s m).protects)).trans ih
  have hlim : Tendsto (fun n => (s n).cfg) atTop (𝓝 b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with m hm
    exact (diagonal i m hm).symm
  have hwithin : Tendsto (fun n => (s n).cfg) atTop (𝓝[{c | ok c}] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall (fun n => (s n).valid)⟩
  refine ⟨b, hb, reserved_eq r, ?_⟩
  intro j
  have pinned (m : ℕ) (hm : j+1 ≤ m) :
      jetAt φ e j (s m).cfg = jetAt φ e j (s (j+1)).cfg := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hle ih => exact ((links m).2.2 j hle).trans ih
  have fixedLim : Tendsto (fun n => jetAt φ e j (s n).cfg) atTop
      (𝓝 (jetAt φ e j (s (j+1)).cfg)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (j+1)] with m hm
    exact (pinned m hm).symm
  have actualLim : Tendsto (fun n => jetAt φ e j (s n).cfg) atTop
      (𝓝 (jetAt φ e j b)) :=
    (h.observations b hb (e (Nat.unpair j).1) (Nat.unpair j).2).tendsto.comp hwithin
  rw [tendsto_nhds_unique actualLim fixedLim]
  exact (s (j+1)).solved j (Nat.lt_succ_self j)

theorem interpolate (h : BlockData ok φ) (e : ℕ → ℂ) (r : ℕ)
    (a : Config) (ha : ok a) :
    ∃ b, ok b ∧ b r = a r ∧ ∀ j, Gaussian (jetAt φ e j b) := by
  classical
  let start : Stage ok φ e r 0 :=
    ⟨a, ha, r, le_rfl, Nat.zero_le _, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  let nextStage (n : ℕ) (s : Stage ok φ e r n) : Stage ok φ e r (n+1) :=
    Classical.choose (advance h.localBlock s)
  let chain : ∀ n, Stage ok φ e r n :=
    Nat.rec (motive := fun n => Stage ok φ e r n) start nextStage
  have links (n : ℕ) : Extends (chain n) (chain (n+1)) :=
    Classical.choose_spec (advance h.localBlock (chain n))
  exact finish h chain links

end Fusion

/-- BX09. Countably many nodes with all derivatives, retaining the chosen
label. A countable subset of the range of an enumeration suffices, including
the empty set. -/
theorem bx09 (h : BlockData ok φ) {P : Fn → Prop}
    (hp : ∀ b, ok b → P (φ b)) : Rich P := by
  obtain ⟨r, tag, init, tag_eq⟩ := h.reserved
  refine ⟨tag, ?_⟩
  intro A hA t
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp hA
  obtain ⟨a, ha, ht⟩ := init t
  obtain ⟨b, hb, hr, hg⟩ := Fusion.interpolate h e r a ha
  refine ⟨φ b, hp b hb, (tag_eq b a hb ha hr).trans ht, ?_⟩
  intro z hz k
  obtain ⟨j, rfl⟩ := he hz
  simpa only [jetAt_pair] using hg (Nat.pair j k)

end RiemannWetzel
end
