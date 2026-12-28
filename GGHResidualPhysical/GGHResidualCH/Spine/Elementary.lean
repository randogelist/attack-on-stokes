import GGHResidualCH.Spine.Cardinal

/-!
BX09. An independent interpolation route. Its finite corrections are real
polynomials in (s−1/2)². A non-real marker keeps a nonzero tag separate
from all prescribed real nodes. The only r3 tools used below are elementary
polynomial, symmetry and cardinal lemmas. No spectral expansion enters.
-/
noncomputable section
namespace GGHResidualCH.Elementary
open RiemannWetzel RiemannWetzel.Spectrum RiemannWetzel.Spectrum.JetStep
open Set Polynomial Filter Metric
open scoped Classical ComplexConjugate Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

def marker : ℂ := half + Complex.I

theorem nodeMarker : node marker = -1 := by
  rw [node, marker, add_sub_cancel_left, Complex.I_sq]

private theorem apart (x : ℝ) : node (x : ℂ) ≠ -1 := by
  intro h
  have he : (((x - 1/2)^2 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
    push_cast
    exact h
  have hh := Complex.ofReal_injective he
  nlinarith [sq_nonneg (x - 1/2)]

private theorem nodeEven : RealEven node := by
  constructor
  · intro s
    unfold node half
    ring
  · intro s
    change (conj s - half)^2 = conj ((s - half)^2)
    simp only [half, _root_.map_pow, _root_.map_sub, map_div₀, _root_.map_one, map_ofNat]

private theorem squareEven (V : ℝ[X]) : RealEven (atSquare V) := by
  constructor
  · intro s
    change (V.map Complex.ofRealHom).eval (node (1-s)) =
      (V.map Complex.ofRealHom).eval (node s)
    rw [nodeEven.1]
  · intro s
    change (V.map Complex.ofRealHom).eval (node (conj s)) =
      conj ((V.map Complex.ofRealHom).eval (node s))
    have he : node (conj s) = conj (node s) := nodeEven.2 s
    rw [he]
    refine Polynomial.induction_on V ?_ ?_ ?_
    · intro a
      simp only [Polynomial.map_C, eval_C, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
    · intro p q hp hq
      rw [Polynomial.map_add, eval_add, eval_add, hp, hq, _root_.map_add]
    · intro n a _
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, eval_mul, eval_pow, eval_C, eval_X, Complex.ofRealHom_eq_coe,
        _root_.map_mul, _root_.map_pow, Complex.conj_ofReal]

private theorem perturbEven {p W : Fn} (hp : RealEven p) (hW : RealEven W)
    (t : ℝ × ℝ) : RealEven (p + W * line t) := by
  have he : RealEven (line t) := by
    constructor
    · intro s
      simp only [line, nodeEven.1]
    · intro s
      change (t.1 : ℂ) + (t.2 : ℂ) * node (conj s) =
        conj ((t.1 : ℂ) + (t.2 : ℂ) * node s)
      have hh : node (conj s) = conj (node s) := nodeEven.2 s
      rw [hh, _root_.map_add, _root_.map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  constructor
  · intro s
    simp only [Pi.add_apply, Pi.mul_apply, hp.1, hW.1, he.1]
  · intro s
    simp only [Pi.add_apply, Pi.mul_apply, hp.2, hW.2, he.2, star_add, star_mul, mul_comm]

private theorem uniformSmall {W : Fn} (hW : Differentiable ℂ W) (n : ℕ) :
    ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∀ z : ℂ, ‖z‖ ≤ n →
      ‖W z * line t z‖ ≤ (1/2 : ℝ)^n := by
  let K := Metric.closedBall (0 : ℂ) (n : ℝ)
  have hc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hW.continuous.continuousOn
  have hn : Continuous node := by unfold node; fun_prop
  obtain ⟨N, hN⟩ := hc.exists_bound_of_continuousOn hn.continuousOn
  let b : ℝ × ℝ → ℝ := fun t => M * (‖t.1‖ + ‖t.2‖ * N)
  have hcont : Continuous b := by unfold b; fun_prop
  have h0 : b 0 < (1/2 : ℝ)^n := by
    simpa [b] using (show (0 : ℝ) < (1/2 : ℝ)^n by positivity)
  filter_upwards [(hcont.tendsto 0).eventually (gt_mem_nhds h0)] with t ht z hz
  have hz' : z ∈ K := by simpa [K, Metric.mem_closedBall] using hz
  have hh : ‖line t z‖ ≤ ‖t.1‖ + ‖t.2‖ * N := by
    unfold line
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hN z hz') (norm_nonneg _))
  rw [norm_mul]
  have ht' : b t < (1/2 : ℝ)^n := ht
  exact (mul_le_mul (hM z hz') hh (norm_nonneg _) ((norm_nonneg _).trans (hM z hz'))).trans ht'.le

def obs (e : ℕ → ℂ) (i : ℕ) (p : Fn) := iteratedDeriv (level i) p (site e i)

private theorem prior {e : ℕ → ℂ} {n : ℕ} {p : Fn}
    (hd : Differentiable ℂ p) (hs : RealEven p)
    (hprev : ∀ i < n, Gaussian (obs e i p))
    (hnew : ¬ Gaussian (obs e n p))
    {j : ℕ} (hj : j < n) (ho : orbit (site e n) (site e j)) :
    level j < level n := by
  by_contra! hle
  apply hnew
  have hg : Gaussian (iteratedDeriv (level n) p (site e j)) := by
    rcases hle.eq_or_lt with h | h
    · rw [h]
      exact hprev j hj
    · have hlt : Nat.pair (Nat.unpair j).1 (level n) < j :=
        (Nat.pair_lt_pair_right (Nat.unpair j).1 h).trans_eq (Nat.pair_unpair j)
      simpa only [obs, site, level, Nat.unpair_pair] using
        hprev _ (hlt.trans hj)
  exact orbit_gaussian hd hs (s := site e n) (t := site e j) ho hg

private theorem response {e : ℕ → ℂ} {n : ℕ} {p : Fn}
    (he : ∀ i, ∃ t : ℝ, e i = (t : ℂ))
    (hd : Differentiable ℂ p) (hs : RealEven p)
    (hprev : ∀ i < n, Gaussian (obs e i p))
    (hnew : ¬ Gaussian (obs e n p)) :
    ∃ W : Fn, Differentiable ℂ W ∧ RealEven W ∧ W marker = 0 ∧
      (∀ j < n, ∀ i ≤ level j, iteratedDeriv i W (site e j) = 0) ∧
      (∀ i < level n, iteratedDeriv i W (site e n) = 0) ∧ obs e n W ≠ 0 := by
  have hram : ∃ m, m * ram (site e n) = level n := by
    by_cases hz : site e n = half
    · have hh : iteratedDeriv (level n) p half ≠ 0 := by
        intro h
        apply hnew
        refine ⟨0, 0, ?_⟩
        simp [obs, hz, h]
      obtain ⟨m, hm⟩ := central_even hd hs hh
      exact ⟨m, by rw [ram, if_pos hz, mul_two]; exact hm.symm⟩
    · exact ⟨level n, by rw [ram, if_neg hz, mul_one]⟩
  obtain ⟨m, hm⟩ := hram
  let A := insert (node marker) (oldNodes e n)
  have hsep : ∀ y ∈ A, node (site e n) ≠ y ∧ node (site e n) ≠ conj y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · obtain ⟨x, hx⟩ := he (Nat.unpair n).1
      rw [nodeMarker, _root_.map_neg, _root_.map_one, site, hx]
      exact ⟨apart x, apart x⟩
    · exact (Finset.mem_filter.mp hy).2
  obtain ⟨V, _, hprotect, _, L, hV, hL⟩ :=
    bx08_mask A (fun _ => depth n) (node (site e n)) m hsep
  have hw := square_diff V
  have hwSym := squareEven V
  have hlead : (∀ i < level n, iteratedDeriv i (atSquare V) (site e n) = 0) ∧
      obs e n (atSquare V) ≠ 0 := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := level n)
      (at_of_diff hw (site e n))).mp
    have hL' := at_of_diff (evalSq_diff L) (site e n)
    rw [square_order (site e n) V L m hV, hm, hL'.analyticOrderAt_eq_zero.mpr hL, add_zero]
  have protect (s : ℂ) (h : node s ∈ A) :
      ∀ i < depth n, iteratedDeriv i (atSquare V) s = 0 := by
    obtain ⟨Q, hQ⟩ := hprotect _ h
    rw [mul_pow, mul_assoc] at hQ
    have hr : depth n ≤ depth n * ram s := by unfold ram; split <;> omega
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := depth n)
      (at_of_diff hw s)).mp
    rw [square_order s V _ (depth n) hQ]
    exact (ENat.natCast_le_natCast.mpr hr).trans (le_add_of_nonneg_right bot_le)
  have hmark : atSquare V marker = 0 := by
    simpa only [iteratedDeriv_zero] using protect marker (Finset.mem_insert_self _ _)
      0 (Nat.zero_lt_succ _)
  refine ⟨atSquare V, hw, hwSym, hmark, ?_, hlead⟩
  intro j hj i hi
  by_cases ho : orbit (site e n) (site e j)
  · exact orbit_zero hw hwSym (s := site e j) (t := site e n) (orbit_reverse ho)
      (hlead.1 i (hi.trans_lt (prior hd hs hprev hnew hj ho)))
  · have hmem : node (site e j) ∈ oldNodes e n := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · exact ⟨fun h => ho (Or.inl h), fun h => ho (Or.inr h)⟩
    have hjd : level j < depth n :=
      Nat.lt_succ_of_le (Finset.le_sup (f := level) (Finset.mem_range.mpr hj))
    exact protect _ (Finset.mem_insert_of_mem hmem) i (hi.trans_lt hjd)

structure Approx (e : ℕ → ℂ) (r : ℝ) (n : ℕ) where
  p : Fn
  diff : Differentiable ℂ p
  symm : RealEven p
  tag : p marker = (Real.exp r : ℂ)
  solved : ∀ j < n, Gaussian (obs e j p)

variable {e : ℕ → ℂ} {n : ℕ} {r : ℝ}

def Next (a : Approx e r n) (b : Approx e r (n+1)) : Prop :=
  (∀ j < n, obs e j b.p = obs e j a.p) ∧
    ∀ z : ℂ, ‖z‖ ≤ n → ‖b.p z - a.p z‖ ≤ (1/2 : ℝ)^n

private theorem updateObs {p W : Fn} (hp : Differentiable ℂ p) (hw : Differentiable ℂ W)
    (t : ℝ × ℝ) {j : ℕ} (h : ∀ i < level j, iteratedDeriv i W (site e j) = 0) :
    obs e j (p + W * line t) = obs e j p + obs e j W * line t (site e j) := by
  have ha := at_of_diff hw (site e j)
  have hb : AnalyticAt ℂ (line t) (site e j) := by unfold line node; fun_prop
  unfold obs
  rw [iteratedDeriv_add (n := level j) (at_of_diff hp (site e j)).contDiffAt (ha.mul hb).contDiffAt,
    leading ha hb h]

theorem advance (he : ∀ i, ∃ t : ℝ, e i = (t : ℂ)) (a : Approx e r n) :
    ∃ b : Approx e r (n+1), Next a b := by
  have solve {p : Fn} (hp : ∀ j < n, obs e j p = obs e j a.p)
      (hg : Gaussian (obs e n p)) : ∀ j < n+1, Gaussian (obs e j p) := by
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with h | h
    · rw [h]; exact hg
    · rw [hp j h]; exact a.solved j h
  by_cases hg : Gaussian (obs e n a.p)
  · refine ⟨⟨a.p, a.diff, a.symm, a.tag, solve (fun _ _ => rfl) hg⟩, fun _ _ => rfl, ?_⟩
    intro z _
    change ‖a.p z - a.p z‖ ≤ (1/2 : ℝ)^n
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨W, hw, hs, hmark, hold, hlow, hn⟩ :=
    response he a.diff a.symm a.solved hg
  have dir := jet_directions a.diff a.symm hw hs (site e n) (level n) hn
  obtain ⟨t, ht, hnew⟩ := gaussian_perturbation dir (uniformSmall hw n)
  let p := a.p + W * line t
  have hp : ∀ j < n, obs e j p = obs e j a.p := by
    intro j hj
    have hz : obs e j W = 0 := hold j hj _ le_rfl
    unfold p
    rw [updateObs a.diff hw t (j := j) (e := e) (fun i hi => hold j hj i hi.le),
      hz, zero_mul, add_zero]
  have hcur : Gaussian (obs e n p) := by
    unfold p
    rw [updateObs a.diff hw t hlow]
    exact hnew
  have hl : Differentiable ℂ (line t) := by unfold line node; fun_prop
  have htag : p marker = (Real.exp r : ℂ) := by
    simp only [p, Pi.add_apply, Pi.mul_apply, hmark, zero_mul, add_zero, a.tag]
  refine ⟨⟨p, a.diff.add (hw.mul hl), perturbEven a.symm hs t, htag, solve hp hcur⟩, hp, ?_⟩
  intro z hz
  change ‖a.p z + W z * line t z - a.p z‖ ≤ (1/2 : ℝ)^n
  rw [add_sub_cancel_left]
  exact ht z hz

private theorem converge (F : ℕ → Fn)
    (h : ∀ i : ℕ, ∀ z : ℂ, ‖z‖ ≤ i → ‖F (i+1) z - F i z‖ ≤ (1/2 : ℝ)^i) :
    ∃ f : Fn, TendstoLocallyUniformlyOn F f atTop univ := by
  let d : ℕ → Fn := fun i z => F (i+1) z - F i z
  let f : Fn := fun z => (∑' i, d i z) + F 0 z
  have telescoping (i : ℕ) (z : ℂ) : F i z = (∑ j ∈ Finset.range i, d j z) + F 0 z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, show d i z = F (i+1) z - F i z from rfl, ih]
      ring
  refine ⟨f, (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr ?_⟩
  intro K _ hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (show Continuous (fun z : ℂ => z) from continuous_id).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hb : ∀ᶠ i : ℕ in atTop, ∀ z ∈ K, ‖d i z‖ ≤ (1/2 : ℝ)^i := by
    filter_upwards [eventually_ge_atTop N] with i hi z hz
    exact h i z ((hM z hz).trans (hN.le.trans (Nat.cast_le.mpr hi)))
  have hs : Summable (fun i : ℕ => (1/2 : ℝ)^i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht := tendstoUniformlyOn_tsum_nat_eventually (f := d) (s := K) hs hb
  refine tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [tendstoUniformlyOn_iff.mp ht ε hε] with i hi z hz
  rw [telescoping i z]
  have hcancel (x y c : ℂ) : dist (x + c) (y + c) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show x + c - (y + c) = x - y by ring]
  simpa only [f, hcancel] using hi z hz

private theorem finish (a : ∀ i, Approx e r i)
    (links : ∀ i, Next (a i) (a (i+1))) :
    ∃ f : Fn, Differentiable ℂ f ∧ RealEven f ∧ f marker = (Real.exp r : ℂ) ∧
      ∀ i, Gaussian (obs e i f) := by
  let F : ℕ → Fn := fun i => (a i).p
  obtain ⟨f, hf⟩ := converge F fun i => (links i).2
  have ht (z : ℂ) : Tendsto (fun i => F i z) atTop (𝓝 (f z)) :=
    hf.tendsto_at (mem_univ z)
  have hd : Differentiable ℂ f := by
    intro z
    have hd' : DifferentiableOn ℂ f univ := hf.differentiableOn
      (Eventually.of_forall (fun i => (a i).diff.differentiableOn)) isOpen_univ
    exact hd'.differentiableAt (isOpen_univ.mem_nhds (mem_univ z))
  have hsym : RealEven f := by
    constructor
    · intro z
      apply tendsto_nhds_unique (ht (1-z))
      exact (ht z).congr' (Eventually.of_forall fun i => ((a i).symm.1 z).symm)
    · intro z
      apply tendsto_nhds_unique (ht (star z))
      exact (ht z).star.congr' (Eventually.of_forall fun i => ((a i).symm.2 z).symm)
  have htag : f marker = (Real.exp r : ℂ) := by
    apply tendsto_nhds_unique (ht marker)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun i => (a i).tag.symm
  have hall (j : ℕ) : TendstoLocallyUniformlyOn (fun i => iteratedDeriv j (F i))
      (iteratedDeriv j f) atTop univ := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ j ih =>
      have hdiff : ∀ᶠ i in atTop, DifferentiableOn ℂ (iteratedDeriv j (F i)) univ :=
        Eventually.of_forall (fun i => (ContDiff.differentiable_iteratedDeriv' j
          (a i).diff.contDiff).differentiableOn)
      simpa only [Function.comp_def, iteratedDeriv_succ] using ih.deriv hdiff isOpen_univ
  refine ⟨f, hd, hsym, htag, ?_⟩
  intro j
  have pin (i : ℕ) (hi : j+1 ≤ i) : obs e j (F i) = obs e j (F (j+1)) := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact ((links i).1 j hi).trans ih
  have actual : Tendsto (fun i => obs e j (F i)) atTop (𝓝 (obs e j f)) :=
    (hall (level j)).tendsto_at (mem_univ (site e j))
  have fixed : Tendsto (fun i => obs e j (F i)) atTop (𝓝 (obs e j (F (j+1)))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (j+1)] with i hi
    exact (pin i hi).symm
  rw [tendsto_nhds_unique actual fixed]
  exact (a (j+1)).solved j (Nat.lt_succ_self _)

/-- The marker realizes a strictly positive tag even for empty D. -/
theorem interpolate (D : Set ℝ) (hD : D.Countable) (r : ℝ) :
    ∃ f : Fn, (Differentiable ℂ f ∧ f ≠ 0 ∧ RealEven f) ∧
      Real.log (f marker).re = r ∧ ∀ t ∈ D, GoodAt f (t : ℂ) := by
  obtain ⟨u, hu⟩ := Set.countable_iff_exists_subset_range.mp hD
  let w : ℕ → ℂ := fun i => (u i : ℂ)
  have hw : ∀ i' : ℕ, ∃ t : ℝ, w i' = (t : ℂ) := fun j => ⟨u j, rfl⟩
  let start : Approx w r 0 :=
    ⟨fun _ => (Real.exp r : ℂ), differentiable_const _, ⟨fun _ => rfl,
      fun _ => (Complex.conj_ofReal _).symm⟩, rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  let nextP (n : ℕ) (a : Approx w r n) : Approx w r (n+1) :=
    Classical.choose (advance hw a)
  let a : ∀ n, Approx w r n := Nat.rec (motive := fun n => Approx w r n) start nextP
  have links (i : ℕ) : Next (a i) (a (i+1)) :=
    Classical.choose_spec (advance hw (a i))
  obtain ⟨f, hd, hs, hval, hg⟩ := finish a links
  have hn : f ≠ 0 := by
    intro hz
    have hzero : (Real.exp r : ℂ) = 0 := hval.symm.trans (congrFun hz marker)
    exact (Real.exp_pos r).ne' (Complex.ofReal_eq_zero.mp hzero)
  refine ⟨f, ⟨hd, hn, hs⟩, ?_, ?_⟩
  · rw [hval, Complex.ofReal_re, Real.log_exp]
  · intro t hD' k
    obtain ⟨i, rfl⟩ := hu hD'
    simpa only [obs, site, level, Nat.unpair_pair, w] using hg (Nat.pair i k)

/-- BX09. Construct the scalar family directly, using no zero distribution.
This gives every prescribed scalar derivative a Gaussian rational value
outside one countable exceptional family per real observation. -/
theorem bx09 (E : Set ℝ) (he : Cardinal.mk E ≤ Cardinal.aleph 1) :
    ∃ S : Set Fn, (¬ S.Countable) ∧ (∀ f ∈ S, Differentiable ℂ f ∧ f ≠ 0 ∧ RealEven f) ∧
      ∀ t ∈ E, {f | f ∈ S ∧ ¬ GoodAt f (t : ℂ)}.Countable :=
  taggedSelection E he (fun f : Fn => Differentiable ℂ f ∧ f ≠ 0 ∧ RealEven f)
    (fun f t => GoodAt f (t : ℂ)) (fun f => Real.log (f marker).re) interpolate

end GGHResidualCH.Elementary
end
