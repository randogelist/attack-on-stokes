import Spine.HalfPolar
import Spine.AngularTotal
import Mathlib.Analysis.SpecificLimits.Basic

/-! A sequence of rays with vanishing Dirichlet energy forces every fixed
positive Fourier mode to vanish, provided the total energies stay bounded. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private noncomputable def rayTail (a : ℕ → ℝ) (N k : ℕ) (r : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N-k), a (k+n) * r^n

private theorem rayTail_step {a : ℕ → ℝ} {N : ℕ}
    (hz : ∀ n, N ≤ n → a n = 0) (k : ℕ) (r : ℝ) :
    rayTail a N k r = a k + r * rayTail a N (k+1) r := by
  by_cases hk : N ≤ k
  · simp [rayTail, Nat.sub_eq_zero_of_le hk,
      Nat.sub_eq_zero_of_le (hk.trans (Nat.le_succ k)), hz k hk]
  unfold rayTail
  rw [show N-k = N-(k+1)+1 by omega, Finset.sum_range_succ', add_comm _ (a (k+0) * r^0),
    Nat.add_zero, pow_zero, mul_one, Finset.mul_sum]
  refine congrArg (a k + ·) (Finset.sum_congr rfl ?_)
  intro n _
  rw [show k+(n+1) = k+1+n by omega, pow_succ]
  ring

private theorem rayTail_bound {a : ℕ → ℝ} {M r : ℝ} (hM : 0 < M)
    (ha : ∀ n, |a n| ≤ M) (hr : 0 < r) (hr' : r ≤ 1/2) (N k : ℕ) :
    |rayTail a N k r| ≤ 2*M := by
  have aux (m k : ℕ) : |∑ n ∈ Finset.range m, a (k+n) * r^n| ≤ 2*M := by
    induction m generalizing k with
    | zero => simp [hM.le]
    | succ m ih =>
      have he : (∑ n ∈ Finset.range (m+1), a (k+n) * r^n) =
          r * (∑ n ∈ Finset.range m, a (k+1+n) * r^n) + a k := by
        rw [Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one, Finset.mul_sum]
        refine congrArg (· + a k) (Finset.sum_congr rfl ?_)
        intro n _
        rw [show k+(n+1) = k+1+n by omega, pow_succ]
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hr]
      exact (add_le_add (mul_le_mul hr' (ih (k+1)) (abs_nonneg _) (by norm_num))
        (ha k)).trans (by linarith)
  exact aux (N-k) k

/-- Uniformly bounded coefficients are recovered inductively at arbitrarily
small positive radii. The degrees and the chosen rays can vary. -/
private theorem rayTail_recovery {a : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {M : ℝ}
    (hM : 0 < M) (hb : ∀ᶠ j in atTop, ∀ n, |a j n| ≤ M)
    (hz : ∀ j n, N j ≤ n → a j n = 0)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      Tendsto (fun j => rayTail (a j) (N j) 0 r) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun j => a j k) atTop (𝓝 0) := by
  have step (l : ℕ) (h : ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      Tendsto (fun j => rayTail (a j) (N j) l r) atTop (𝓝 0)) :
      Tendsto (fun j => a j l) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let r : ℝ := min (1/2) (ε / (4*M))
    have hr : 0 < r := lt_min (by norm_num) (div_pos hε (by positivity))
    have hsmall : r ≤ 1/2 := min_le_left _ _
    have hl : r * (4*M) ≤ ε := (le_div_iff₀ (by positivity : 0 < 4*M)).mp
      (min_le_right _ _)
    filter_upwards [hb, Metric.tendsto_nhds.mp (h r hr hsmall) _ (half_pos hε)] with j hj htj
    rw [Real.dist_eq, sub_zero, rayTail_step (hz j) l r, abs_lt] at htj
    have hu := mul_le_mul_of_nonneg_left (rayTail_bound hM hj hr hsmall (N j) (l+1)) hr.le
    rw [← abs_of_pos hr] at hu
    rw [← abs_mul, abs_of_pos hr] at hu
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith only [htj.1, htj.2, hl, (abs_le.mp hu).1, (abs_le.mp hu).2]
  apply step k
  induction k with
  | zero => exact ht
  | succ k ih =>
    intro r hr hr'
    have h := ((ih r hr hr').sub (step k ih)).div_const r
    rw [sub_zero, zero_div] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    change (rayTail (a j) (N j) k r - a j k) / r = _
    rw [rayTail_step (hz j) k r, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']

noncomputable def wxDegree (p : TrigPoly) := (angularSupport p).sup id + 1

theorem wxDegree_sub (p : TrigPoly) : angularSupport p ⊆ Finset.range (wxDegree p) := by
  intro i hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

theorem wx_coeff_zero (p : TrigPoly) (n : ℕ) (hn : n ∉ angularSupport p) :
    p.1 n = 0 ∧ sineCoeff p n = 0 := by
  have h₁ : n ∉ p.1.support := fun h => hn (Finset.mem_union_left _ h)
  refine ⟨Finsupp.notMem_support_iff.mp h₁, ?_⟩
  cases n with
  | zero => simp [sineCoeff]
  | succ j =>
    have hj : j ∉ p.2.support := fun h =>
      hn (Finset.mem_union_right _ (Finset.mem_image_of_mem Nat.succ h))
    simp [sineCoeff, Finsupp.notMem_support_iff.mp hj]

noncomputable def wxMode (p : TrigPoly) (n : ℕ) : ℝ := (p.1 n)^2 + (sineCoeff p n)^2

theorem wxMode_nonneg (p : TrigPoly) (n : ℕ) : 0 ≤ wxMode p n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem wx_angular_sine_sum (p : TrigPoly) :
    (∑ n ∈ angularSupport p, (n : ℝ) * (sineCoeff p n) ^ 2) =
      p.2.sum (fun n b => ((n + 1 : ℕ) : ℝ) * b ^ 2) := by
  calc
    _ = ∑ n ∈ p.2.support.image Nat.succ, (n : ℝ) * (sineCoeff p n) ^ 2 := by
      symm
      refine Finset.sum_subset (show p.2.support.image Nat.succ ⊆ angularSupport p from
        Finset.subset_union_right) ?_
      intro n _ hn
      cases n with
      | zero => simp
      | succ j =>
        have hj : j ∉ p.2.support := fun h => hn (Finset.mem_image_of_mem Nat.succ h)
        simp [sineCoeff, Finsupp.notMem_support_iff.mp hj]
    _ = _ := by
      rw [Finset.sum_image (g := Nat.succ) (fun _ _ _ _ h => Nat.succ.inj h)]
      simp [Finsupp.sum, sineCoeff]

theorem wx_energy (p : TrigPoly) :
    dirichletEnergy p = Real.pi * ∑ n ∈ angularSupport p, (n : ℝ) * wxMode p n := by
  have hc : (∑ n ∈ angularSupport p, (n : ℝ) * (p.1 n) ^ 2) =
      p.1.sum (fun n a => (n : ℝ) * a ^ 2) :=
    (Finsupp.sum_of_support_subset p.1
      (show p.1.support ⊆ angularSupport p from Finset.subset_union_left)
      (fun n a => (n : ℝ) * a ^ 2) (by simp)).symm
  simp only [dirichletEnergy, wxMode, mul_add, Finset.sum_add_distrib, hc, wx_angular_sine_sum]

theorem wxMode_le (p : TrigPoly) {n : ℕ} (hn : 0 < n) :
    wxMode p n ≤ dirichletEnergy p / Real.pi := by
  rw [wx_energy, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  by_cases h : n ∈ angularSupport p
  · exact (le_mul_of_one_le_left (wxMode_nonneg p n) (Nat.one_le_cast.mpr hn)).trans
      (Finset.single_le_sum (f := fun m => (m : ℝ) * wxMode p m)
        (fun m _ => mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg p m)) h)
  obtain ⟨hc, hs⟩ := wx_coeff_zero p n h
  rw [show wxMode p n = 0 by simp [wxMode, hc, hs]]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg p m)

theorem wx_rotate_sq (p : TrigPoly) (x : ℝ) (n : ℕ) :
    radialCoeff p x n ^ 2 + tangentialCoeff p x n ^ 2 = wxMode p n := by
  unfold radialCoeff tangentialCoeff
  calc
    _ = wxMode p n * (Real.sin (n*x)^2 + Real.cos (n*x)^2) := by unfold wxMode; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem ray_test {g e : ℝ → ℝ} (hg : Continuous g) (he : Continuous e)
    (hge : ∀ t, 0 ≤ t → t * (g t)^2 ≤ e t)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (s : ℝ) :
    s * (r * ∫ t in r/2..r, g t) ≤ s^2 + ∫ t in (0 : ℝ)..1, e t := by
  have ha := half_pos hr
  have hb := (half_lt_self hr).le
  have hc : r ≤ 1 := by linarith
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ e t :=
    (mul_nonneg ht (sq_nonneg _)).trans (hge t ht)
  have hlo : 0 ≤ ∫ t in (0 : ℝ)..r/2, e t :=
    intervalIntegral.integral_nonneg ha.le fun t ht => hn t ht.1
  have hhi : 0 ≤ ∫ t in r..1, e t :=
    intervalIntegral.integral_nonneg hc fun t ht => hn t (hr.le.trans ht.1)
  have hsub : (∫ t in r/2..r, e t) ≤ ∫ t in (0 : ℝ)..1, e t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (he.intervalIntegrable 0 r) (he.intervalIntegrable r 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (he.intervalIntegrable 0 (r/2)) (he.intervalIntegrable (r/2) r)]
    linarith only [hlo, hhi]
  have hi : (∫ t in r/2..r, s * (r * g t)) ≤
      ∫ t in r/2..r, s^2 + e t := by
    refine intervalIntegral.integral_mono_on hb
      ((continuous_const.mul (continuous_const.mul hg)).intervalIntegrable _ _)
      ((continuous_const.add he).intervalIntegrable _ _) ?_
    intro t ht
    have hu := mul_le_mul_of_nonneg_right ht.1 (sq_nonneg (g t))
    have hv := mul_le_mul_of_nonneg_right hc (sq_nonneg s)
    linarith only [hu, hv, mul_nonneg hr.le (sq_nonneg (s-g t)),
      hge t (ha.le.trans ht.1), sq_nonneg s]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun _ => s^2) intervalIntegrable_const
      (he.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul] at hi
  exact hi.trans (add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by linarith)) hsub)

private theorem ray_test_limit {g e : ℕ → ℝ → ℝ}
    (hg : ∀ j, Continuous (g j)) (he : ∀ j, Continuous (e j))
    (hge : ∀ j t, 0 ≤ t → t * (g j t)^2 ≤ e j t)
    (ht : Tendsto (fun j => ∫ t in (0 : ℝ)..1, e j t) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    Tendsto (fun j => ∫ t in r/2..r, g j t) atTop (𝓝 0) := by
  have ht' : Tendsto (fun j => r * ∫ t in r/2..r, g j t) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [ht.eventually (Iio_mem_nhds (by positivity : 0 < (ε/2)^2))] with j hj
    change (∫ t in (0 : ℝ)..1, e j t) < (ε/2)^2 at hj
    rw [Real.dist_eq, sub_zero, abs_lt]
    have h := ray_test (hg j) (he j) (hge j) hr hr'
    constructor
    · refine lt_of_mul_lt_mul_left ?_ (half_pos hε).le
      linarith only [h (-(ε/2)), hj]
    · refine lt_of_mul_lt_mul_left ?_ (half_pos hε).le
      linarith only [h (ε/2), hj]
  simpa only [zero_div, mul_div_cancel_left₀ _ hr.ne'] using ht'.div_const r

private noncomputable def rayWeight (n : ℕ) : ℝ := 1 - (1/2 : ℝ)^n

private theorem ray_identity (p : TrigPoly) (u : ℕ → ℝ)
    (hu : ∀ n, n ∉ angularSupport p → u n = 0) (r : ℝ) :
    (∫ t in r/2..r, radialComponent (angularSupport p) u t) =
      rayTail (fun n => u n * rayWeight n) (wxDegree p) 0 r := by
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => ∑ n ∈ angularSupport p, y^n * u n)
      (radialComponent (angularSupport p) u t) t :=
    HasDerivAt.fun_sum (u := angularSupport p) (A := fun n y => y^n * u n)
      (A' := fun n => radialMonomial n t * u n)
      (fun n _ => (hasDerivAt_pow n t).mul_const (u n))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((radialComponent_continuous _ u).intervalIntegrable _ _), ← Finset.sum_sub_distrib]
  simp only [rayTail, Nat.sub_zero, zero_add]
  calc
    _ = ∑ n ∈ angularSupport p, u n * rayWeight n * r^n := by
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [show r/2 = r*(1/2) by ring, mul_pow, rayWeight]
      ring
    _ = _ := Finset.sum_subset (wxDegree_sub p) (fun n _ hn => by rw [hu n hn, zero_mul, zero_mul])

private theorem ray_recovery {p : ℕ → TrigPoly} {u : ℕ → ℕ → ℝ} {M : ℝ}
    (hM : 0 < M) (hb : ∀ᶠ j in atTop, ∀ n, 0 < n → (u j n)^2 ≤ M)
    (hu : ∀ j n, n ∉ angularSupport (p j) → u j n = 0)
    (ht : ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      Tendsto (fun j => ∫ t in r/2..r, radialComponent (angularSupport (p j)) (u j) t)
        atTop (𝓝 0)) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j => u j n) atTop (𝓝 0) := by
  let a (j n : ℕ) := u j n * rayWeight n
  let N (j : ℕ) := wxDegree (p j)
  have hhalf : (1/2 : ℝ) < 1 := by norm_num
  have hw (m : ℕ) (hm : 0 < m) : 0 < rayWeight m :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) hhalf hm.ne')
  have ha : ∀ᶠ j in atTop, ∀ m, |a j m| ≤ M + 1 := by
    filter_upwards [hb] with j hj
    intro m
    by_cases hm : m = 0
    · subst m
      simp only [a, rayWeight, pow_zero, sub_self, mul_zero, abs_zero]
      exact (add_pos hM one_pos).le
    have hp := Nat.pos_of_ne_zero hm
    rw [a, abs_mul, abs_of_pos (hw m hp)]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ?_
    · exact sub_le_self _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) m)
    · rw [abs_le]
      constructor <;> linarith only [hj m hp, sq_nonneg (u j m-1), sq_nonneg (u j m+1)]
  have hz : ∀ j m, N j ≤ m → a j m = 0 := by
    intro j m h
    have h' : m ∉ angularSupport (p j) := fun hmem =>
      (not_lt_of_ge h) (Finset.mem_range.mp (wxDegree_sub _ hmem))
    rw [a, hu j m h', zero_mul]
  have hl := rayTail_recovery (add_pos hM one_pos) ha hz
    (fun r hr hr' => (ht r hr hr').congr'
      (Eventually.of_forall fun j => ray_identity (p j) (u j) (hu j) r)) n
  simpa only [a, mul_div_cancel_right₀ _ (hw n hn).ne', zero_div] using hl.div_const (rayWeight n)

theorem wxMode_tendsto_zero_of_ray {p : ℕ → TrigPoly} {x : ℕ → ℝ} {D : ℝ}
    (hD : 0 < D) (hE : Tendsto (fun j => dirichletEnergy (p j)) atTop (𝓝 D))
    (hray : Tendsto (fun j => angularEnergy (p j) (x j)) atTop (𝓝 0))
    {n : ℕ} (hn : 0 < n) :
    Tendsto (fun j => wxMode (p j) n) atTop (𝓝 0) := by
  let u (j : ℕ) := radialCoeff (p j) (x j)
  let v (j : ℕ) := tangentialCoeff (p j) (x j)
  let g (j : ℕ) := radialComponent (angularSupport (p j)) (u j)
  let f (j : ℕ) := radialComponent (angularSupport (p j)) (v j)
  let e (j : ℕ) (t : ℝ) := t * ((g j t)^2 + (f j t)^2)
  have hg (j : ℕ) : Continuous (g j) := radialComponent_continuous _ _
  have hf (j : ℕ) : Continuous (f j) := radialComponent_continuous _ _
  have he (j : ℕ) : Continuous (e j) :=
    continuous_id.mul (((hg j).pow 2).add ((hf j).pow 2))
  have ht : Tendsto (fun j => ∫ t in (0 : ℝ)..1, e j t) atTop (𝓝 0) :=
    hray.congr' (Eventually.of_forall fun j => angularEnergy_radial (p j) (x j))
  have ht₁ := fun (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) =>
    ray_test_limit hg he (fun j t ht => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg (f j t))) ht) ht hr hr'
  have ht₂ := fun (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) =>
    ray_test_limit hf he (fun j t ht => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg (g j t))) ht) ht hr hr'
  let M := (D + 1) / Real.pi
  have hM : 0 < M := div_pos (add_pos hD one_pos) Real.pi_pos
  have hb : ∀ᶠ j in atTop, ∀ m : ℕ, 0 < m → (u j m)^2 + (v j m)^2 ≤ M := by
    filter_upwards [hE.eventually (Iio_mem_nhds (lt_add_of_pos_right D one_pos))] with j hj
    intro m hm
    exact (wx_rotate_sq (p j) (x j) m).le.trans ((wxMode_le (p j) hm).trans
      (div_le_div_of_nonneg_right (le_of_lt (mem_Iio.mp hj)) Real.pi_pos.le))
  have hu : ∀ j n, n ∉ angularSupport (p j) → u j n = 0 := by
    intro j m h
    obtain ⟨hc, hs⟩ := wx_coeff_zero (p j) m h
    simp [u, radialCoeff, hc, hs]
  have hv : ∀ j n, n ∉ angularSupport (p j) → v j n = 0 := by
    intro j m h
    obtain ⟨hc, hs⟩ := wx_coeff_zero (p j) m h
    simp [v, tangentialCoeff, hc, hs]
  have h₁ := ray_recovery (u := u) hM (hb.mono fun j hj m hm =>
    (le_add_of_nonneg_right (sq_nonneg (v j m))).trans (hj m hm)) hu ht₁ hn
  have h₂ := ray_recovery (u := v) hM (hb.mono fun j hj m hm =>
    (le_add_of_nonneg_left (sq_nonneg (u j m))).trans (hj m hm)) hv ht₂ hn
  have h := (h₁.pow 2).add (h₂.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact h.congr' (Eventually.of_forall fun j => wx_rotate_sq (p j) (x j) n)

#print axioms wxMode_tendsto_zero_of_ray

end SteklovOdd
