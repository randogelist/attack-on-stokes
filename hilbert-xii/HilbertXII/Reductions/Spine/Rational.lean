import HilbertXII.Reductions.Spine.PrimeLaw

/-! BX112, (186). Move the rational approximation into each prime
coefficient. The resulting formula needs no dyadic integration input. -/
noncomputable section
namespace HilbertXII.Reductions.RationalWeight
open HilbertXII.Dirichlet Filter
open scoped Topology

def truncated (Q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range Q, (1/2 : ℝ) ^ (j+1) / ((j : ℝ)+1)

def factor (Q : ℕ) : ℂ := Complex.ofReal ((truncated Q)⁻¹)

theorem remainder (Q : ℕ) : |truncated Q - Real.log 2| ≤ (1/2 : ℝ)^Q := by
  have ht := Real.abs_log_sub_add_sum_range_le (by norm_num : |(1/2 : ℝ)| < 1) Q
  have hl : Real.log (1-1/2) = -Real.log 2 := by
    rw [show (1-1/2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  rw [hl, ← sub_eq_add_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1/2), pow_succ (1/2 : ℝ) Q] at ht
  calc
    _ ≤ _ := ht
    _ = _ := by ring

theorem half_le (Q : ℕ) (hq : 0 < Q) : 1/2 ≤ truncated Q := by
  unfold truncated
  have ht := Finset.single_le_sum
    (f := fun j : ℕ => (1/2 : ℝ) ^ (j+1) / ((j : ℝ)+1))
    (fun j (_ : j ∈ Finset.range Q) => by positivity) (Finset.mem_range.mpr hq)
  simpa using ht

theorem factor_error (Q : ℕ) (hq : 0 < Q) :
    ‖factor Q - logTwo⁻¹‖ ≤ (2 / Real.log 2) * (1/2 : ℝ)^Q := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := half_le Q hq
  have hd : 0 < truncated Q := by linarith
  have hi : (truncated Q)⁻¹ - (Real.log 2)⁻¹ =
      (Real.log 2 - truncated Q) / (truncated Q * Real.log 2) := by
    field_simp <;> ring
  rw [factor, logTwo, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, hi, abs_div, abs_mul,
    abs_of_pos hd, abs_of_pos hl, abs_sub_comm]
  calc
    _ ≤ (1/2 : ℝ)^Q / (1/2 * Real.log 2) :=
      div_le_div₀ (by positivity) (remainder Q) (by positivity)
        (mul_le_mul_of_nonneg_right hc hl.le)
    _ = _ := by field_simp <;> ring

variable {G : Type*} [Group G] [Fintype G]
  {A : PrimeIndex} {σ : ℕ → G} {w : ℕ → ℂ} {f : G → ℂ}

def weights (A : PrimeIndex) (w : ℕ → ℂ) (p : ℕ) := factor (A.Q p) * w p

theorem fast {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B)
    (he : A.Fast (fun p => w p - f (σ p))) :
    A.Fast (fun p => weights A w p - logTwo⁻¹ * f (σ p)) := by
  obtain ⟨R, ρ, hρ, h1, he⟩ := he
  let r := max (1/2 : ℝ) ρ
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / Real.log 2 * B + ‖logTwo⁻¹‖ * |R|, r,
    lt_of_lt_of_le hρ (le_max_right _ _), max_lt (by norm_num) h1, ?_⟩
  filter_upwards [he] with p hp
  have ht := factor_error _ (A.pos p)
  have hq : (1/2 : ℝ) ^ A.Q p ≤ r ^ A.Q p :=
    pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _
  have hr : ρ ^ A.Q p ≤ r ^ A.Q p := pow_le_pow_left₀ hρ.le (le_max_right _ _) _
  have hx : ‖factor (A.Q p) - logTwo⁻¹‖ ≤ 2 / Real.log 2 * r ^ A.Q p :=
    ht.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have hy : ‖w p - f (σ p)‖ ≤ |R| * r ^ A.Q p :=
    hp.trans (mul_le_mul (le_abs_self R) hr (by positivity) (abs_nonneg _))
  rw [weights, show factor (A.Q p) * w p - logTwo⁻¹ * f (σ p) =
    (factor (A.Q p) - logTwo⁻¹) * w p + logTwo⁻¹ * (w p - f (σ p)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ 2 / Real.log 2 * r ^ A.Q p * B + ‖logTwo⁻¹‖ * (|R| * r ^ A.Q p) :=
      add_le_add (mul_le_mul hx (hb p) (norm_nonneg _) ((norm_nonneg _).trans hx))
        (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    _ = _ := by ring

/-- The actual prime pair, without convolution or an analytic prefactor. -/
def right (A : PrimeIndex) (w : ℕ → ℂ) (s : ℂ) :=
  A.primeSum (weights A w) s - A.primeSum (weights A w) (2*s-1)

theorem boundary (law : A.PrimeLaw σ) (hf : ClassInvariant f)
    {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B) (he : A.Fast (fun p => w p - f (σ p))) :
    (∀ s : ℂ, 1 < s.re → Summable (A.term (weights A w) s)) ∧
    Tendsto (A.pairedCut (weights A w)) atTop (𝓝 (avg f)) ∧
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 1 ∧ V 1 = avg f ∧
      ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re → V s = right A w s := by
  let g : G → ℂ := fun t => logTwo⁻¹ * f t
  have hg : ClassInvariant g := by
    intro u v
    simp only [g, hf u v]
  have hmean : avg g = logTwo⁻¹ * avg f := by
    unfold avg g
    rw [← Finset.mul_sum, mul_left_comm]
  have he' : A.Fast (fun p => weights A w p - g (σ p)) := fast (σ := σ) (f := f) hb he
  have hsum : Summable (fun p => (weights A w p - (g ∘ σ) p) / (A.Q p : ℂ)) := by
    have hterm : A.term (fun p => weights A w p - g (σ p)) 1 =
        fun p => (weights A w p - (g ∘ σ) p) / (A.Q p : ℂ) := by
      funext p
      simp only [PrimeIndex.term, Complex.cpow_one, Function.comp_apply]
    rw [← hterm]
    exact law.fast_abs _ he' 1
  have ht := A.moving_limit (law.moving_mean g hg) hsum
  rw [hmean, mul_right_comm, inv_mul_cancel₀ logTwo_ne, one_mul] at ht
  have hd : HasSum (fun j : ℕ => if j = 0 then logTwo⁻¹ else 0) logTwo⁻¹ :=
    hasSum_ite_eq 0 _
  have hx := A.boundary_of_fast (w := weights A w) law 1 hd g hg he'
  refine ⟨hx.absolute, ?_, ?_⟩
  · exact ht.congr' (Eventually.of_forall fun X => (A.pairedCut_eq_moving _ X).symm)
  obtain ⟨V, ha, hv, heq⟩ := hx.extendsAt
  have hn : normalizer 1 ≠ 0 := by rw [normalizer_one]; exact inv_ne_zero logTwo_ne
  refine ⟨fun s => V s / normalizer s, ha.div normalizer_analytic hn, ?_, ?_⟩
  · change V 1 / normalizer 1 = avg f
    rw [hv, Nat.cast_one, one_mul, hmean, normalizer_one, mul_comm, mul_div_cancel_right₀ _
      (inv_ne_zero logTwo_ne)]
  · filter_upwards [heq, normalizer_analytic.continuousAt.tendsto.eventually_ne hn] with s hs hne hr
    rw [hs hr, PrimeIndex.rightSeries, Nat.cast_one, one_mul, mul_comm, mul_div_cancel_right₀ _ hne]
    <;> rfl

theorem bounded_of_fast (he : A.Fast (fun p => w p - f (σ p))) :
    ∃ B : ℝ, ∀ p, ‖w p‖ ≤ B := by
  obtain ⟨R, ρ, hρ, h1, hr⟩ := he
  obtain ⟨N, hN⟩ := eventually_atTop.1 hr
  let D := ∑ p ∈ Finset.range N, ‖w p‖
  let C := ∑ t, ‖f t‖
  refine ⟨max D (|R| + C), fun p => ?_⟩
  rcases lt_or_ge p N with hp | hp
  · exact (Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr hp)).trans (le_max_left _ _)
  · have hsmall : R * ρ ^ A.Q p ≤ |R| :=
      (mul_le_mul_of_nonneg_right (le_abs_self R) (pow_nonneg hρ.le _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hρ.le h1.le))
    have hc : ‖f (σ p)‖ ≤ C := Finset.single_le_sum (f := fun g => ‖f g‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    apply le_trans _ (le_max_right _ _)
    calc
      ‖w p‖ = ‖w p - f (σ p) + f (σ p)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((hN p hp).trans hsmall) hc)

/-- The same fiber average as r4, evaluated by the modified prime
weights (186). Both boundary interpretations are derived without hb. -/
theorem seed_boundary {C : Type*} [CommGroup C] [Fintype C]
    {cls : ℕ → C} {a : Seed} {π : G →* C} {u : G → ℂ} {y : ℂ}
    (law : A.PrimeLaw σ) (ha : A.Comparison cls a π σ u y) (g : C) :
    let v := A.weights cls a g
    Tendsto (fun X => (Fintype.card C : ℂ) * A.pairedCut (weights A v) X)
      atTop (𝓝 (fiberAvg π g u)) ∧
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 1 ∧ V 1 = fiberAvg π g u ∧
      ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re → V s = (Fintype.card C : ℂ) * right A v s := by
  intro v
  have he := A.fast_replacement ha g
  obtain ⟨B, hb⟩ := bounded_of_fast (A := A) (w := v) (f := selectedClass π g u) (σ := σ) he
  obtain ⟨_, ht, V, hV, h1, hh⟩ := boundary (w := v) law (selected_invariant π g u) hb he
  have hc : AnalyticAt ℂ (fun _ : ℂ => (Fintype.card C : ℂ)) 1 := analyticAt_const
  rw [← selected_average]
  refine ⟨ht.const_mul _, fun s => (Fintype.card C : ℂ) * V s, hc.mul hV, ?_, ?_⟩
  · exact congrArg (fun z : ℂ => (Fintype.card C : ℂ) * z) h1
  · filter_upwards [hh] with s hs hright
    rw [hs hright]

end HilbertXII.Reductions.RationalWeight
end
