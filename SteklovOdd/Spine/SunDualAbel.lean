import Spine.SunKrad
import Spine.SunAbelPair

/-! A dual bound on finite trials controls the quadratic form of the
Abel-regularized logarithmic kernel. Testing a finite potential recovers
the two squared moments at every positive frequency. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem sunDual_finsupp (s : Finset ℕ) (f : ℕ → ℝ) :
    ∃ c : ℕ →₀ ℝ, ∀ w : ℕ → ℝ → ℝ, (∀ i, w i 0 = 0) →
      c.sum w = ∑ i ∈ s, w i (f i) := by
  let c : ℕ →₀ ℝ := Finsupp.onFinset s (fun i => if i ∈ s then f i else 0)
    (fun i h => by by_contra hn; simp [hn] at h)
  have hc : c.support ⊆ s := by
    intro i hi
    have hz := Finsupp.mem_support_iff.mp hi
    by_contra hn
    simp [c, Finsupp.onFinset_apply, hn] at hz
  refine ⟨c, fun w hw => ?_⟩
  rw [Finsupp.sum_of_support_subset c hc w (fun i _ => hw i)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [c, Finsupp.onFinset_apply, if_pos hi]

private theorem sunDual_trial (N : ℕ) (a b : ℕ → ℝ) :
    ∃ p : TrigPoly,
      (∀ x, trigEval p x = ∑ i ∈ Finset.range N,
        (a i * Real.cos (((i+1 : ℕ) : ℝ)*x) + b i * Real.sin (((i+1 : ℕ) : ℝ)*x))) ∧
      dirichletEnergy p = Real.pi * ∑ i ∈ Finset.range N,
        ((i+1 : ℕ) : ℝ) * ((a i)^2 + (b i)^2) := by
  obtain ⟨A, hA⟩ := sunDual_finsupp ((Finset.range N).image Nat.succ) (fun n => a (n-1))
  obtain ⟨B, hB⟩ := sunDual_finsupp (Finset.range N) b
  have hC (w : ℕ → ℝ → ℝ) (hw : ∀ i, w i 0 = 0) :
      A.sum w = ∑ i ∈ Finset.range N, w (i+1) (a i) := by
    rw [hA w hw, Finset.sum_image (g := Nat.succ) (fun _ _ _ _ h => Nat.succ.inj h)] <;> simp
  refine ⟨(A, B), ?_, ?_⟩
  · intro x
    simp only [trigEval]
    rw [hC (fun i c => c * Real.cos ((i : ℝ)*x)) (by simp),
        hB (fun i c => c * Real.sin (((i+1 : ℕ) : ℝ)*x)) (by simp), Finset.sum_add_distrib]
  · simp only [dirichletEnergy]
    rw [hC (fun i c => (i : ℝ) * c^2) (by simp),
        hB (fun i c => ((i+1 : ℕ) : ℝ) * c^2) (by simp)]
    simp only [mul_add, Finset.sum_add_distrib]

private noncomputable def sunDual_C (g : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  g x * Real.cos (((i+1 : ℕ) : ℝ) * x)

private noncomputable def sunDual_S (g : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  g x * Real.sin (((i+1 : ℕ) : ℝ) * x)

private theorem sunDual_moments {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : Integrable g μ) (i : ℕ) :
    Integrable (sunDual_C g i) μ ∧ Integrable (sunDual_S g i) μ := by
  have hc : Continuous (fun x : ℝ => Real.cos (((i+1 : ℕ) : ℝ)*x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hs : Continuous (fun x : ℝ => Real.sin (((i+1 : ℕ) : ℝ)*x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact ⟨Integrable.mul_bdd (c := 1) hg hc.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _),
    Integrable.mul_bdd (c := 1) hg hs.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)⟩

private theorem sunDual_partial {E : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hg : IntegrableOn g E) (hk : 0 < k)
    (hp : ∀ p : TrigPoly, Real.pi * (∫ x in E, g x * trigEval p x)^2 ≤ k * dirichletEnergy p)
    (N : ℕ) :
    (∑ i ∈ Finset.range N,
      ((∫ x in E, sunDual_C g i x)^2 + (∫ x in E, sunDual_S g i x)^2) / ((i+1 : ℕ) : ℝ)) ≤ k := by
  let C (i : ℕ) := ∫ x in E, sunDual_C g i x
  let S (i : ℕ) := ∫ x in E, sunDual_S g i x
  let n (i : ℕ) := ((i+1 : ℕ) : ℝ)
  let a (i : ℕ) := C i / n i
  let b (i : ℕ) := S i / n i
  let Q := ∑ i ∈ Finset.range N, ((C i)^2 + (S i)^2) / n i
  obtain ⟨p, ht, he⟩ := sunDual_trial N a b
  let F (i : ℕ) (x : ℝ) := a i * sunDual_C g i x + b i * sunDual_S g i x
  have hi (i : ℕ) : IntegrableOn (F i) E :=
    ((sunDual_moments hg i).1.const_mul (a i)).add ((sunDual_moments hg i).2.const_mul (b i))
  have hF (x : ℝ) : g x * trigEval p x = ∑ i ∈ Finset.range N, F i x := by
    rw [ht, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold F sunDual_C sunDual_S
    ring
  have hQ : (∫ x in E, g x * trigEval p x) = Q := by
    simp only [hF]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold F
    rw [integral_add ((sunDual_moments hg i).1.const_mul (a i))
      ((sunDual_moments hg i).2.const_mul (b i)), integral_const_mul, integral_const_mul]
    change a i * C i + b i * S i = _
    unfold a b
    ring
  have hE : dirichletEnergy p = Real.pi * Q := by
    rw [he]
    refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
    intro i _
    change n i * ((a i)^2 + (b i)^2) = _
    have hn : 0 < n i := Nat.cast_pos.mpr (Nat.succ_pos i)
    unfold a b
    field_simp <;> ring
  have h := hp p
  rw [hQ, hE, mul_left_comm k Real.pi] at h
  have h' := le_of_mul_le_mul_left h Real.pi_pos
  change Q ≤ k
  by_contra! hlt
  exact (not_lt_of_ge h') (by rw [pow_two]; exact mul_lt_mul_of_pos_right hlt (hk.trans hlt))

theorem sun_dual_abel_rad {E : Set ℝ} {g : ℝ → ℝ} {k r : ℝ}
    (hg : IntegrableOn g E) (hk : 0 < k)
    (hp : ∀ p : TrigPoly, Real.pi * (∫ x in E, g x * trigEval p x)^2 ≤ k * dirichletEnergy p)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun x => g x * ∫ y in E, sunKrad r (x-y) * g y) E ∧
    (∫ x in E, g x * ∫ y in E, sunKrad r (x-y) * g y) ≤ k := by
  let μ := (volume : Measure ℝ).restrict E
  have : SFinite μ := by unfold μ; infer_instance
  have hw : Integrable g μ := hg
  let c (i : ℕ) := r^(i+1) / ((i+1 : ℕ) : ℝ)
  let F (i : ℕ) (p : ℝ × ℝ) := c i *
    (sunDual_C g i p.1 * sunDual_C g i p.2 + sunDual_S g i p.1 * sunDual_S g i p.2)
  let G (p : ℝ × ℝ) := |g p.1| * |g p.2|
  let f (p : ℝ × ℝ) := g p.1 * (sunKrad r (p.1-p.2) * g p.2)
  have hc (i : ℕ) := (sunDual_moments hw i).1.mul_prod (sunDual_moments hw i).1
  have hs (i : ℕ) := (sunDual_moments hw i).2.mul_prod (sunDual_moments hw i).2
  have hi (i : ℕ) : Integrable (F i) (μ.prod μ) := ((hc i).add (hs i)).const_mul (c i)
  have hG : Integrable G (μ.prod μ) := hw.abs.mul_prod hw.abs
  have hpos (p : ℝ × ℝ) : 0 ≤ G p := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have he (i : ℕ) (p : ℝ × ℝ) :
      F i p = c i * Real.cos (((i+1 : ℕ) : ℝ)*(p.1-p.2)) * (g p.1 * g p.2) := by
    rw [mul_sub, Real.cos_sub]
    unfold F sunDual_C sunDual_S
    ring
  have hbound (i : ℕ) (p : ℝ × ℝ) : |F i p| ≤ r ^ i * G p := by
    have hn : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
    have h₀ : 0 ≤ c i := div_nonneg (pow_nonneg hr.1.le _) (zero_le_one.trans hn)
    have hu : c i ≤ r^i := by
      refine (div_le_self (pow_nonneg hr.1.le _) hn).trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le
    rw [he, abs_mul, abs_mul, abs_of_nonneg h₀, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right h₀ (Real.abs_cos_le_one _)).trans hu) (hpos p)
  have hsum (p : ℝ × ℝ) : HasSum (fun i => F i p) (f p) := by
    refine (((sunKrad_hasSum hr (p.1-p.2)).mul_right (g p.2)).mul_left (g p.1)).congr_fun ?_
    intro i
    rw [he]
    unfold c
    ring
  obtain ⟨hint, hlim⟩ := sunAbel_transfer hr hi hG hpos hbound hsum
  have hle : (∫ p, f p ∂μ.prod μ) ≤ k := by
    refine le_of_tendsto hlim (Eventually.of_forall ?_)
    intro N
    refine le_trans ?_ (sunDual_partial hg hk hp N)
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_le_sum ?_
    intro i _
    unfold F
    rw [integral_const_mul, integral_add (hc i) (hs i), integral_prod_mul, integral_prod_mul]
    let C := ∫ x, sunDual_C g i x ∂μ
    let S := ∫ x, sunDual_S g i x ∂μ
    let A := (C^2 + S^2) / ((i+1 : ℕ) : ℝ)
    have hA : 0 ≤ A := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
    change c i * (C * C + S * S) ≤ A
    refine le_trans (b := r^(i+1) * A) ?_
      (mul_le_of_le_one_left hA (pow_le_one₀ hr.1.le hr.2.le))
    unfold c A
    exact le_of_eq (by ring)
  have hleft := hint.integral_prod_left
  rw [integral_prod f hint] at hle
  simp only [f, integral_const_mul] at hleft hle
  exact ⟨hleft, hle⟩

#print axioms sun_dual_abel_rad

end SteklovOdd
