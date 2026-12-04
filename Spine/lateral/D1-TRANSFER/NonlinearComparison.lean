import LocalizedDatum

namespace D1Transfer
namespace Localization

open ModifiedNSE Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff

private abbrev X := Euclidean.Space 3

/-- Gaussian heat evolution of a bounded initial velocity at viscosity ν. -/
noncomputable def heatVelocity (ν : ℝ) (a : X → X) (s : ℝ) (y : X) : X :=
  ∫ z, a (y + Real.sqrt (2*ν*s) • z) ∂(stdGaussian X)

private theorem heatVelocity_bound (ν : ℝ) {a : X → X} {A : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ A) (s : ℝ) (y : X) : ‖heatVelocity ν a s y‖ ≤ A := by
  apply (norm_integral_le_of_norm_le_const (C := A) (Eventually.of_forall (fun _ => ha _))).trans
  simp

private theorem heatVelocity_cont (ν : ℝ) {a : X → X} (ca : Continuous a)
    {A : ℝ} (ha : ∀ x, ‖a x‖ ≤ A) :
    Continuous (fun p : ℝ × X => heatVelocity ν a p.1 p.2) := by
  apply continuous_of_dominated (bound := fun _ => A)
  · intro p
    exact (ca.comp (continuous_const.add
      (Real.sqrt (2*ν*p.1) • ContinuousLinearMap.id ℝ X).continuous)).aestronglyMeasurable
  · intro p
    exact Eventually.of_forall (fun _ => ha _)
  · exact integrable_const A
  · apply Eventually.of_forall
    intro z
    apply ca.comp
    exact continuous_snd.add ((Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).smul continuous_const)

private theorem heatVelocity_tendsto (ν : ℝ) (a : ℕ → X → X) (b : X → X)
    (ca : ∀ n, Continuous (a n)) {A : ℝ} (ha : ∀ n x, ‖a n x‖ ≤ A)
    (ab : ∀ y, Tendsto (fun n => a n y) atTop (𝓝 (b y))) (s : ℝ) (x : X) :
    Tendsto (fun n => heatVelocity ν (a n) s x) atTop (𝓝 (heatVelocity ν b s x)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => A)
  · intro n
    exact ((ca n).comp (continuous_const.add
      (Real.sqrt (2*ν*s) • ContinuousLinearMap.id ℝ X).continuous)).aestronglyMeasurable
  · exact integrable_const A
  · exact fun n => Eventually.of_forall (fun _ => ha n _)
  · exact Eventually.of_forall (fun _ => ab _)

private abbrev Z := ℝ × X × X

private noncomputable def comparisonMeasure (t : ℝ) : Measure Z :=
  (volume.restrict (Set.Ioc 0 t)).prod ((stdGaussian X).prod volume)

/-- Pair one component of the heat-propagated quadratic stress with an
integrable scalar test. The variables are source time, standard Gaussian
displacement and the spatial argument of the test, in that order. -/
noncomputable def stressPairing (ν t : ℝ) (a : X → X) (i j : Fin 3) (g : X → ℝ) : ℝ :=
  ∫ p : Z, let x := p.2.2 + Real.sqrt (2*ν*(t-p.1)) • p.2.1
           let u := heatVelocity ν a p.1 x
           g p.2.2 * (u i * u j) ∂(comparisonMeasure t)

theorem stressPairing_tendsto (ν t : ℝ) (a : ℕ → X → X) (b : X → X)
    (ca : ∀ n, Continuous (a n)) {A : ℝ} (ha : ∀ n x, ‖a n x‖ ≤ A)
    (ab : ∀ y, Tendsto (fun n => a n y) atTop (𝓝 (b y)))
    (i j : Fin 3) (g : X → ℝ) (cg : Continuous g) (ig : Integrable g) :
    Tendsto (fun n => stressPairing ν t (a n) i j g) atTop (𝓝 (stressPairing ν t b i j g)) := by
  let loc (p : Z) := p.2.2 + Real.sqrt (2*ν*(t-p.1)) • p.2.1
  let u (f : X → X) (p : Z) := heatVelocity ν f p.1 (loc p)
  let μt : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let : IsFiniteMeasure μt := inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)))
  have ub (n : ℕ) (p : Z) (k : Fin 3) : ‖u (a n) p k‖ ≤ A :=
    (PiLp.norm_apply_le _ k).trans (heatVelocity_bound ν (ha n) _ _)
  have cl : Continuous loc := by dsimp [loc]; fun_prop
  have cu (n : ℕ) (k : Fin 3) : Continuous (fun p => u (a n) p k) := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k
    exact L.continuous.comp ((heatVelocity_cont ν (ca n) (ha n)).comp (continuous_fst.prodMk cl))
  have lim (p : Z) (k : Fin 3) :
      Tendsto (fun n => u (a n) p k) atTop (𝓝 (u b p k)) := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k
    exact L.continuous.continuousAt.tendsto.comp (heatVelocity_tendsto ν a b ca ha ab _ _)
  apply tendsto_integral_of_dominated_convergence (fun p : Z => ‖g p.2.2‖ * (A*A))
  · intro n
    exact ((cg.comp (continuous_snd.comp continuous_snd)).mul ((cu n i).mul (cu n j))).aestronglyMeasurable
  · exact ((ig.norm.comp_snd (stdGaussian X)).comp_snd μt).mul_const (A*A)
  · intro n
    apply Eventually.of_forall
    intro p
    change ‖g p.2.2 * (u (a n) p i * u (a n) p j)‖ ≤ _
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ub n p i) (ub n p j) (norm_nonneg _)
      ((norm_nonneg _).trans (ub n p i))) (norm_nonneg _)
  · exact Eventually.of_forall (fun p => tendsto_const_nhds.mul ((lim p i).mul (lim p j)))

/-- The first nonlinear Duhamel term tested against a smooth solenoidal
field uses its spatial derivatives to pair with the quadratic stress. -/
noncomputable def firstNonlinearPairing (ν t : ℝ) (a φ : X → X) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, stressPairing ν t a i j (fun x =>
    fderiv ℝ (fun y => φ y i) x (Euclidean.basis j))

theorem firstNonlinearPairing_tendsto (ν t : ℝ) (a : ℕ → X → X) (b : X → X)
    (ca : ∀ n, Continuous (a n)) {A : ℝ} (ha : ∀ n x, ‖a n x‖ ≤ A)
    (ab : ∀ y, Tendsto (fun n => a n y) atTop (𝓝 (b y)))
    (φ : X → X) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) :
    Tendsto (fun n => firstNonlinearPairing ν t (a n) φ) atTop (𝓝 (firstNonlinearPairing ν t b φ)) := by
  apply tendsto_finsetSum _ (fun i _ => ?_)
  apply tendsto_finsetSum _ (fun j _ => ?_)
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have hs : ContDiff ℝ ∞ (fun x => φ x i) := L.contDiff.comp hφ
  have cs : ContDiff ℝ ∞ (fun x => fderiv ℝ (fun y => φ y i) x (Euclidean.basis j)) :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have ks : HasCompactSupport (fun x => φ x i) := kφ.comp_left (g := L) (map_zero L)
  exact stressPairing_tendsto ν t a b ca ha ab i j _ cs.continuous
    (cs.continuous.integrable_of_hasCompactSupport (ks.fderiv_apply ℝ _))

#print axioms firstNonlinearPairing_tendsto


/-- Moving a Gaussian translation from the stress to the spatial test
uses translation invariance of Lebesgue measure and Fubini. -/
private theorem swap_heat_test (c : ℝ) (g f : X → ℝ) (cg : Continuous g) (ig : Integrable g)
    (cf : Continuous f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ z, ∫ y, g y * f (y + c • z) ∂volume ∂(stdGaussian X)) =
      ∫ x, (∫ z, g (x - c • z) ∂(stdGaussian X)) * f x := by
  let G (p : X × X) := g (p.2 - c • p.1)
  have cG : Continuous G := cg.comp (continuous_snd.sub
    ((c • ContinuousLinearMap.id ℝ X).continuous.comp continuous_fst))
  have iG : Integrable G ((stdGaussian X).prod volume) := by
    apply (integrable_prod_iff cG.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall (fun z => ig.comp_sub_right (c • z))
    · have eq : (fun z : X => ∫ x, ‖G (z,x)‖) = fun _ => ∫ x, ‖g x‖ := by
        funext z
        simpa [G,sub_eq_add_neg] using integral_add_right_eq_self (fun x => ‖g x‖) (-(c • z))
      rw [eq]
      exact integrable_const _
  have iF : Integrable (fun p : X × X => G p * f p.2) ((stdGaussian X).prod volume) :=
    iG.mul_bdd (cf.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall (fun p => hb p.2))
  calc
    _ = ∫ z, ∫ x, G (z,x) * f x ∂volume ∂(stdGaussian X) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      simpa only [G, add_sub_cancel_right] using
        integral_add_right_eq_self (fun x => g (x - c • z) * f x) (c • z)
    _ = ∫ x, ∫ z, G (z,x) * f x ∂(stdGaussian X) ∂volume :=
      integral_integral_swap (f := fun z x => G (z,x) * f x) iF
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => integral_mul_const _ _)

/-- The comparison integral equals the ordinary weak quadratic heat
term, with the adjoint heat kernel acting on the spatial test function. -/
theorem stressPairing_eq_adjoint_heat (ν t : ℝ) (a : X → X) (ca : Continuous a)
    {A : ℝ} (ha : ∀ x, ‖a x‖ ≤ A) (i j : Fin 3)
    (g : X → ℝ) (cg : Continuous g) (ig : Integrable g) :
    stressPairing ν t a i j g =
      ∫ s in Set.Ioc 0 t, ∫ x : X,
        (∫ z, g (x - Real.sqrt (2*ν*(t-s)) • z) ∂(stdGaussian X)) *
          (heatVelocity ν a s x i * heatVelocity ν a s x j) := by
  let μt := volume.restrict (Set.Ioc (0:ℝ) t)
  let : IsFiniteMeasure μt := inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) t)))
  let f (p : ℝ × X) := heatVelocity ν a p.1 p.2 i * heatVelocity ν a p.1 p.2 j
  have cf : Continuous f := by
    have comp (k : Fin 3) : Continuous (fun p : ℝ × X => heatVelocity ν a p.1 p.2 k) := by
      let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k
      exact L.continuous.comp (heatVelocity_cont ν ca ha)
    exact (comp i).mul (comp j)
  have bf (p : ℝ × X) : ‖f p‖ ≤ A*A := by
    have h (k : Fin 3) := (PiLp.norm_apply_le (heatVelocity ν a p.1 p.2) k).trans (heatVelocity_bound ν ha _ _)
    change ‖heatVelocity ν a p.1 p.2 i * heatVelocity ν a p.1 p.2 j‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (h i) (h j) (norm_nonneg _) ((norm_nonneg _).trans (h i))
  let loc (p : Z) := (p.1, p.2.2 + Real.sqrt (2*ν*(t-p.1)) • p.2.1)
  have cl : Continuous loc := by dsimp [loc]; fun_prop
  let F (p : Z) := g p.2.2 * f (loc p)
  have iF : Integrable F (μt.prod ((stdGaussian X).prod volume)) :=
    ((ig.comp_snd (stdGaussian X)).comp_snd μt).mul_bdd
      (cf.comp cl).aestronglyMeasurable (Eventually.of_forall (fun p => bf (loc p)))
  change (∫ p, F p ∂(μt.prod ((stdGaussian X).prod volume))) = _
  rw [integral_prod (μ := μt) (ν := (stdGaussian X).prod volume) F iF]
  apply integral_congr_ae
  filter_upwards [Integrable.prod_right_ae (μ := μt) (ν := (stdGaussian X).prod volume) iF] with s hs
  rw [integral_prod (μ := stdGaussian X) (ν := volume) (fun p => F (s,p)) hs]
  let c := Real.sqrt (2*ν*(t-s))
  change (∫ z, ∫ y, g y * f (s,y + c • z) ∂volume ∂(stdGaussian X)) =
    ∫ x, (∫ z, g (x - c • z) ∂(stdGaussian X)) * f (s,x)
  exact swap_heat_test c g (fun x => f (s,x)) cg ig
    (cf.comp (continuous_const.prodMk continuous_id)) (B := A*A) (fun x => bf (s,x))

#print axioms stressPairing_eq_adjoint_heat


/-- Against a transverse Fourier test the gradient component removed by
the native Leray projection vanishes. At zero frequency the input of a
divergence multiplier is itself zero. -/
theorem leray_pair_transverse {ξ : X} (v test : Fin 3 → ℂ)
    (ht : ∑ i, (ξ i : ℂ) * test i = 0) (h0 : ξ = 0 → ∀ i, v i = 0) :
    ∑ i, Euclidean.leray ξ v i * test i = ∑ i, v i * test i := by
  by_cases hz : ξ = 0
  · simp [Euclidean.leray,hz,h0 hz]
  · let c : ℂ := (∑ j, (ξ j : ℂ) * v j) / ((‖ξ‖^2 : ℝ) : ℂ)
    have h (i : Fin 3) : Euclidean.leray ξ v i * test i =
        v i * test i - c * ((ξ i : ℂ) * test i) := by
      simp only [Euclidean.leray,if_neg hz,c,div_eq_mul_inv]
      ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, mul_zero, sub_zero]

#print axioms leray_pair_transverse

end Localization
end D1Transfer
