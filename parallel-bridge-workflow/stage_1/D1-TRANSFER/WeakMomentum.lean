import ModifiedNSE.AllDimensions

namespace D1Transfer.WeakMomentum

open ModifiedNSE MeasureTheory Filter
open scoped ContDiff BigOperators Topology

variable {d : ℕ}
local notation "X" => Euclidean.Space d
local notation "Field" => Euclidean.Field d
private abbrev comp (f : Field) (i : Fin d) (x : X) := f x i
private noncomputable def D (j : Fin d) (f : X → ℝ) (x : X) := fderiv ℝ f x (Euclidean.basis j)
private noncomputable def pair (f g : X → ℝ) := ∫ x, f x * g x

private theorem cs {f : Field} (h : ContDiff ℝ ∞ f) (i : Fin d) : ContDiff ℝ ∞ (comp f i) := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  exact L.contDiff.comp h

private theorem ks {f : Field} (h : HasCompactSupport f) (i : Fin d) : HasCompactSupport (comp f i) := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  exact h.comp_left (g := L) (map_zero L)

private theorem ds {f : X → ℝ} (h : ContDiff ℝ ∞ f) (j : Fin d) : ContDiff ℝ ∞ (D j f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem dc {f : Field} (h : ContDiff ℝ ∞ f) (j i : Fin d) :
    D j (comp f i) = comp (Euclidean.spatialDerivative f j) i := by
  funext x
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  exact congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis j))
    ((L.hasFDerivAt.comp x ((h.differentiable (by simp) x).hasFDerivAt)).fderiv)

private theorem piInt {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    Integrable (fun x => f x * g x) :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport kg.mul_left

private theorem ibp {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (kg : HasCompactSupport g) (j : Fin d) : pair (D j f) g = -pair f (D j g) := by
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (piInt (ds hf j) hg kg) (piInt hf (ds hg j) (kg.fderiv_apply ℝ _)) (piInt hf hg kg)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  change pair f (D j g) = -pair (D j f) g at H
  linarith only [H]

private theorem div_components {f : Field} (h : ContDiff ℝ ∞ f) (x : X) :
    ∑ i : Fin d, D i (comp f i) x = Euclidean.divergence f x := by
  simp only [dc h, comp, Euclidean.divergence]

private theorem lap_components {f : Field} (h : ContDiff ℝ ∞ f) (i : Fin d) (x : X) :
    ∑ j : Fin d, D j (D j (comp f i)) x = Euclidean.laplacian f x i := by
  have hd (j : Fin d) : ContDiff ℝ ∞ (Euclidean.spatialDerivative f j) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  have hh (j : Fin d) : D j (D j (comp f i)) x =
      fderiv ℝ (Euclidean.spatialDerivative f j) x (Euclidean.basis j) i := by
    rw [dc h, dc (hd j)]
    rfl
  simp only [hh,Euclidean.laplacian]
  exact (map_sum (PiLp.proj 2 (fun _ : Fin d => ℝ) i : X →L[ℝ] ℝ) _ _).symm

private theorem conv_components {u : Field} (h : ContDiff ℝ ∞ u) (i : Fin d) (x : X) :
    ∑ j : Fin d, u x j * D j (comp u i) x = fderiv ℝ u x (u x) i := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  have split : (∑ j : Fin d, u x j • Euclidean.basis j) = u x := by
    ext k
    change (PiLp.proj 2 (fun _ : Fin d => ℝ) k : X →L[ℝ] ℝ) (∑ j : Fin d, u x j • Euclidean.basis j) = u x k
    rw [map_sum]
    simp [Euclidean.basis, PiLp.smul_apply, EuclideanSpace.single_apply]
  have H := congrArg (fun z : X => L (fderiv ℝ u x z)) split
  simp only [map_sum, map_smul, smul_eq_mul] at H
  simp only [dc h]
  exact H

noncomputable def velocityPair (u φ : Field) : ℝ := ∑ i : Fin d, pair (comp u i) (comp φ i)

noncomputable def transportPair (u φ : Field) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, pair (fun x => u x i * u x j) (D j (comp φ i))

private theorem sum_pair_right (f : X → ℝ) (g : Fin d → X → ℝ)
    (hi : ∀ j, Integrable (fun x => f x * g j x)) :
    ∑ j : Fin d, pair f (g j) = pair f (fun x => ∑ j : Fin d, g j x) := by
  simp only [pair, Finset.mul_sum, integral_finsetSum _ (fun j _ => hi j)]

private theorem sum_pair_left (f : Fin d → X → ℝ) (g : X → ℝ)
    (hi : ∀ j, Integrable (fun x => f j x * g x)) :
    ∑ j : Fin d, pair (f j) g = pair (fun x => ∑ j : Fin d, f j x) g := by
  simp only [pair, Finset.sum_mul, integral_finsetSum _ (fun j _ => hi j)]

/-- A compact solenoidal test eliminates any smooth pressure gradient
in the physical momentum equation, on either lifted domain. -/
theorem pressure_pair_zero {p : X → ℝ} {φ : Field}
    (hp : ContDiff ℝ ∞ p) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (divφ : ∀ x, Euclidean.divergence φ x = 0) : velocityPair (Euclidean.gradient p) φ = 0 := by
  change ∑ i : Fin d, pair (D i p) (comp φ i) = 0
  have h (i : Fin d) := ibp hp (cs hφ i) (ks kφ i) i
  simp only [h, Finset.sum_neg_distrib]
  rw [sum_pair_right p (fun i => D i (comp φ i)) (fun i =>
    piInt hp (ds (cs hφ i) i) ((ks kφ i).fderiv_apply ℝ _))]
  simp only [div_components hφ, divφ, pair, mul_zero, integral_zero, neg_zero]

/-- The two integrations by parts in viscosity move the entire native
Laplacian from the velocity to the compact test. -/
theorem laplacian_pair {u φ : Field} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (kφ : HasCompactSupport φ) :
    velocityPair (Euclidean.laplacian u) φ = velocityPair u (Euclidean.laplacian φ) := by
  apply Finset.sum_congr rfl
  intro i _
  have both (j : Fin d) : pair (D j (D j (comp u i))) (comp φ i) =
      pair (comp u i) (D j (D j (comp φ i))) := by
    rw [ibp (ds (cs hu i) j) (cs hφ i) (ks kφ i), ibp (cs hu i) (ds (cs hφ i) j)
      ((ks kφ i).fderiv_apply ℝ _), neg_neg]
  have hleft := sum_pair_left (fun j => D j (D j (comp u i))) (comp φ i)
    (fun j => piInt (ds (ds (cs hu i) j) j) (cs hφ i) (ks kφ i))
  have hright := sum_pair_right (comp u i) (fun j => D j (D j (comp φ i)))
    (fun j => piInt (cs hu i) (ds (ds (cs hφ i) j) j) (((ks kφ i).fderiv_apply ℝ _).fderiv_apply ℝ _))
  simp only [lap_components hu] at hleft
  simp only [lap_components hφ] at hright
  exact hleft.symm.trans ((Finset.sum_congr rfl (fun j _ => both j)).trans hright)


private theorem prodD {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin d) :
    D j (fun x => f x * g x) = fun x => D j f x * g x + f x * D j g x := by
  funext x
  have H := congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis j))
    (((hf.differentiable (by simp) x).hasFDerivAt.mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv)
  simpa [D, add_comm, mul_comm, Pi.mul_def] using H

/-- Divergence-free transport moves one derivative onto the compact test.
All integrals use ordinary whole-space volume, also for periodic lifts. -/
theorem convection_pair {u φ : Field} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (kφ : HasCompactSupport φ) (divu : ∀ x, Euclidean.divergence u x = 0) :
    velocityPair (fun x => fderiv ℝ u x (u x)) φ = -transportPair u φ := by
  unfold velocityPair transportPair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let f := comp u i
  let g := comp φ i
  have hf : ContDiff ℝ ∞ f := cs hu i
  have hg : ContDiff ℝ ∞ g := cs hφ i
  have kg : HasCompactSupport g := ks kφ i
  let A (j : Fin d) := pair (fun x => comp u j x * D j f x) g
  let B (j : Fin d) := pair (fun x => f x * comp u j x) (D j g)
  let C (j : Fin d) := pair (D j (comp u j)) (fun x => f x * g x)
  have byParts (j : Fin d) : A j = -(C j + B j) := by
    let v := comp u j
    have hv : ContDiff ℝ ∞ v := cs hu j
    have H := ibp hf (hv.mul hg) (show HasCompactSupport (fun x => v x * g x) from kg.mul_left) j
    change pair (D j f) (fun x => v x * g x) = -pair f (D j (fun x => v x * g x)) at H
    rw [prodD hv hg] at H
    unfold pair at H
    simp only [mul_add] at H
    have i₁ := piInt hf ((ds hv j).mul hg) kg.mul_left
    have i₂ := piInt hf (hv.mul (ds hg j)) (kg.fderiv_apply ℝ _).mul_left
    rw [integral_add (by exact i₁) (by exact i₂)] at H
    simpa only [A, B, C, pair, v, mul_assoc, mul_left_comm, mul_comm] using H
  have z : ∑ j : Fin d, C j = 0 := by
    change ∑ j : Fin d, pair (D j (comp u j)) (fun x => f x * g x) = 0
    rw [sum_pair_left _ _ (fun j => piInt (ds (cs hu j) j) (hf.mul hg) kg.mul_left)]
    simp only [div_components hu, divu, pair, zero_mul, integral_zero]
  have sumA : ∑ j : Fin d, A j = pair (comp (fun x => fderiv ℝ u x (u x)) i) g := by
    change (∑ j : Fin d, pair (fun x => comp u j x * D j (comp u i) x) g) = _
    rw [sum_pair_left _ _ (fun j => piInt ((cs hu j).mul (ds hf j)) hg kg)]
    exact congrArg (fun h => pair h g) (funext (conv_components hu i))
  rw [← sumA]
  simp only [byParts, Finset.sum_neg_distrib, Finset.sum_add_distrib, z, zero_add]
  rfl

#print axioms pressure_pair_zero
#print axioms laplacian_pair
#print axioms convection_pair


/-- Pressure-free weak momentum balance for any smooth spatial slice
satisfying the physical equation with acceleration w. -/
theorem weak_momentum_of_equation {ν : ℝ} {w u φ : Field} {p : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (hp : ContDiff ℝ ∞ p) (hφ : ContDiff ℝ ∞ φ)
    (kφ : HasCompactSupport φ) (divu : ∀ x, Euclidean.divergence u x = 0)
    (divφ : ∀ x, Euclidean.divergence φ x = 0)
    (eq : ∀ x, w x + fderiv ℝ u x (u x) + Euclidean.gradient p x = ν • Euclidean.laplacian u x) :
    velocityPair w φ = transportPair u φ + ν * velocityPair u (Euclidean.laplacian φ) := by
  let l := Euclidean.laplacian u
  let c (x : X) := fderiv ℝ u x (u x)
  let g := Euclidean.gradient p
  have hc : ContDiff ℝ ∞ c := (hu.fderiv_right (by simp)).clm_apply hu
  have hl (i : Fin d) : ContDiff ℝ ∞ (comp l i) := by
    have H (j : Fin d) := ds (ds (cs hu i) j) j
    have he (x : X) := lap_components hu i x
    have eq : comp l i = fun x => ∑ j : Fin d, D j (D j (comp u i)) x := funext (fun x => (he x).symm)
    rw [eq]
    exact ContDiff.sum (fun j _ => H j)
  have hpair (i : Fin d) : pair (comp w i) (comp φ i) = ν * pair (comp l i) (comp φ i) -
      pair (comp c i) (comp φ i) - pair (comp g i) (comp φ i) := by
    let ψ := comp φ i
    have hg : ContDiff ℝ ∞ (comp g i) := ds hp i
    have il := piInt (hl i) (cs hφ i) (ks kφ i)
    have ic := piInt (cs hc i) (cs hφ i) (ks kφ i)
    have ig := piInt hg (cs hφ i) (ks kφ i)
    have he (x : X) : comp w i x * ψ x =
        ν * (comp l i x * ψ x) - comp c i x * ψ x - comp g i x * ψ x := by
      have hh := congrArg (fun z : X => z i) (eq x)
      change comp w i x + comp c i x + comp g i x = ν * comp l i x at hh
      linear_combination ψ x * hh
    unfold pair
    change (∫ x, comp w i x * ψ x) = _
    simp_rw [he]
    calc
      _ = (∫ x, ν * (comp l i x * ψ x) - comp c i x * ψ x) - ∫ x, comp g i x * ψ x :=
        integral_sub ((il.const_mul ν).sub ic) ig
      _ = _ := by
        congr 1
        exact (integral_sub (il.const_mul ν) ic).trans (by rw [integral_const_mul])
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpair i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at H
  change velocityPair w φ = ν * velocityPair l φ - velocityPair c φ - velocityPair g φ at H
  dsimp only [l, c, g] at H
  rw [laplacian_pair hu hφ kφ, convection_pair hu hφ kφ divu, pressure_pair_zero hp hφ kφ divφ] at H
  linarith only [H]

/-- Every active whole-space slice satisfies the tested balance, including
the native right derivative at the initial time. -/
theorem euclidean_weak_momentum {ν : ℝ} {a : Euclidean.Datum d}
    {u : Euclidean.Velocity d} {p : Euclidean.Pressure d} {τ : ENNReal}
    (e : Euclidean.Evolution ν a u p τ) {s : ℝ} (hs : Euclidean.Active τ s)
    (φ : Field) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (divφ : ∀ x, Euclidean.divergence φ x = 0) :
    velocityPair (fun x => derivWithin (fun t => u t x) (Set.Ici 0) s) φ =
      transportPair (u s) φ + ν * velocityPair (u s) (Euclidean.laplacian φ) := by
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × X → F}
      (hf : ContDiffOn ℝ ∞ f {z | Euclidean.Active τ z.1}) :
      ContDiff ℝ ∞ (fun x => f (s,x)) := contDiffOn_univ.mp
    (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => hs))
  exact weak_momentum_of_equation (slice e.velocity_smooth) (slice e.pressure_smooth)
    hφ kφ (e.solenoidal s hs) divφ (e.equation s hs)

/-- The transport and diffusion terms only sample the velocity on the
closed support of the spatial test. -/
theorem tested_terms_congr {u v φ : Field} (hφ : ContDiff ℝ ∞ φ)
    (eq : Set.EqOn u v (tsupport φ)) :
    transportPair u φ = transportPair v φ ∧
      velocityPair u (Euclidean.laplacian φ) = velocityPair v (Euclidean.laplacian φ) := by
  have sub (j i : Fin d) : tsupport (D j (comp φ i)) ⊆ tsupport φ := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    exact (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_comp_subset (g := L) (map_zero L) φ)
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport φ
    · simp [eq hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (sub j i h))]
  · apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport φ
    · simp [comp, eq hx]
    · have hzero (j : Fin d) : D j (D j (comp φ i)) x = 0 := by
        simp [D, fderiv_of_notMem_tsupport ℝ (fun h => hx (sub j i h))]
      have hz := lap_components hφ i x
      simp only [hzero, Finset.sum_const_zero] at hz
      simp [comp, ← hz]

#print axioms tested_terms_congr
#print axioms weak_momentum_of_equation
#print axioms euclidean_weak_momentum

private noncomputable def testAt (φ : Field) (x : X) : X →L[ℝ] ℝ :=
  ∑ i : Fin d, (φ x i) • PiLp.proj 2 (fun _ : Fin d => ℝ) i

private theorem testAt_apply (φ : Field) (x y : X) :
    testAt φ x y = ∑ i : Fin d, y i * φ x i := by
  simp [testAt, mul_comm]

private theorem testAt_cont {S : Set (ℝ × X)} {U : ℝ × X → X} {φ : Field}
    (hu : ContinuousOn U S) (hφ : Continuous φ) :
    ContinuousOn (fun z : ℝ × X => testAt φ z.2 (U z)) S := by
  simp only [testAt_apply]
  have component (i : Fin d) : ContinuousOn (fun z : ℝ × X => U z i * φ z.2 i) S := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    exact (L.continuous.comp_continuousOn hu).mul (L.continuous.comp (hφ.comp continuous_snd)).continuousOn
  exact continuousOn_finsetSum _ (fun i _ => component i)

private theorem velocityPair_eq_integral {u φ : Field} (hu : Continuous u) (hφ : ContDiff ℝ ∞ φ)
    (kφ : HasCompactSupport φ) :
    velocityPair u φ = ∫ x, testAt φ x (u x) := by
  simp only [testAt_apply, velocityPair, pair]
  rw [integral_finsetSum]
  intro i _
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  exact ((L.continuous.comp hu).mul
    (cs hφ i).continuous).integrable_of_hasCompactSupport (ks kφ i).mul_left

/-- Integrating the actual spatial acceleration against a fixed compact test
recovers its entire velocity increment on a closed time interval. -/
theorem velocityPair_increment {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {u : ℝ → Field} (φ : Field) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × X => u z.1 z.2) (Set.Icc a b ×ˢ Set.univ)) :
    ∀ rate : ℝ → ℝ, (∀ s ∈ Set.Ioo a b,
      velocityPair (fun x => derivWithin (fun t => u t x) (Set.Ici 0) s) φ = rate s) →
      IntervalIntegrable rate volume a b ∧
        velocityPair (u b) φ - velocityPair (u a) φ = ∫ s in a..b, rate s := by
  intro rate hrate
  let J := Set.Icc a b
  let S := J ×ˢ (Set.univ : Set X)
  let K := tsupport φ
  let U (z : ℝ × X) := u z.1 z.2
  let V (z : ℝ × X) := fderivWithin ℝ U S z (1,0)
  let F (z : ℝ × X) := testAt φ z.2 (U z)
  let G (z : ℝ × X) := testAt φ z.2 (V z)
  have ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have cv' : ContDiffOn ℝ ∞ V S := (hu.fderivWithin ud (by simp)).clm_apply contDiffOn_const
  have cv := cv'.continuousOn
  have cf : ContinuousOn F S := testAt_cont hu.continuousOn hφ.continuous
  have cg : ContinuousOn G S := testAt_cont cv hφ.continuous
  have sub : J ×ˢ K ⊆ S := fun _ hz => ⟨hz.1, Set.mem_univ _⟩
  let m := (volume : Measure ℝ).restrict (Set.Ioc a b)
  let μ := (volume : Measure X).restrict K
  have ig : Integrable G (m.prod μ) := by
    change Integrable G ((volume.restrict (Set.Ioc a b)).prod (volume.restrict K))
    rw [Measure.prod_restrict]
    exact ((cg.mono sub).integrableOn_compact (isCompact_Icc.prod kφ)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self (Set.Subset.rfl))
  have sl {E : Type} [NormedAddCommGroup E] {W : ℝ × X → E}
      (hw : ContinuousOn W S) {s : ℝ} (hs : s ∈ J) : Continuous (fun x => W (s,x)) :=
    continuousOn_univ.mp (hw.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hs,trivial⟩))
  have der (s : ℝ) (hs : s ∈ Set.Ioo a b) (x : X) :
      HasDerivAt (fun r => u r x) (V (s,x)) s := by
    have hn : S ∈ 𝓝 (s,x) := prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem
    have hd := (hu.contDiffAt hn).differentiableAt (by simp)
    dsimp only [V]
    rw [fderivWithin_of_mem_nhds hn]
    exact hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hFTC (x : X) : (∫ s, G (s,x) ∂m) = F (b,x) - F (a,x) := by
    have c {W : ℝ × X → ℝ} (hw : ContinuousOn W S) :
        ContinuousOn (fun r => W (r,x)) J :=
      hw.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,trivial⟩)
    rw [show (∫ s, G (s,x) ∂m) = ∫ s in a..b, G (s,x) from (intervalIntegral.integral_of_le hab.le).symm]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (c cf)
    · intro s hs
      exact (testAt φ x).hasFDerivAt.comp_hasDerivAt s (der s hs x)
    · exact (c cg).intervalIntegrable_of_Icc hab.le
  have outside {W : X → X} : ∫ x, testAt φ x (W x) ∂μ = ∫ x, testAt φ x (W x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [testAt_apply, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from hx)])
  have atTime {s : ℝ} (hs : s ∈ J) : velocityPair (u s) φ = ∫ x, F (s,x) ∂μ :=
    (velocityPair_eq_integral (sl hu.continuousOn hs) hφ kφ).trans outside.symm
  have agree : (fun s => ∫ x, G (s,x) ∂μ) =ᵐ[m] rate := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
      (volume.restrict (Set.Ioc a b)).ae_ne b] with s hs hsb
    have hi : s ∈ Set.Ioo a b := ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
    have he (x : X) : derivWithin (fun t => u t x) (Set.Ici 0) s = V (s,x) :=
      (der s hi x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ (ha.trans hs.1.le))
    rw [← hrate s hi]
    simp_rw [he]
    exact outside.trans (velocityPair_eq_integral (sl cv ⟨hi.1.le,hi.2.le⟩) hφ kφ).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 (ig.integral_prod_left.congr agree), ?_⟩
  rw [atTime (Set.right_mem_Icc.mpr hab.le), atTime (Set.left_mem_Icc.mpr hab.le)]
  have fi {s : ℝ} (hs : s ∈ J) : Integrable (fun x => F (s,x)) μ :=
    (sl cf hs).continuousOn.integrableOn_compact kφ
  rw [← integral_sub (fi (Set.right_mem_Icc.mpr hab.le)) (fi (Set.left_mem_Icc.mpr hab.le))]
  simp_rw [← hFTC]
  rw [← integral_prod_symm G ig, integral_prod G ig, intervalIntegral.integral_of_le hab.le]
  exact integral_congr_ae agree


#print axioms velocityPair_increment
/-- Pair the actual transport and viscosity terms with a compact solenoidal test. -/
noncomputable def momentumRate (ν : ℝ) (u φ : Field) : ℝ :=
  transportPair u φ + ν * velocityPair u (Euclidean.laplacian φ)

theorem euclidean_momentum_increment {ν : ℝ} {a : Euclidean.Datum d}
    {u : Euclidean.Velocity d} {p : Euclidean.Pressure d} {τ : ENNReal}
    (e : Euclidean.Evolution ν a u p τ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : ENNReal.ofReal t < τ) (φ : Field) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (dφ : ∀ x, Euclidean.divergence φ x = 0) :
    IntervalIntegrable (fun r => momentumRate ν (u r) φ) volume s t ∧
    velocityPair (u t) φ - velocityPair (u s) φ = ∫ r in s..t, momentumRate ν (u r) φ := by
  have act {r : ℝ} (hr : r ∈ Set.Icc s t) : Euclidean.Active τ r :=
    ⟨hs.trans hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt ht⟩
  apply velocityPair_increment hs hst φ hφ kφ (e.velocity_smooth.mono (fun _ hz => act hz.1))
  intro r hr
  exact euclidean_weak_momentum e (act ⟨hr.1.le,hr.2.le⟩) φ hφ kφ dφ

theorem velocityPair_congr {u v φ : Field} (eq : Set.EqOn u v (tsupport φ)) :
    velocityPair u φ = velocityPair v φ := by
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ tsupport φ
  · simp [comp, eq hx]
  · simp [comp, image_eq_zero_of_notMem_tsupport hx]

#print axioms euclidean_momentum_increment


private theorem localized_pair_bound (K : Set X) (hK : IsCompact K) (E : ℝ)
    (g : X → ℝ) (hg : Continuous g) (zero : ∀ x ∉ K, g x = 0) :
    ∃ B : ℝ, ∀ {S : Set X}, IsCompact S → K ⊆ S → ∀ {u : Field}, Continuous u →
      (∫ x in S, ‖u x‖^2) ≤ E → ∀ {f : X → ℝ}, Continuous f →
      (∀ x, |f x| ≤ 1 + ‖u x‖^2) → |pair f g| ≤ B := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let A := max M 0
  refine ⟨A*((volume : Measure X).real K + E),?_⟩
  intro S hS sub u hu energy f hf bound
  let q (x : X) := ‖u x‖^2
  have cq : Continuous q := hu.norm.pow 2
  have intK (v : X → ℝ) (hv : Continuous v) := hv.continuousOn.integrableOn_compact (μ := volume) hK
  have hs : (∫ x in K, q x) ≤ ∫ x in S, q x :=
    setIntegral_mono_set (cq.continuousOn.integrableOn_compact hS) (ae_of_all _ fun _ => sq_nonneg _) sub.eventuallyLE
  have lift : pair f g = ∫ x in K, f x*g x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [zero x hx,mul_zero])).symm
  rw [lift]
  calc
    _ ≤ ∫ x in K, |f x*g x| := by simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict K) (fun x => f x*g x))
    _ ≤ ∫ x in K, A*(1+q x) := by
      apply setIntegral_mono_on (intK _ (hf.mul hg).abs) (intK _ (continuous_const.mul (continuous_const.add cq))) hK.measurableSet
      intro x hx
      change |f x*g x| ≤ A * (1+q x)
      rw [abs_mul,mul_comm A]
      exact mul_le_mul (bound x) ((hM x hx).trans (le_max_left _ _)) (abs_nonneg _) (by dsimp [q]; positivity)
    _ = A*((volume : Measure X).real K + ∫ x in K, q x) := by
      rw [integral_const_mul,integral_add (intK _ continuous_const) (intK _ cq)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (hs.trans energy) _) (le_max_right _ _)

/-- Energy on a region containing the compact test bounds both its velocity
pairing and the tested momentum rate, independently of the size of that region. -/
theorem localized_momentum_bounds (ν E : ℝ) (φ : Field) (hφ : ContDiff ℝ ∞ φ)
    (kφ : HasCompactSupport φ) : ∃ B : ℝ, ∀ {S : Set X}, IsCompact S → tsupport φ ⊆ S →
      ∀ {u : Field}, Continuous u → (∫ x in S, ‖u x‖^2) ≤ E →
      |velocityPair u φ| ≤ B ∧ |momentumRate ν u φ| ≤ B := by
  let K := tsupport φ
  have zero (i : Fin d) {x : X} (hx : x ∉ K) : comp φ i x = 0 := by
    simp [comp, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from hx)]
  have sub (j i : Fin d) : tsupport (D j (comp φ i)) ⊆ K := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    exact (tsupport_fderiv_apply_subset ℝ _).trans (tsupport_comp_subset (g := L) (map_zero L) φ)
  have lap (i : Fin d) : comp (Euclidean.laplacian φ) i = fun x => ∑ j : Fin d, D j (D j (comp φ i)) x :=
    funext fun x => (lap_components hφ i x).symm
  choose B hB using fun i => localized_pair_bound K kφ E (comp φ i) (cs hφ i).continuous (fun _ hx => zero i hx)
  choose L hL using fun i => localized_pair_bound K kφ E (comp (Euclidean.laplacian φ) i)
    (by rw [lap]; exact continuous_finsetSum _ (fun j _ => (ds (ds (cs hφ i) j) j).continuous))
    (by intro x hx; rw [lap]; exact Finset.sum_eq_zero fun j _ =>
          by simp [D, fderiv_of_notMem_tsupport ℝ (fun h => hx (sub j i h))])
  choose A hA using fun i j => localized_pair_bound K kφ E (D j (comp φ i))
    (ds (cs hφ i) j).continuous (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (sub j i h)))
  let B₀ := ∑ i, B i
  let B₁ := (∑ i, ∑ j, A i j) + |ν| * ∑ i, L i
  refine ⟨max B₀ B₁,?_⟩
  intro S hS hK u hu energy
  have coord (i : Fin d) (x : X) : |u x i| ≤ ‖u x‖ := by simpa using PiLp.norm_apply_le (u x) i
  have c (i : Fin d) : Continuous (comp u i) := (PiLp.proj 2 (fun _ : Fin d => ℝ) i : X →L[ℝ] ℝ).continuous.comp hu
  have lin (i : Fin d) (x : X) : |u x i| ≤ 1 + ‖u x‖^2 := (coord i x).trans (by nlinarith [sq_nonneg (‖u x‖-1)])
  constructor
  · exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      hB i hS hK hu energy (c i) (lin i))).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (abs_add_le ..).trans
    rw [abs_mul]
    apply add_le_add
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      apply hA i j hS hK hu energy ((c i).mul (c j))
      intro x
      change |u x i * u x j| ≤ 1 + ‖u x‖^2
      rw [abs_mul]
      have h := mul_le_mul (coord i x) (coord j x) (abs_nonneg _) (norm_nonneg _)
      nlinarith only [h]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        hL i hS hK hu energy (c i) (lin i))

#print axioms localized_momentum_bounds

theorem velocityPair_tendsto_locallyUniformly {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → Field} {a φ : Field} (lim : TendstoLocallyUniformly u a l)
    (hu : ∀ i, Continuous (u i)) (ha : Continuous a) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) :
    Tendsto (fun n => velocityPair (u n) φ) l (𝓝 (velocityPair a φ)) := by
  obtain ⟨M,hM⟩ := kφ.exists_bound_of_continuousOn ha.continuousOn
  have onK := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact kφ).mp lim.tendstoLocallyUniformlyOn
  have bound := (uniformContinuous_norm.comp_tendstoUniformlyOn onK).eventually_forall_le
    (show M < M+1 by linarith) hM
  apply tendsto_finsetSum
  intro i _
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  apply tendsto_integral_filter_of_dominated_convergence (fun x => (M+1) * |φ x i|)
  · exact .of_forall fun n => ((L.continuous.comp (hu n)).mul (cs hφ i).continuous).aestronglyMeasurable
  · filter_upwards [bound] with n hn
    apply ae_of_all
    intro x
    change ‖u n x i * φ x i‖ ≤ _
    by_cases hx : x ∈ tsupport φ
    · rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (u n x) i).trans (hn x hx)) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (((cs hφ i).continuous.integrable_of_hasCompactSupport (ks kφ i)).abs).const_mul _
  · apply ae_of_all
    intro x
    have point := (lim.tendstoLocallyUniformlyOn (s := Set.univ)).tendsto_at (Set.mem_univ x)
    exact (L.continuous.continuousAt.tendsto.comp point).mul_const _

#print axioms velocityPair_tendsto_locallyUniformly

/-- A divergence-free slice annihilates the gradient of every smooth compact
scalar test. The velocity may be a lift with infinite whole-space energy. -/
theorem solenoidal_gradient_test {v : Field} (hv : ContDiff ℝ ∞ v) (div : ∀ x, Euclidean.divergence v x = 0)
    {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ) (kψ : HasCompactSupport ψ) :
    velocityPair v (Euclidean.gradient ψ) = 0 := by
  have H (i : Fin d) : pair (comp v i) (D i ψ) = -pair (D i (comp v i)) ψ := by
    have h := ibp (cs hv i) hψ kψ i
    linarith only [h]
  change ∑ i : Fin d, pair (comp v i) (D i ψ) = 0
  simp only [H,Finset.sum_neg_distrib]
  rw [sum_pair_left _ ψ (fun i => piInt (ds (cs hv i) i) hψ kψ)]
  simp only [div_components hv,div,pair,zero_mul,integral_zero,neg_zero]
end D1Transfer.WeakMomentum
