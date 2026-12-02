import ModifiedNSE.AllDimensions

namespace D1Transfer.WeakMomentum

open ModifiedNSE MeasureTheory Filter
open scoped ContDiff BigOperators Topology

private abbrev X := Euclidean.Space 3
private abbrev Field := Euclidean.Field 3
private abbrev comp (f : Field) (i : Fin 3) (x : X) := f x i
private noncomputable def D (j : Fin 3) (f : X → ℝ) (x : X) := fderiv ℝ f x (Euclidean.basis j)
private noncomputable def pair (f g : X → ℝ) := ∫ x, f x * g x

private theorem cs {f : Field} (h : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (comp f i) := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  exact L.contDiff.comp h

private theorem ks {f : Field} (h : HasCompactSupport f) (i : Fin 3) : HasCompactSupport (comp f i) := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  exact h.comp_left (g := L) (map_zero L)

private theorem ds {f : X → ℝ} (h : ContDiff ℝ ∞ f) (j : Fin 3) : ContDiff ℝ ∞ (D j f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem dc {f : Field} (h : ContDiff ℝ ∞ f) (j i : Fin 3) :
    D j (comp f i) = comp (Euclidean.spatialDerivative f j) i := by
  funext x
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  exact congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis j))
    ((L.hasFDerivAt.comp x ((h.differentiable (by simp) x).hasFDerivAt)).fderiv)

private theorem piInt {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    Integrable (fun x => f x * g x) :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport kg.mul_left

private theorem ibp {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (kg : HasCompactSupport g) (j : Fin 3) : pair (D j f) g = -pair f (D j g) := by
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (piInt (ds hf j) hg kg) (piInt hf (ds hg j) (kg.fderiv_apply ℝ _)) (piInt hf hg kg)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  change pair f (D j g) = -pair (D j f) g at H
  linarith only [H]

private theorem div_components {f : Field} (h : ContDiff ℝ ∞ f) (x : X) :
    ∑ i : Fin 3, D i (comp f i) x = Euclidean.divergence f x := by
  simp only [dc h, comp, Euclidean.divergence]

private theorem lap_components {f : Field} (h : ContDiff ℝ ∞ f) (i : Fin 3) (x : X) :
    ∑ j : Fin 3, D j (D j (comp f i)) x = Euclidean.laplacian f x i := by
  have hd (j : Fin 3) : ContDiff ℝ ∞ (Euclidean.spatialDerivative f j) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  have hh (j : Fin 3) : D j (D j (comp f i)) x =
      fderiv ℝ (Euclidean.spatialDerivative f j) x (Euclidean.basis j) i := by
    rw [dc h, dc (hd j)]
    rfl
  simp only [hh, Euclidean.laplacian, Fin.sum_univ_three, PiLp.add_apply]

private theorem conv_components {u : Field} (h : ContDiff ℝ ∞ u) (i : Fin 3) (x : X) :
    ∑ j : Fin 3, u x j * D j (comp u i) x = fderiv ℝ u x (u x) i := by
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have split : (∑ j : Fin 3, u x j • Euclidean.basis j) = u x := by
    ext k
    simp [Fin.sum_univ_three, Euclidean.basis, PiLp.add_apply, PiLp.smul_apply]
    fin_cases k <;> simp
  have H := congrArg (fun z : X => L (fderiv ℝ u x z)) split
  simp only [map_sum, map_smul, smul_eq_mul] at H
  simp only [dc h]
  exact H

noncomputable def velocityPair (u φ : Field) : ℝ := ∑ i : Fin 3, pair (comp u i) (comp φ i)

noncomputable def transportPair (u φ : Field) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, pair (fun x => u x i * u x j) (D j (comp φ i))

private theorem sum_pair_right (f : X → ℝ) (g : Fin 3 → X → ℝ)
    (hi : ∀ j, Integrable (fun x => f x * g j x)) :
    ∑ j : Fin 3, pair f (g j) = pair f (fun x => ∑ j : Fin 3, g j x) := by
  simp only [pair, Finset.mul_sum, integral_finsetSum _ (fun j _ => hi j)]

private theorem sum_pair_left (f : Fin 3 → X → ℝ) (g : X → ℝ)
    (hi : ∀ j, Integrable (fun x => f j x * g x)) :
    ∑ j : Fin 3, pair (f j) g = pair (fun x => ∑ j : Fin 3, f j x) g := by
  simp only [pair, Finset.sum_mul, integral_finsetSum _ (fun j _ => hi j)]

/-- A compact solenoidal test eliminates any smooth pressure gradient
in the physical momentum equation, on either lifted domain. -/
theorem pressure_pair_zero {p : X → ℝ} {φ : Field}
    (hp : ContDiff ℝ ∞ p) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (divφ : ∀ x, Euclidean.divergence φ x = 0) : velocityPair (Euclidean.gradient p) φ = 0 := by
  change ∑ i : Fin 3, pair (D i p) (comp φ i) = 0
  have h (i : Fin 3) := ibp hp (cs hφ i) (ks kφ i) i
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
  have both (j : Fin 3) : pair (D j (D j (comp u i))) (comp φ i) =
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


private theorem prodD {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 3) :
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
  let A (j : Fin 3) := pair (fun x => comp u j x * D j f x) g
  let B (j : Fin 3) := pair (fun x => f x * comp u j x) (D j g)
  let C (j : Fin 3) := pair (D j (comp u j)) (fun x => f x * g x)
  have byParts (j : Fin 3) : A j = -(C j + B j) := by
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
  have z : ∑ j : Fin 3, C j = 0 := by
    change ∑ j : Fin 3, pair (D j (comp u j)) (fun x => f x * g x) = 0
    rw [sum_pair_left _ _ (fun j => piInt (ds (cs hu j) j) (hf.mul hg) kg.mul_left)]
    simp only [div_components hu, divu, pair, zero_mul, integral_zero]
  have sumA : ∑ j : Fin 3, A j = pair (comp (fun x => fderiv ℝ u x (u x)) i) g := by
    change (∑ j : Fin 3, pair (fun x => comp u j x * D j (comp u i) x) g) = _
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
  have hl (i : Fin 3) : ContDiff ℝ ∞ (comp l i) := by
    have H (j : Fin 3) := ds (ds (cs hu i) j) j
    have he (x : X) := lap_components hu i x
    simp only [Fin.sum_univ_three] at he
    have h' := ((H 0).add (H 1)).add (H 2)
    convert h' using 1
    exact funext (fun x => (he x).symm)
  have hpair (i : Fin 3) : pair (comp w i) (comp φ i) = ν * pair (comp l i) (comp φ i) -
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
theorem euclidean_weak_momentum {ν : ℝ} {a : Euclidean.Datum 3}
    {u : Euclidean.Velocity 3} {p : Euclidean.Pressure 3} {τ : ENNReal}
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
  have sub (j i : Fin 3) : tsupport (D j (comp φ i)) ⊆ tsupport φ := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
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
    · have hzero (j : Fin 3) : D j (D j (comp φ i)) x = 0 := by
        simp [D, fderiv_of_notMem_tsupport ℝ (fun h => hx (sub j i h))]
      have hz := lap_components hφ i x
      simp only [hzero, Finset.sum_const_zero] at hz
      simp [comp, ← hz]

#print axioms tested_terms_congr
#print axioms weak_momentum_of_equation
#print axioms euclidean_weak_momentum

private noncomputable def testAt (φ : Field) (x : X) : X →L[ℝ] ℝ :=
  ∑ i : Fin 3, (φ x i) • PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

private theorem testAt_apply (φ : Field) (x y : X) :
    testAt φ x y = ∑ i : Fin 3, y i * φ x i := by
  simp [testAt, Fin.sum_univ_three, mul_comm]

private theorem testAt_cont {S : Set (ℝ × X)} {U : ℝ × X → X} {φ : Field}
    (hu : ContinuousOn U S) (hφ : Continuous φ) :
    ContinuousOn (fun z : ℝ × X => testAt φ z.2 (U z)) S := by
  simp only [testAt_apply, Fin.sum_univ_three]
  have component (i : Fin 3) : ContinuousOn (fun z : ℝ × X => U z i * φ z.2 i) S := by
    let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
    exact (L.continuous.comp_continuousOn hu).mul (L.continuous.comp (hφ.comp continuous_snd)).continuousOn
  exact ((component 0).add (component 1)).add (component 2)

private theorem velocityPair_eq_integral {u φ : Field} (hu : Continuous u) (hφ : ContDiff ℝ ∞ φ)
    (kφ : HasCompactSupport φ) :
    velocityPair u φ = ∫ x, testAt φ x (u x) := by
  simp only [testAt_apply, velocityPair, pair]
  rw [integral_finsetSum]
  intro i _
  let L : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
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

theorem euclidean_momentum_increment {ν : ℝ} {a : Euclidean.Datum 3}
    {u : Euclidean.Velocity 3} {p : Euclidean.Pressure 3} {τ : ENNReal}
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

end D1Transfer.WeakMomentum
