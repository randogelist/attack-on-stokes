import MMSMPhysical.CXCore.main

/-!
LA-BX02. Use the actual smooth lift and the integer-order Parseval
identities of Spine.Bridges.D2_TORUS. Squaring the time coordinate puts
the initial slice in an open smooth chart without extending the solution.
The Haar estimate uses the product normalization of D2_TORUS, as in
Spine.Bridges.O4PeriodicFrechetDatum.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set
open AttackOnStokes.Bridges.D2_TORUS
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative

variable {d : ℕ}

private abbrev SquaredChart (d : ℕ) := ℝ × (Fin d → ℝ)

private def cylinder (d : ℕ) (H : ℝ) : Set (SquaredChart d) := {z | z.1 ^ 2 < H}

private def point (x : Fin d → ℝ) : Periodic.Torus d :=
  fun j => (x j : UnitAddCircle)

private theorem point_cube (y : Periodic.Torus d) :
    ∃ x ∈ Icc (0 : Fin d → ℝ) (fun _ => 1), point x = y := by
  have h (j : Fin d) : ∃ r ∈ Icc (0 : ℝ) 1, (r : UnitAddCircle) = y j := by
    change y j ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1
    rw [show ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1 = univ by
      simpa only [zero_add] using AddCircle.coe_image_Icc_eq (1 : ℝ) 0]
    exact mem_univ _
  choose x hx he using h
  exact ⟨x, ⟨fun j => (hx j).1, fun j => (hx j).2⟩, funext he⟩

private def spatialJet (u : Physical.Velocity d) (i : Fin d) (w : List (Fin d))
    (z : SquaredChart d) : ℝ :=
  jets (fun y => u (z.1 ^ 2) y i) w (point z.2)

variable {ν H : ℝ} {a : Physical.Field d} {u : Physical.Velocity d}
  {p : Periodic.Pressure d}

theorem admissible_at (sol : Periodic.ClassicalOn ν a u p H)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) : Periodic.Admissible (u t) := by
  refine ⟨?_, sol.solenoidal t ht, sol.mean_zero t ht⟩
  have hs : ContDiff ℝ ∞ (fun x : Periodic.Space d => (t,x)) :=
    contDiff_const.prodMk contDiff_id
  exact sol.smooth_velocity.comp_contDiff hs (fun x => ⟨ht, mem_univ x⟩)

private theorem smooth_jet (sol : Periodic.ClassicalOn ν a u p H)
    (i : Fin d) (w : List (Fin d)) :
    ContDiffOn ℝ ∞ (spatialJet u i w) (cylinder d H) := by
  have ho : IsOpen (cylinder d H) := by
    unfold cylinder
    exact isOpen_lt (continuous_fst.pow 2) continuous_const
  induction w with
  | nil =>
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
    let F (z : SquaredChart d) : ℝ × Periodic.Space d := (z.1 ^ 2, e z.2)
    have hf : ContDiff ℝ ∞ F :=
      (contDiff_fst.pow 2).prodMk (e.contDiff.comp contDiff_snd)
    have hm : MapsTo F (cylinder d H) (Ico 0 H ×ˢ (univ : Set (Periodic.Space d))) :=
      fun z hz => ⟨⟨sq_nonneg _, hz⟩, mem_univ _⟩
    exact (EuclideanSpace.proj i : Periodic.Space d →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (sol.smooth_velocity.comp hf.contDiffOn hm)
  | cons j w ih =>
    let v : SquaredChart d := (0, Pi.single j 1)
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ (spatialJet u i w)) (cylinder d H) :=
      ih.fderiv_of_isOpen ho (by simp)
    have hc : ContDiffOn ℝ ∞ (fun _ : SquaredChart d => v) (cylinder d H) :=
      contDiff_const.contDiffOn
    apply (hd.clm_apply hc).congr
    intro z hz
    have hl : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hg := ((ih.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hpath := hg.comp_hasDerivAt_of_eq 0 hl (by simp)
    have htor (r : ℝ) : point (z + r • v).2 =
        Function.update (point z.2) j (point z.2 j + (r : UnitAddCircle)) := by
      funext l
      by_cases h : l = j
      · subst l
        simp [point, v]
      · simp [point, v, Pi.single_eq_of_ne h, Function.update_of_ne h]
    have he (r : ℝ) : spatialJet u i w (z + r • v) =
        jets (fun y => u (z.1 ^ 2) y i) w
          (Function.update (point z.2) j (point z.2 j + (r : UnitAddCircle))) := by
      unfold spatialJet
      rw [htor]
      simp [v]
    change Periodic.coordinateDerivative (jets (fun y => u (z.1 ^ 2) y i) w)
      j (point z.2) = _
    unfold Periodic.coordinateDerivative
    simp_rw [← he]
    exact hpath.deriv

private theorem jet_bound (sol : Periodic.ClassicalOn ν a u p H)
    {R : ℝ} (hR : 0 ≤ R) (hlt : R < H) (i : Fin d) (w : List (Fin d)) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) R, ∀ y : Periodic.Torus d,
      ‖jets (fun x => u t x i) w y‖ ≤ C := by
  let K := Icc (0 : ℝ) (Real.sqrt R) ×ˢ Icc (0 : Fin d → ℝ) (fun _ => 1)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hs : K ⊆ cylinder d H := by
    intro z hz
    have hb := pow_le_pow_left₀ hz.1.1 hz.1.2 2
    rw [Real.sq_sqrt hR] at hb
    exact hb.trans_lt hlt
  obtain ⟨C,hC⟩ :=
    hk.exists_bound_of_continuousOn ((smooth_jet sol i w).continuousOn.mono hs)
  refine ⟨C, ?_⟩
  intro t ht y
  obtain ⟨x, hx, rfl⟩ := point_cube y
  have h := hC (Real.sqrt t,x) ⟨⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ht.2⟩, hx⟩
  simpa only [spatialJet, Real.sq_sqrt ht.1] using h

private theorem level_bound (sol : Periodic.ClassicalOn ν a u p H)
    {R : ℝ} (hR : 0 ≤ R) (hlt : R < H) (i : Fin d) (r : ℕ) (w : List (Fin d)) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) R, ∀ v : TorusCore d, v.val = u t →
      physicalEnergyLevel v i r w ≤ C := by
  induction r generalizing w with
  | zero =>
    obtain ⟨C,hC⟩ := jet_bound sol hR hlt i w
    refine ⟨C ^ 2, ?_⟩
    intro t ht v hv
    let μ := haarVolume d
    let : IsProbabilityMeasure μ := by
      change IsProbabilityMeasure
        (Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)))
      infer_instance
    change (∫ x, ‖jetMap v w i x‖ ^ 2 ∂μ) ≤ C ^ 2
    calc
      _ ≤ ∫ _ : Torus d, C ^ 2 ∂μ := by
        apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
        apply Filter.Eventually.of_forall
        intro x
        change ‖jetMap v w i x‖ ^ 2 ≤ C ^ 2
        rw [jetMap_eq v w i x, Complex.norm_real, hv]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC t ht x) 2
      _ = _ := by simp
  | succ r ih =>
    choose C hC using fun j : Fin d => ih (j :: w)
    refine ⟨∑ j, C j, ?_⟩
    intro t ht v hv
    change (∑ j : Fin d, physicalEnergyLevel v i r (j :: w)) ≤ _
    exact Finset.sum_le_sum fun j _ => hC j t ht v hv

private def radius (k : Mode d) := 4 * Real.pi ^ 2 * Primes.squaredRadius k

private theorem radius_nonneg (k : Mode d) : 0 ≤ radius k := by
  unfold radius Primes.squaredRadius
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem frequency_le (k : Mode d) :
    frequencyWeight k ≤ (radius k) ^ 0 + (radius k) ^ d := by
  let l := 2 * Real.pi * Real.sqrt (latticeSq k : ℝ)
  have hl : 0 ≤ l := by unfold l; positivity
  have he : (latticeSq k : ℝ) = Primes.squaredRadius k := by
    simp [latticeSq, Primes.squaredRadius]
  have hp : 0 ≤ (latticeSq k : ℝ) := by
    rw [he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl2 : l ^ 2 = radius k := by
    unfold l radius
    rw [mul_pow, Real.sq_sqrt hp, he]
    ring
  change l ^ (d - 1) ≤ _
  rw [pow_zero]
  by_cases h : l ≤ 1
  · exact (pow_le_one₀ hl h).trans (le_add_of_nonneg_right (pow_nonneg (radius_nonneg _) _))
  · have hb : l ^ (d - 1) ≤ l ^ (2 * d) :=
      pow_le_pow_right₀ (le_of_not_ge h) (by omega)
    rw [pow_mul, hl2] at hb
    exact hb.trans (le_add_of_nonneg_left zero_le_one)

private theorem partial_level (v : TorusCore d) (i : Fin d) (r : ℕ)
    (s : Finset (Mode d)) :
    (∑ k ∈ s, radius k ^ r * ‖Physical.coeff v.val k i‖ ^ 2) ≤
      physicalEnergyLevel v i r [] := by
  have h : HasSum (fun k : Mode d => radius k ^ r * ‖Physical.coeff v.val k i‖ ^ 2)
      (physicalEnergyLevel v i r []) := by
    simpa only [radius, multiplier, List.map_nil, List.prod_nil, one_mul] using
      physicalEnergyLevel_hasSum v i r []
  exact sum_le_hasSum s (fun k _ => mul_nonneg (pow_nonneg (radius_nonneg k) r)
    (sq_nonneg _)) h

theorem spectral_le_levels (v : TorusCore d) (s : Finset (Mode d)) :
    spectralSquare s (Physical.coeff v.val) ≤
      ∑ i, (physicalEnergyLevel v i 0 [] + physicalEnergyLevel v i d []) := by
  unfold spectralSquare
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (add_le_add (partial_level v i 0 s) (partial_level v i d s))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← add_mul, Complex.normSq_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (frequency_le k) (sq_nonneg _)

theorem periodic_compact (sol : Periodic.ClassicalOn ν a u p H) (hH : 0 < H) :
    Physical.CompactWindowBounds (fun t => Physical.charge (u t)) (ENNReal.ofReal H) := by
  intro R hR hbefore
  have hlt : R < H := (ENNReal.ofReal_lt_ofReal_iff hH).mp hbefore
  choose C hC using fun i : Fin d => level_bound sol hR hlt i 0 []
  choose D hD using fun i : Fin d => level_bound sol hR hlt i d []
  refine ⟨ENNReal.ofReal (∑ i, (C i + D i)), ENNReal.ofReal_lt_top, ?_⟩
  intro t ht
  let v : TorusCore d := ⟨u t, admissible_at sol ⟨ht.1, ht.2.trans_lt hlt⟩⟩
  apply Physical.charge_le_iff.mpr
  intro s
  apply ENNReal.ofReal_le_ofReal
  exact (spectral_le_levels v (s.erase 0)).trans
    (Finset.sum_le_sum fun i _ => add_le_add (hC i t ht v rfl) (hD i t ht v rfl))

end MMSMPhysical.LocalNative
end
