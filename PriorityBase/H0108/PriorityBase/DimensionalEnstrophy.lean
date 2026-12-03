import MeasuremanPeriodicRegularity
import ModifiedNSE.Euclidean

/-! The cutoff observable is half the order-two Fourier moment in every
dimension. Euclidean frequencies are angular and torus frequencies are 2πk. -/

namespace PriorityBase.Enstrophy
open ModifiedNSE Measureman Filter MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- Half the squared gradient norm of the torus Fourier polynomial. -/
def periodic {d : ℕ} (N : ℕ) (v : Coeff d) : ℝ :=
  (∑ k ∈ unitModes d N, torusAngularFrequency k ^ 2 *
    ∑ i : Fin d, ‖v k i‖ ^ 2) / 2

/-- Half the squared gradient norm with the native angular Fourier normalization. -/
def euclidean {d : ℕ} (v : Euclidean.Spectrum d) : ℝ≥0∞ :=
  Euclidean.spectralMoment 2 v / 2

private theorem sum_sq_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hf j) hi) (hf i)
    _ = _ := by rw [← Finset.sum_mul, sq]

private theorem angular_le_weight {d : ℕ} (k : Mode d) :
    torusAngularFrequency k ≤ 2 * Real.pi * LatticeMoments.wienerWeight 1 k := by
  have cap := sum_sq_bound Finset.univ (fun j : Fin d => |(k j : ℝ)|) (fun _ => abs_nonneg _)
  have length_nonneg : 0 ≤ ∑ j : Fin d, |(k j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound : (latticeSq k : ℝ) ≤ (∑ j : Fin d, |(k j : ℝ)|)^2 := by
    simpa [latticeSq, Int.cast_sum, sq_abs] using cap
  have hroot := Real.sqrt_le_iff.mpr ⟨length_nonneg, bound⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [LatticeMoments.wienerWeight, pow_one]
  linarith

/-- Small inverse Fourier mass bounds every Galerkin cutoff for all positive
times by the same constant. This gives the eventual bound on each finite
window, at fixed viscosity. -/
theorem periodic_of_small_inverse_mass {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (a : Physical.Field d) (ha : Periodic.Admissible a)
    (hs : Wiener.C d * periodicDatumInverseMass a < ν) :
    ∃ B : ℝ, ∀ (g : PeriodicGalerkinTower ν (Physical.coeff a)) (N : ℕ) (t : ℝ),
      0 ≤ t → periodic N (g.coeff N t) ≤ B := by
  obtain ⟨B, hB, hX⟩ := periodic_uniform_all_orders a ha hν hs 1
  refine ⟨(2 * Real.pi * B)^2 / 2, ?_⟩
  intro g N t ht
  let v := g.coeff N t
  let s := unitModes d N
  let magnitude := fun k : Mode d => torusAngularFrequency k * Wiener.mass v k
  have pos (k : Mode d) : 0 ≤ torusAngularFrequency k := by
    unfold torusAngularFrequency
    positivity
  have mpos (k : Mode d) : 0 ≤ magnitude k := mul_nonneg (pos k) (Wiener.mass_nonneg _ _)
  have coeff (k : Mode d) : ∑ i : Fin d, ‖v k i‖ ^ 2 ≤ Wiener.mass v k ^ 2 :=
    sum_sq_bound Finset.univ _ (fun _ => norm_nonneg _)
  have single (k : Mode d) :
      torusAngularFrequency k ^ 2 * (∑ i : Fin d, ‖v k i‖ ^ 2) ≤ magnitude k ^ 2 := by
    rw [show magnitude k ^ 2 = torusAngularFrequency k ^ 2 * Wiener.mass v k ^ 2 by
      simp only [magnitude, mul_pow]]
    exact mul_le_mul_of_nonneg_left (coeff k) (sq_nonneg _)
  have one : (∑ k ∈ s, magnitude k) ≤ 2 * Real.pi * Wiener.X N (LatticeMoments.wienerWeight 1) v := by
    unfold Wiener.X
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    dsimp only [magnitude]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (angular_le_weight _) (Wiener.mass_nonneg _ _)
  have mass_bound := one.trans (mul_le_mul_of_nonneg_left (hX g N t ht)
    (show 0 ≤ 2 * Real.pi by positivity))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact ((Finset.sum_le_sum (fun k _ => single k)).trans (sum_sq_bound s magnitude mpos)).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => mpos k) mass_bound 2)

/-- A finite order-two Fourier majorant on a window suffices for the
Friedrichs family. The bound controls its original cutoffs simultaneously
in time, allowing null frequency sets to depend on cutoff and time. -/
theorem euclidean_of_spectral_majorant {d : ℕ} {ν H : ℝ} {a : Euclidean.Datum d}
    (g : Euclidean.FriedrichsFamily ν a) (b : Euclidean.Spectrum d)
    (hb : Euclidean.spectralMoment 2 b < ⊤)
    (hcoeff : ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) H, ∀ᵐ ξ ∂volume,
      ∀ i, ‖g.coeff N t ξ i‖ ≤ ‖b ξ i‖) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ N in atTop,
      ∀ t ∈ Icc (0 : ℝ) H, euclidean (g.coeff N t) ≤ B := by
  refine ⟨euclidean b, ENNReal.div_lt_top hb.ne (by norm_num), ?_⟩
  filter_upwards [hcoeff] with N hN
  intro t ht
  simp only [euclidean, Euclidean.spectralMoment, div_eq_mul_inv]
  apply mul_le_mul' _ le_rfl
  apply mul_le_mul' le_rfl
  apply lintegral_mono_ae
  filter_upwards [hN t ht] with ξ hξ
  gcongr with i
  exact hξ i

/-- In dimension three the charged moment already has order two. Native
preterminal estimates bound the Friedrichs enstrophy on the same window. -/
theorem euclidean_three_before_front {ν H : ℝ} {a : Euclidean.Datum 3}
    {u : Euclidean.Velocity 3} {p : Euclidean.Pressure 3} {τ : ℝ≥0∞}
    (flow : Euclidean.Evolution ν a u p τ) (g : Euclidean.FriedrichsFamily ν a)
    (approx : Euclidean.Estimates g u τ) (hH : 0 ≤ H) (hlt : ENNReal.ofReal H < τ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ N in atTop,
      ∀ t ∈ Icc (0 : ℝ) H, euclidean (g.coeff N t) ≤ B := by
  obtain ⟨K, hK, bound⟩ := flow.charge_compact H hH hlt
  refine ⟨(K + 1) / 2, ENNReal.div_lt_top (ENNReal.add_ne_top.mpr ⟨hK.ne, by norm_num⟩)
    (by norm_num), ?_⟩
  filter_upwards [approx.upper H hH hlt] with N hN
  intro t ht
  change Euclidean.cutoffCharge g N t / 2 ≤ (K + 1) / 2
  simp only [div_eq_mul_inv]
  gcongr
  exact (hN t ht).trans (add_le_add (bound t ht) le_rfl)

#print axioms periodic_of_small_inverse_mass
#print axioms euclidean_of_spectral_majorant
#print axioms euclidean_three_before_front

end
end PriorityBase.Enstrophy
