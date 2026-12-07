import MeasuremanSchwartzTopology
import MeasuremanGaussianChanges
import MeasuremanEuclideanPackets

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology SchwartzMap

namespace Measureman

/-- All real linear observables of a centered Gaussian are centered normals.
A nonzero observable must have strictly positive variance. -/
structure CenteredFullSupportGaussian {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [AddCommGroup X] [Module ℝ X] (μ : Measure X) : Prop where
  gaussian : IsGaussian μ
  fullSupport : μ.IsOpenPosMeasure
  projection : ∀ L : X →L[ℝ] ℝ, ∃ V, μ.map L = gaussianReal 0 V ∧ (L ≠ 0 → 0 < V)

private theorem centered_of_full_support {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup X] [Module ℝ X] (μ : Measure X) (hg : IsGaussian μ) (hop : μ.IsOpenPosMeasure)
    (hproj : ∀ L : X →L[ℝ] ℝ, ∃ V, μ.map L = gaussianReal 0 V) : CenteredFullSupportGaussian μ := by
  refine ⟨hg, hop, fun L => ?_⟩
  obtain ⟨V, hV⟩ := hproj L
  refine ⟨V, hV, fun hL => ?_⟩
  have hn : ∃ x, L x ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  let U := ({0}ᶜ : Set ℝ)
  have hopen : IsOpen U := isClosed_singleton.isOpen_compl
  have hpos := hop.open_pos (L ⁻¹' U) (hopen.preimage L.continuous) hn
  apply pos_iff_ne_zero.mpr
  intro he
  apply hpos
  rw [← Measure.map_apply L.continuous.measurable hopen.measurableSet, hV, he]
  simp [U]

/-- A single centered Gaussian, chosen before viscosity and data size, permits
finite positive variance changes giving the open regular large-data event any
prescribed probability below one. The reference and all changes have full support. -/
theorem exists_euclidean_packet_reference_for {d : ℕ} (hd : 1 < d)
    (event : ℝ → ℝ → Set (solenoidalSchwartz d))
    (capture : ∀ ν > 0, ∀ R, euclideanSmallMassLargeData d ν R ⊆ interior (event ν R)) :
    letI := borel (solenoidalSchwartz d)
    ∃ S : (ℕ → ℝ) → solenoidalSchwartz d, Measurable S ∧ CenteredFullSupportGaussian (standardCoordinateLaw.map S) ∧
      ∀ ν > 0, ∀ R > 1, ∀ q : ℝ≥0∞, q < 1 → ∃ (s : Finset ℕ) (r : ℕ → ℝ),
        (∀ j, 0 < r j) ∧ (∀ j ∉ s, r j = 1) ∧
        let μ := standardCoordinateLaw.map (fun ω => S (fun j => r j * ω j))
        CenteredFullSupportGaussian μ ∧ μ ≪ standardCoordinateLaw.map S ∧ standardCoordinateLaw.map S ≪ μ ∧
        q < μ (interior (event ν R)) := by
  let _ := borel (solenoidalSchwartz d)
  let _ : BorelSpace (solenoidalSchwartz d) := ⟨rfl⟩
  let _ : SecondCountableTopology (solenoidalSchwartz d) := by
    let V := EuclideanSpace ℝ (Fin d)
    let _ : SecondCountableTopology 𝓢(V,V) := schwartz_secondCountable
    exact Topology.IsInducing.subtypeVal.secondCountableTopology
  let extra := TopologicalSpace.denseSeq (solenoidalSchwartz d)
  have hden := TopologicalSpace.denseRange_denseSeq (solenoidalSchwartz d)
  obtain ⟨packet, _, hpacket⟩ := exists_euclidean_packet_family hd
  let v (i : ℕ) := if i % 2 = 0 then packet (i/2) else extra (i/2)
  have heven (k : ℕ) : v (2*k) = packet k := by simp [v]
  have hodd (k : ℕ) : v (2*k+1) = extra k := by simp [v, Nat.mul_add_div]
  obtain ⟨b, S, hb, hS, hs, hg, hproj⟩ := exists_solenoidal_gaussian_law v
  have hv : DenseRange v := hden.mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, hodd k⟩)
  have href : (standardCoordinateLaw.map S).IsOpenPosMeasure :=
    ⟨fun U hU hne => (full_support_of_dense_synthesis v hv b hb S hS hs U hU hne).ne'⟩
  refine ⟨S, hS, centered_of_full_support _ hg href (fun L => ⟨_, hproj L⟩), fun ν hν R hR q hq => ?_⟩
  have hann := (tendsto_gaussian_radialAnnuli (v := 1) (by norm_num)).eventually_const_lt hq
  obtain ⟨n, hn⟩ := hann.exists
  let A := 2*R
  let N := (n : ℝ)+1
  have hA : 0 < A := by dsimp [A]; linarith
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hAN := le_mul_of_one_le_right hA.le hN
  have hB : A ≤ A*N*N := hAN.trans (le_mul_of_one_le_right (hA.le.trans hAN) hN)
  obtain ⟨k, hk⟩ := hpacket ν hν R hR (A*N*N) hB
  let i := 2*k
  let τ := A*N/b i
  have hτ : 0 < τ := div_pos (mul_pos hA (by linarith)) (hb i)
  have hq' : q < gaussianReal 0 1 ((fun t : ℝ => (τ * (b i * t)) • v i) ⁻¹' interior (event ν R)) := by
    apply lt_of_lt_of_le hn (measure_mono ?_)
    intro t ht
    change 1 ≤ N * |t| ∧ |t| ≤ N at ht
    have hscale : τ * (b i * t) = A*N*t := by
      dsimp [τ]
      field_simp [(hb i).ne']
    change (τ * (b i * t)) • v i ∈ interior (event ν R)
    rw [hscale, show v i = packet k from heven k]
    apply capture ν hν R
    apply hk
    · rw [abs_mul, abs_of_pos (mul_pos hA (by linarith : 0 < N)), mul_assoc]
      exact (le_mul_of_one_le_right hA.le ht.1)
    · rw [abs_mul, abs_of_pos (mul_pos hA (by linarith : 0 < N))]
      exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  obtain ⟨s,r,hr,hone,hg',hp',hac,hca,hm⟩ := exists_equivalent_gaussian_above_packet_probability
    v b S hS hs i hτ isOpen_interior hq'
  have hopen : (standardCoordinateLaw.map (fun ω => S (fun j => r j * ω j))).IsOpenPosMeasure :=
    ⟨fun U hU hne hz => href.open_pos U hU hne (hca hz)⟩
  exact ⟨s,r,hr,hone,centered_of_full_support _ hg' hopen hp',hac,hca,hm⟩


theorem exists_euclidean_packet_reference {d : ℕ} (hd : 1 < d) :
    letI := borel (solenoidalSchwartz d)
    ∃ S : (ℕ → ℝ) → solenoidalSchwartz d, Measurable S ∧ CenteredFullSupportGaussian (standardCoordinateLaw.map S) ∧
      ∀ ν > 0, ∀ R > 1, ∀ q : ℝ≥0∞, q < 1 → ∃ (s : Finset ℕ) (r : ℕ → ℝ),
        (∀ j, 0 < r j) ∧ (∀ j ∉ s, r j = 1) ∧
        let μ := standardCoordinateLaw.map (fun ω => S (fun j => r j * ω j))
        CenteredFullSupportGaussian μ ∧ μ ≪ standardCoordinateLaw.map S ∧ standardCoordinateLaw.map S ≪ μ ∧
        q < μ (interior (euclideanRegularLargeData d ν R)) :=
  exists_euclidean_packet_reference_for hd (euclideanRegularLargeData d)
    (fun _ hν R => smallMassLargeData_subset_interior_regularLargeData hd hν R)

/-- The probability of the open interior tends to one as the real threshold
tends to infinity. The same lower bound applies to the whole joint event. -/
theorem exists_euclidean_gaussian_family_for {d : ℕ} (hd : 1 < d)
    (event : ℝ → ℝ → Set (solenoidalSchwartz d))
    (capture : ∀ ν > 0, ∀ R, euclideanSmallMassLargeData d ν R ⊆ interior (event ν R)) :
    letI := borel (solenoidalSchwartz d)
    ∃ S : (ℕ → ℝ) → solenoidalSchwartz d, Measurable S ∧ CenteredFullSupportGaussian (standardCoordinateLaw.map S) ∧
      ∀ ν > 0, ∃ (s : ℝ → Finset ℕ) (r : ℝ → ℕ → ℝ),
        (∀ R j, 0 < r R j) ∧ (∀ R j, j ∉ s R → r R j = 1) ∧
        let μ (R : ℝ) := standardCoordinateLaw.map (fun ω => S (fun j => r R j * ω j))
        (∀ R, CenteredFullSupportGaussian (μ R) ∧ μ R ≪ standardCoordinateLaw.map S ∧
          standardCoordinateLaw.map S ≪ μ R) ∧
        Tendsto (fun R => μ R (interior (event ν R))) atTop (𝓝 1) ∧
        Tendsto (fun R => μ R (event ν R)) atTop (𝓝 1) := by
  let _ := borel (solenoidalSchwartz d)
  let _ : BorelSpace (solenoidalSchwartz d) := ⟨rfl⟩
  obtain ⟨S,hS,hγ,H⟩ := exists_euclidean_packet_reference_for hd event capture
  refine ⟨S,hS,hγ,fun ν hν => ?_⟩
  let q (R : ℝ) := ENNReal.ofReal (1-1/(max R 2))
  have hq (R : ℝ) : q R < 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    have hh : 0 < max R 2 := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _)
    exact sub_lt_self _ (one_div_pos.mpr hh)
  have htq : Tendsto q atTop (𝓝 1) := by
    have ht : Tendsto (fun R : ℝ => max R 2) atTop atTop :=
      tendsto_atTop_mono (fun R => le_max_left R 2) tendsto_id
    have hi := (tendsto_inv_atTop_zero.comp ht).const_sub (1:ℝ)
    simpa [q, Function.comp_def, one_div] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hi
  choose s r hpos hone hreg hac hca hm using fun R : ℝ =>
    H ν hν (max R 2) ((by norm_num : (1:ℝ) < 2).trans_le (le_max_right _ _)) (q R) (hq R)
  let μ (R : ℝ) := standardCoordinateLaw.map (fun ω => S (fun j => r R j * ω j))
  have hp (R : ℝ) : IsProbabilityMeasure (μ R) := (hreg R).gaussian.toIsProbabilityMeasure
  have hlo : ∀ᶠ R in atTop, q R ≤ μ R (interior (event ν R)) := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    simpa [μ, max_eq_left hR] using (hm R).le
  have lim : Tendsto (fun R => μ R (interior (event ν R))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' htq tendsto_const_nhds hlo (.of_forall fun _ => prob_le_one)
  exact ⟨s,r,hpos,hone,fun R => ⟨hreg R,hac R,hca R⟩,lim,
    tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun _ => measure_mono interior_subset) (fun _ => prob_le_one)⟩


theorem exists_euclidean_gaussian_family {d : ℕ} (hd : 1 < d) :
    letI := borel (solenoidalSchwartz d)
    ∃ S : (ℕ → ℝ) → solenoidalSchwartz d, Measurable S ∧ CenteredFullSupportGaussian (standardCoordinateLaw.map S) ∧
      ∀ ν > 0, ∃ (s : ℝ → Finset ℕ) (r : ℝ → ℕ → ℝ),
        (∀ R j, 0 < r R j) ∧ (∀ R j, j ∉ s R → r R j = 1) ∧
        let μ (R : ℝ) := standardCoordinateLaw.map (fun ω => S (fun j => r R j * ω j))
        (∀ R, CenteredFullSupportGaussian (μ R) ∧ μ R ≪ standardCoordinateLaw.map S ∧
          standardCoordinateLaw.map S ≪ μ R) ∧
        Tendsto (fun R => μ R (interior (euclideanRegularLargeData d ν R))) atTop (𝓝 1) ∧
        Tendsto (fun R => μ R (euclideanRegularLargeData d ν R)) atTop (𝓝 1) :=
  exists_euclidean_gaussian_family_for hd (euclideanRegularLargeData d)
    (fun _ hν R => smallMassLargeData_subset_interior_regularLargeData hd hν R)

end Measureman

#print axioms Measureman.exists_euclidean_gaussian_family
