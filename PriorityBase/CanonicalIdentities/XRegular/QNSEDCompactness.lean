import XRegular.QNSEDWitness

/-! Full-volume finite-energy observations of QFB paths on moving boxes.
One subsequence converges weakly at all prescribed countably many times. -/
namespace AttackOnStokes.QFAEquivalence3.BoxWitness

open Filter MeasureTheory Set SingularClosure MethbokeAddon.QuasiFeffermanA
open scoped Topology

noncomputable section

/-- Zero extension in physical coordinates. The box corner is `o` and its side
is `1/k`. The pointwise PDE for a classical representative holds in the interior. -/
def extendCell (k : ℝ) (o : Vec) (f : Field) : Field :=
  fun x => k • unitCube.indicator f (k • (x + -o))

private theorem extendCell_memLp {k : ℝ} (hk : 0 < k) (o : Vec) (f : Field)
    (hf : MemLp f 2 (volume.restrict unitCube)) : MemLp (extendCell k o f) 2 volume := by
  let g := unitCube.indicator f
  have hg : MemLp g 2 volume := (memLp_indicator_iff_restrict isCompact_unitCube.measurableSet).mpr hf
  have hm : MemLp g 2 (Measure.map (fun x : Vec => k • x) volume) := by
    rw [Measure.map_addHaar_smul volume hk.ne']
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact ((hm.comp_of_map (measurable_const_smul k).aemeasurable).comp_measurePreserving
    (measurePreserving_add_right volume (-o))).const_smul k

/-- Actual L²(ℝ³) slice, including the zero extension beyond this box. -/
def cellSlice {k : ℝ} (hk : 0 < k) (o : Vec) (f : Field)
    (hf : MemLp f 2 (volume.restrict unitCube)) : SpatialL2 :=
  (extendCell_memLp hk o f hf).toLp (extendCell k o f)

theorem cellSlice_rep {k : ℝ} (hk : 0 < k) (o : Vec) (f : Field)
    (hf : MemLp f 2 (volume.restrict unitCube)) :
    (cellSlice hk o f hf : Field) =ᵐ[volume] extendCell k o f :=
  (extendCell_memLp hk o f hf).coeFn_toLp

theorem cellSlice_energy {k : ℝ} (hk : 0 < k) (o : Vec) (f : Field)
    (hf : MemLp f 2 (volume.restrict unitCube)) :
    ‖cellSlice hk o f hf‖ ^ 2 = physicalEnergy f / k := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, physicalEnergy_eq_integral_norm_sq]
  simp only [real_inner_self_eq_norm_sq]
  calc
    _ = ∫ x, ‖extendCell k o f x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [cellSlice_rep hk o f hf] with x hx using by rw [hx]
    _ = _ := by
      let g := unitCube.indicator f
      have hgi : (∫ x, ‖g x‖ ^ 2) = ∫ x in unitCube, ‖f x‖ ^ 2 := by
        rw [← integral_indicator isCompact_unitCube.measurableSet]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by by_cases hx : x ∈ unitCube <;> simp [g, hx]
      change (∫ x : Vec, ‖k • g (k • (x + -o))‖ ^ 2) = _
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hk, mul_pow, integral_const_mul]
      rw [integral_add_right_eq_self (fun x : Vec => ‖g (k • x)‖ ^ 2) (-o),
        Measure.integral_comp_smul_of_nonneg volume (fun x : Vec => ‖g x‖ ^ 2) k (hR := hk.le), hgi]
      simp [finrank_euclideanSpace, hk.ne', smul_eq_mul, div_eq_mul_inv, pow_succ, mul_assoc, mul_comm]

/-- On the physical box, each finite-energy slice agrees almost everywhere
with the same smooth classical velocity, in coordinates based at the corner. -/
theorem linkedTail_cellSlice {ν k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) (o : Vec)
    {b u G} (hu : CriticalLerayHopf ν b u G) (h : LinkedTail ν k u G T) :
    ∃ V P, PhysicalRoot.ClassicalTail ν T V P ∧ ∀ t (ht : T ≤ t),
      ∀ᵐ x ∂volume, k • (x + -o) ∈ unitCube →
        (cellSlice hk o (u (k ^ 2 * t)) (hu.velocity_L2 _ (mul_nonneg (sq_nonneg _) (hT.trans ht)))) x =
          V t (x + -o) := by
  obtain ⟨v, p, hc, hrep, _, _⟩ := h
  refine ⟨_, _, hc, fun t ht => ?_⟩
  have ha := (ae_restrict_iff' isCompact_unitCube.measurableSet).mp (hrep t ht)
  have hmap := (Measure.quasiMeasurePreserving_smul (volume : Measure Vec) hk.ne').comp
    (measurePreserving_add_right volume (-o)).quasiMeasurePreserving
  filter_upwards [hmap.ae ha, cellSlice_rep hk o (u (k ^ 2 * t))
    (hu.velocity_L2 _ (mul_nonneg (sq_nonneg _) (hT.trans ht)))] with x he hx
  intro hbox
  rw [hx, extendCell, Set.indicator_of_mem hbox]
  simpa only [Function.comp_apply, smul_smul, inv_mul_cancel₀ hk.ne', one_smul] using (he hbox).symm

/-- At every prescribed countable set of nonnegative times, take one common
subsequence of the given QFB paths. Each full-volume weak L² limit retains
the original norm bound. Box sizes and corners may vary arbitrarily. -/
theorem weak_subsequence_at_times {ν : ℝ} (hν : 0 < ν) (a : SpatialL2)
    (k : ℕ → ℝ) (hk : ∀ n, 0 < k n) (o : ℕ → Vec)
    (u : ℕ → SingularClosure.Velocity) (G : ℕ → QuasiFeffermanB.WeakGradientTrajectory)
    (hu : ∀ n, CriticalLerayHopf ν (boxDatum a (hk n) (o n)) (u n) (G n))
    (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) :
    ∃ (s : ℕ → ℕ) (w : ℕ → SpatialL2), StrictMono s ∧ ∀ j, ‖w j‖ ≤ ‖a‖ ∧
      ∀ φ : SpatialL2, Tendsto (fun n =>
        inner ℝ (cellSlice (hk (s n)) (o (s n)) (u (s n) (k (s n) ^ 2 * t j))
          ((hu (s n)).velocity_L2 _ (mul_nonneg (sq_nonneg _) (ht j)))) φ)
        atTop (𝓝 (inner ℝ (w j) φ)) := by
  let F (n j : ℕ) := cellSlice (hk n) (o n) (u n (k n ^ 2 * t j))
    ((hu n).velocity_L2 _ (mul_nonneg (sq_nonneg _) (ht j)))
  have hb (n j : ℕ) : ‖F n j‖ ≤ ‖a‖ := by
    have hs : ‖F n j‖ ^ 2 ≤ ‖a‖ ^ 2 := (cellSlice_energy ..).le.trans
      (cell_path_energy_le hν.le (hk n) a (o n) (hu n) (ht j))
    nlinarith [norm_nonneg a, norm_nonneg (F n j)]
  let K : Set (WeakDual ℝ SpatialL2) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖a‖
  have hK : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ SpatialL2) ‖a‖
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ SpatialL2 K hK
  let z (n j : ℕ) : K := ⟨((InnerProductSpace.toDual ℝ SpatialL2) (F n j)).toWeakDual, by
    change dist ((InnerProductSpace.toDual ℝ SpatialL2) (F n j)) 0 ≤ ‖a‖
    simpa using hb n j⟩
  obtain ⟨l, s, hmono, hlim⟩ := CompactSpace.tendsto_subseq z
  let w (j : ℕ) := (InnerProductSpace.toDual ℝ SpatialL2).symm (l j).val.toStrongDual
  refine ⟨s, w, hmono, fun j => ⟨?_, fun φ => ?_⟩⟩
  · have hl := (l j).property
    change dist (l j).val.toStrongDual 0 ≤ ‖a‖ at hl
    simpa [w] using hl
  · have hj := (continuous_apply j).continuousAt.tendsto.comp hlim
    have hv := (WeakDual.eval_continuous φ).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hj)
    change Tendsto (fun n => inner ℝ (F (s n) j) φ) atTop (𝓝 ((l j).val.toStrongDual φ)) at hv
    simpa only [w, InnerProductSpace.toDual_symm_apply] using hv

/-- Choose all paths from QFB itself, then extract the common full-volume
weak limits. Taking inverse sides tending to zero and centered growing boxes
specializes this theorem to an exhaustion of ℝ³. -/
theorem exists_linked_weak_limit {ν : ℝ} (hν : 0 < ν)
    (a : MethbokeAddon.QuasiFeffermanA.EnergyDatum)
    (k : ℕ → ℝ) (hk : ∀ n, 0 < k n) (o : ℕ → Vec)
    (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) :
    ∃ (u : ℕ → SingularClosure.Velocity) (G : ℕ → QuasiFeffermanB.WeakGradientTrajectory)
      (hu : ∀ n, CriticalLerayHopf ν (boxDatum a.val (hk n) (o n)) (u n) (G n)),
      (∀ n T, (27 * Real.pi ^ 2 / 64) * PhysicalRoot.cutoff ν a.val < T →
        LinkedTail ν (k n) (u n) (G n) T) ∧
      ∃ (s : ℕ → ℕ) (w : ℕ → SpatialL2), StrictMono s ∧ ∀ j, ‖w j‖ ≤ ‖a.val‖ ∧
        ∀ φ : SpatialL2, Tendsto (fun n =>
          inner ℝ (cellSlice (hk (s n)) (o (s n)) (u (s n) (k (s n) ^ 2 * t j))
            ((hu (s n)).velocity_L2 _ (mul_nonneg (sq_nonneg _) (ht j)))) φ)
          atTop (𝓝 (inner ℝ (w j) φ)) := by
  choose u G hu htail using fun n => exists_witness_from_datum hν (hk n) a (o n)
  exact ⟨u, G, hu, htail, weak_subsequence_at_times hν a.val k hk o u G hu t ht⟩

end
end AttackOnStokes.QFAEquivalence3.BoxWitness
