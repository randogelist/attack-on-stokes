import XRegular.QFAEquivalence3

/-! Classical tails on ℝ³ constructed from the actual periodic QFB paths.
The velocity keeps its box period. Its energy and its link to the original
Leray–Hopf path are measured on one cell. -/
namespace AttackOnStokes.QFAEquivalence3.BoxWitness

open Filter MeasureTheory Set SingularClosure MethbokeAddon.QuasiFeffermanA
open scoped ContDiff Topology

noncomputable section

/-- Parabolic scaling with inverse box side `k`. -/
def velocity (k : ℝ) (v : SingularClosure.Velocity) : SingularClosure.Velocity :=
  fun t x => k • v (k ^ 2 * t) (k • x)

/-- Use the QFA pressure gauge at the origin on every time slice. -/
def pressure (k : ℝ) (p : SingularClosure.Pressure) : SingularClosure.Pressure :=
  fun t x => k ^ 2 * (p (k ^ 2 * t) (k • x) - p (k ^ 2 * t) 0)

private theorem spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k m : ℝ) (f : Vec → E) (x e : Vec) :
    fderiv ℝ (fun y => m • f (k • y)) x e = (m * k) • fderiv ℝ f (k • x) e := by
  change fderiv ℝ (m • (fun y => f (k • y))) x e = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul]
  simp [smul_smul]

private theorem coordinate (k : ℝ) (v : SingularClosure.Velocity) (t : ℝ) (i : Fin 3) :
    coordinateDerivative (velocity k v t) i =
      fun x => k ^ 2 • coordinateDerivative (v (k ^ 2 * t)) i (k • x) := by
  funext x
  unfold velocity coordinateDerivative
  exact (spatial k k (v (k ^ 2 * t)) x (unitVector i)).trans (by rw [← sq k])

private theorem time (k : ℝ) (hk : 0 < k) (v : SingularClosure.Velocity)
    (t : ℝ) (ht : 0 < t) (x : Vec) :
    timeDerivative (velocity k v) t x = k ^ 3 • timeDerivative v (k ^ 2 * t) (k • x) := by
  unfold timeDerivative
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht),
    derivWithin_of_mem_nhds (Ici_mem_nhds (mul_pos (sq_pos_of_pos hk) ht))]
  change deriv (k • (fun s => v (k ^ 2 * s) (k • x))) t = _
  rw [deriv_const_smul_field, deriv_comp_mul_left (k ^ 2) (fun s => v s (k • x))]
  simp [smul_smul, pow_succ, mul_comm]

/-- At every positive physical tail start, scaling the QFB representative
gives the pointwise Euclidean NSE, closed-tail smoothness and the QFA gauge. -/
theorem rescale_classicalTail {ν k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    {v : SingularClosure.Velocity} {p : SingularClosure.Pressure}
    (h : QuasiFeffermanB.ClassicalTail ν (k ^ 2 * T) v p) :
    PhysicalRoot.ClassicalTail ν T (velocity k v) (pressure k p) := by
  have maps (z : ℝ × Vec) (hz : z ∈ PhysicalRoot.tailSpacetime T) :
      k ^ 2 * T ≤ k ^ 2 * z.1 := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
  have st : ContDiff ℝ ∞ (fun z : ℝ × Vec => (k ^ 2 * z.1, k • z.2)) :=
    (contDiff_fst.const_smul (k ^ 2)).prodMk (contDiff_snd.const_smul k)
  have st0 : ContDiff ℝ ∞ (fun z : ℝ × Vec => (k ^ 2 * z.1, (0 : Vec))) :=
    (contDiff_fst.const_smul (k ^ 2)).prodMk contDiff_const
  refine ⟨(h.velocity_smooth.comp st.contDiffOn maps).const_smul k,
    ((h.pressure_smooth.comp st.contDiffOn maps).sub
      (h.pressure_smooth.comp st0.contDiffOn maps)).const_smul (k ^ 2), ?_, ?_, ?_⟩
  · intro t ht x
    have hd := h.divergence_free _ (maps (t,x) ht) (k • x)
    unfold divergence at *
    simp only [coordinate, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hd, mul_zero]
  · intro t ht x
    have hc : convection (velocity k v t) x = k ^ 3 • convection (v (k ^ 2 * t)) (k • x) := by
      unfold convection
      rw [show fderiv ℝ (velocity k v t) x (velocity k v t x) =
        (k * k) • fderiv ℝ (v (k ^ 2 * t)) (k • x) (k • v (k ^ 2 * t) (k • x)) from
        spatial k k _ _ _]
      simp [smul_smul, pow_succ, mul_assoc]
    have hg : SingularClosure.gradient (pressure k p t) x =
        k ^ 3 • SingularClosure.gradient (p (k ^ 2 * t)) (k • x) := by
      ext i
      change fderiv ℝ (pressure k p t) x (unitVector i) =
        k ^ 3 * fderiv ℝ (p (k ^ 2 * t)) (k • x) (unitVector i)
      rw [show fderiv ℝ (pressure k p t) x (unitVector i) = _ from
        spatial k (k ^ 2) (fun y => p (k ^ 2 * t) y - p (k ^ 2 * t) 0) x (unitVector i)]
      rw [fderiv_sub_const]
      rfl
    have hl : laplacian (velocity k v t) x = k ^ 3 • laplacian (v (k ^ 2 * t)) (k • x) := by
      simp only [laplacian, coordinate, spatial, Finset.smul_sum, pow_succ]
    rw [time k hk v t (hT.trans_le ht), hc, hg, hl, ← smul_add, ← smul_add,
      h.equation _ (maps (t,x) ht), smul_comm]
  · intro t _; simp [pressure]

/-- A scaled classical QFA tail, agreement with the QFB velocity on the cell,
and the energy equality and unique future of that same periodic path. -/
def LinkedTail (ν k : ℝ) (u : SingularClosure.Velocity)
    (G : QuasiFeffermanB.WeakGradientTrajectory) (T : ℝ) : Prop :=
  ∃ v p, PhysicalRoot.ClassicalTail ν T (velocity k v) (pressure k p) ∧
    (∀ t ≥ T, ∀ᵐ y ∂volume.restrict unitCube,
      velocity k v t (k⁻¹ • y) = k • u (k ^ 2 * t) y) ∧
    QuasiFeffermanB.TailEnergyEquality ν u G (k ^ 2 * T) ∧
    QuasiFeffermanB.UniqueFuture ν u G (k ^ 2 * T)

/-- One actual QFB weak path for the given datum. At every admissible physical
time its rescaled representative satisfies the QFA classical-tail contract
and agrees with the same original path in unit-cell coordinates. -/
theorem exists_linked_witness {ν k : ℝ} (hν : 0 < ν) (hk : 0 < k)
    (b : CriticalPhysicalL2) (hb : QuasiFeffermanB.EnergySigmaZero b) :
    ∃ u G, CriticalLerayHopf ν b u G ∧ ∀ T : ℝ, QuasiFeffermanB.cutoff b ν < k ^ 2 * T →
      LinkedTail ν k u G T := by
  obtain ⟨⟨u, G, hu⟩, hall⟩ := QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED ν hν b hb
  refine ⟨u, G, hu, fun T hT => ?_⟩
  obtain ⟨⟨v, p, hc, hrep⟩, he, hf⟩ := (hall u G hu).2 _ hT
  have hcut : 0 ≤ QuasiFeffermanB.cutoff b ν := by unfold QuasiFeffermanB.cutoff; positivity
  have ht := pos_of_mul_pos_right (hcut.trans_lt hT) (sq_nonneg k)
  refine ⟨v, p, rescale_classicalTail hk ht hc, ?_, he, hf⟩
  intro t ht'
  filter_upwards [hrep _ (mul_le_mul_of_nonneg_left ht' (sq_nonneg k))] with y hy
  simp [velocity, smul_smul, hk.ne', hy]

/-- The box-independent clock expressed in either endpoint's constants. -/
theorem converted_cutoff {ν : ℝ} (hν : 0 < ν) (a : SpatialL2) :
    (27 * Real.pi ^ 2 / 64) * PhysicalRoot.cutoff ν a =
      ‖a‖ ^ 4 / (8 * Real.pi ^ 2 * ν ^ 5) := by
  unfold PhysicalRoot.cutoff
  field_simp [Real.pi_pos.ne', hν.ne']
  ring

/-- If one-cell energies recover the original whole-space energy, the
physical QFB clocks converge. Hence every strictly later physical time
works for all sufficiently large indices. -/
theorem eventually_regular_of_cell_energy_limit {ν T : ℝ} (hν : 0 < ν) (a : SpatialL2)
    (k : ℕ → ℝ) (hk : ∀ n, 0 < k n) (b : ℕ → CriticalPhysicalL2)
    (he : Tendsto (fun n => ‖b n‖ ^ 2 / k n) atTop (𝓝 (‖a‖ ^ 2)))
    (hT : (27 * Real.pi ^ 2 / 64) * PhysicalRoot.cutoff ν a < T) :
    ∀ᶠ n in atTop, QuasiFeffermanB.cutoff (b n) ν < k n ^ 2 * T := by
  have hc := (he.pow 2).div_const (8 * Real.pi ^ 2 * ν ^ 5)
  rw [converted_cutoff hν a, show (4 : ℕ) = 2 * 2 by decide, pow_mul] at hT
  filter_upwards [hc.eventually_lt_const hT] with n hn
  rw [mul_comm (k n ^ 2) T]
  apply (div_lt_iff₀ (sq_pos_of_pos (hk n))).mp
  convert hn using 1
  unfold QuasiFeffermanB.cutoff
  field_simp [(hk n).ne', Real.pi_pos.ne', hν.ne']

/-- Periodic pressure gradients and coordinate constants are the tests in the
QFB datum contract. Their orthogonal complement is closed in the cell L². -/
private def tests : Set CriticalPhysicalL2 := {w |
  (∃ (p : Vec → ℝ) (hp : ContDiff ℝ ∞ p), SpatialPeriodic p ∧
    w = physicalFieldL2 (SingularClosure.gradient p) (criticalWeak_gradient_continuous p hp)) ∨
  ∃ i : Fin 3, w = physicalFieldL2 (fun _ => unitVector i) continuous_const}

private def testSpace := Submodule.span ℝ tests

private theorem projection_admissible (b : CriticalPhysicalL2) :
    QuasiFeffermanB.EnergySigmaZero (testSpaceᗮ.starProjection b) := by
  let c := testSpaceᗮ.starProjection b
  have hc : c ∈ testSpaceᗮ := testSpaceᗮ.starProjection_apply_mem b
  have ann (f : Field) (hf : Continuous f) (ht : physicalFieldL2 f hf ∈ tests) :
      physicalFieldInner (c : Field) f = 0 := by
    have h := (Submodule.mem_orthogonal' testSpace c).mp hc (physicalFieldL2 f hf)
      (Submodule.subset_span ht)
    rw [critical_physicalFieldInner_eq_L2_inner _ _ (Lp.memLp c)
      (critical_continuous_memLp_cube f hf 2)]
    simpa [physicalFieldL2] using h
  exact ⟨fun p hp hper => ann _ _ (Or.inl ⟨p, hp, hper, rfl⟩),
    fun i => ann _ _ (Or.inr ⟨i, rfl⟩)⟩

/-- Velocity read from the physical box with corner `o` and side `1/k`, in
unit-torus variables. -/
private def pull (a : SpatialL2) (k : ℝ) (o : Vec) : Field :=
  fun y => k⁻¹ • a (k⁻¹ • y + o)

private theorem pull_memLp (a : SpatialL2) {k : ℝ} (hk : 0 < k) (o : Vec) :
    MemLp (pull a k o) 2 volume := by
  have ht := (Lp.memLp a).comp_measurePreserving (measurePreserving_add_right volume o)
  have hm : MemLp (fun x : Vec => a (x + o)) 2 (Measure.map (fun x : Vec => k⁻¹ • x) volume) := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hk.ne')]
    exact ht.smul_measure ENNReal.ofReal_ne_top
  exact (hm.comp_of_map (measurable_const_smul k⁻¹).aemeasurable).const_smul k⁻¹

/-- The box datum used by QFB is determined by the prescribed physical field,
box size and corner. Projection removes exactly the pressure tests and mean. -/
def boxDatum (a : SpatialL2) {k : ℝ} (hk : 0 < k) (o : Vec) : CriticalPhysicalL2 :=
  testSpaceᗮ.starProjection (((pull_memLp a hk o).restrict unitCube).toLp (pull a k o))

theorem boxDatum_admissible (a : SpatialL2) {k : ℝ} (hk : 0 < k) (o : Vec) :
    QuasiFeffermanB.EnergySigmaZero (boxDatum a hk o) := projection_admissible _

private theorem mem_orthogonal_of_admissible {φ : CriticalPhysicalL2}
    (hφ : QuasiFeffermanB.EnergySigmaZero φ) : φ ∈ testSpaceᗮ := by
  apply (Submodule.mem_orthogonal' testSpace φ).mpr
  intro w hw
  change w ∈ Submodule.span ℝ tests at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    have eq (f : Field) (hf : Continuous f) :
        inner ℝ φ (physicalFieldL2 f hf) = physicalFieldInner (φ : Field) f := by
      rw [critical_physicalFieldInner_eq_L2_inner _ _ (Lp.memLp φ)
        (critical_continuous_memLp_cube f hf 2)]
      simp [physicalFieldL2]
    rcases hw with ⟨p, hp, hper, rfl⟩ | ⟨i, rfl⟩
    · exact (eq _ _).trans (hφ.gradient_annihilation p hp hper)
    · exact (eq _ _).trans (hφ.mean_zero i)
  | zero => simp
  | add _ _ _ _ ih ih' => simp [inner_add_right, ih, ih']
  | smul _ _ _ ih => simp [inner_smul_right, ih]

/-- Every admissible velocity probe sees exactly the rescaled original datum
at time zero, even when the box intersects its support. -/
theorem boxDatum_inner (a : SpatialL2) {k : ℝ} (hk : 0 < k) (o : Vec)
    (φ : CriticalPhysicalL2) (hφ : QuasiFeffermanB.EnergySigmaZero φ) :
    inner ℝ (boxDatum a hk o) φ =
      ∫ y in unitCube, inner ℝ (k⁻¹ • a (k⁻¹ • y + o)) (φ y) := by
  have hfix : testSpaceᗮ.starProjection φ = φ :=
    Submodule.starProjection_eq_self_iff.mpr (mem_orthogonal_of_admissible hφ)
  unfold boxDatum
  rw [Submodule.inner_starProjection_left_eq_right, hfix, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [((pull_memLp a hk o).restrict unitCube).coeFn_toLp] with y hy
  rw [hy]
  rfl

/-- Changing variables in dimension three and projecting gives a bound
uniform in the physical size and position of the box. -/
theorem boxDatum_energy_le (a : SpatialL2) {k : ℝ} (hk : 0 < k) (o : Vec) :
    ‖boxDatum a hk o‖ ^ 2 ≤ k * ‖a‖ ^ 2 := by
  let raw := ((pull_memLp a hk o).restrict unitCube).toLp (pull a k o)
  have hnorm : ‖boxDatum a hk o‖ ≤ ‖raw‖ := by
    exact testSpaceᗮ.norm_starProjection_apply_le raw
  have hraw : ‖raw‖ ^ 2 = ∫ y in unitCube, ‖pull a k o y‖ ^ 2 := by
    rw [show ‖raw‖ = _ from Lp.norm_toLp _ _]
    exact critical_eLpNorm_two_toReal_sq _ ((pull_memLp a hk o).restrict unitCube)
  have hvol : (∫ x, ‖a x‖ ^ 2) = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := a), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  calc
    ‖boxDatum a hk o‖ ^ 2 ≤ ‖raw‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := hraw
    _ ≤ ∫ y, ‖pull a k o y‖ ^ 2 := setIntegral_le_integral
      (pull_memLp a hk o).norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    _ = k * ‖a‖ ^ 2 := by
      simp only [pull, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk), mul_pow,
        integral_const_mul]
      rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x : Vec => ‖a (x + o)‖ ^ 2) hk.le,
        integral_add_right_eq_self (fun x : Vec => ‖a x‖ ^ 2) o, hvol]
      simp [finrank_euclideanSpace, hk.ne', smul_eq_mul, pow_succ, mul_assoc]

/-- The selected weak paths have a uniform physical one-cell energy bound at
every nonnegative time, including the times before their classical tails. -/
theorem cell_path_energy_le {ν k : ℝ} (hν : 0 ≤ ν) (hk : 0 < k) (a : SpatialL2) (o : Vec)
    {u G} (hu : CriticalLerayHopf ν (boxDatum a hk o) u G) {t : ℝ} (ht : 0 ≤ t) :
    physicalEnergy (u (k ^ 2 * t)) / k ≤ ‖a‖ ^ 2 := by
  apply (div_le_iff₀ hk).mpr
  rw [mul_comm (‖a‖ ^ 2) k]
  exact (hu.velocity_energy_le_initial hν (mul_nonneg (sq_nonneg _) ht)).trans
    (boxDatum_energy_le a hk o)

/-- Every physical datum supplies a QFB path on each chosen box. One path
per box works at all times beyond the converted QFA cutoff. Spatial
agreement is in coordinates based at that box's corner. -/
theorem exists_witness_from_datum {ν k : ℝ} (hν : 0 < ν) (hk : 0 < k)
    (a : MethbokeAddon.QuasiFeffermanA.EnergyDatum) (o : Vec) :
    ∃ u G, CriticalLerayHopf ν (boxDatum a.val hk o) u G ∧
      ∀ T : ℝ, (27 * Real.pi ^ 2 / 64) * PhysicalRoot.cutoff ν a.val < T →
        LinkedTail ν k u G T := by
  obtain ⟨u, G, hu, htail⟩ := exists_linked_witness hν hk _ (boxDatum_admissible a.val hk o)
  refine ⟨u, G, hu, fun T hT => htail T ?_⟩
  have he := pow_le_pow_left₀ (sq_nonneg _) (boxDatum_energy_le a.val hk o) 2
  have hden : 0 < 8 * Real.pi ^ 2 * ν ^ 5 := by positivity
  rw [converted_cutoff hν a.val] at hT
  unfold QuasiFeffermanB.cutoff
  apply (div_lt_iff₀ hden).mpr
  calc
    _ ≤ k ^ 2 * ‖a.val‖ ^ 4 := by simpa only [mul_pow, ← pow_mul, Nat.reduceMul] using he
    _ < _ := by
      simpa only [mul_assoc] using mul_lt_mul_of_pos_left ((div_lt_iff₀ hden).mp hT) (sq_pos_of_pos hk)

end
end AttackOnStokes.QFAEquivalence3.BoxWitness
