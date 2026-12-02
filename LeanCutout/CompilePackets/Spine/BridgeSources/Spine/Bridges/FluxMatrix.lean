import Spine.Bridges.PeriodicFlux

namespace AttackOnStokes.Bridges.FluxMatrix
open MeasureTheory Set FourierTrace SobolevProduct
open scoped ENNReal InnerProductSpace
noncomputable section
abbrev Matrix (n : ℕ) := EuclideanSpace ℂ (Fin n × Fin n)
variable {n : ℕ}

def outer (u v : Velocity n) : Matrix n := WithLp.toLp 2 (fun p => u p.1*v p.2)

theorem norm_outer (u v : Velocity n) : ‖outer u v‖=‖u‖*‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [outer,WithLp.ofLp_toLp,norm_mul,mul_pow,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem continuous_outer : Continuous (fun p : Velocity n × Velocity n => outer p.1 p.2) := by
  unfold outer; apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi; intro i
  exact ((PiLp.continuous_apply 2 _ i.1).comp continuous_fst).mul ((PiLp.continuous_apply 2 _ i.2).comp continuous_snd)

private theorem addL (a b c : Velocity n) : outer (a+b) c=outer a c+outer b c := by ext i; simp [outer,add_mul]
private theorem addR (a b c : Velocity n) : outer a (b+c)=outer a b+outer a c := by ext i; simp [outer,mul_add]
private theorem smulL (r : ℝ) (a b : Velocity n) : outer (r • a) b = r • outer a b := by ext i; simp [outer,Complex.real_smul,mul_assoc]
private theorem smulR (r : ℝ) (a b : Velocity n) : outer a (r • b) = r • outer a b := by ext i; simp [outer,Complex.real_smul,mul_left_comm]

variable {Ω U : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  (μ : Measure Ω) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

def integral (u v : Ω → Velocity n) (z : Ω) : Matrix n := ∫ x, outer (u x) (v (z-x)) ∂μ

omit [SecondCountableTopology Ω] [SFinite μ] in
private theorem preserve (z : Ω) : MeasurePreserving (fun x => z-x) μ μ := by
  simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)

omit [SecondCountableTopology Ω] [SFinite μ] in
private theorem integrable {u v : Ω → Velocity n} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (z : Ω) :
    Integrable (fun x => outer (u x) (v (z-x))) μ := by
  have ht := hv.comp_measurePreserving (preserve μ z)
  refine (hu.norm.integrable_mul ht.norm).mono' (continuous_outer.comp_aestronglyMeasurable (hu.1.prodMk ht.1)) ?_
  exact .of_forall fun x => (norm_outer (u x) (v (z-x))).le

omit [SecondCountableTopology Ω] [SFinite μ] in
theorem component {u v : Ω → Velocity n} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (z : Ω) (i j : Fin n) :
    integral μ u v z (i,j) = CriticalConvolution.coefficient μ (fun x => u x i) (fun x => v x j) z := by
  let L := PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin n × Fin n => ℂ) (i,j)
  exact (L.integral_comp_comm (integrable μ hu hv z)).symm

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem measurable {u v : Ω → Velocity n} (hu : Measurable u) (hv : Measurable v) : Measurable (integral μ u v) :=
  ((continuous_outer.measurable.comp ((hu.comp measurable_snd).prodMk (hv.comp (measurable_fst.sub measurable_snd)))).stronglyMeasurable.integral_prod_right').measurable

omit [BorelSpace Ω] [SecondCountableTopology Ω] [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem energy_bound (ρ : Ω → ℝ) (e : ℕ) (u v : Ω → Velocity n) :
    energy μ ρ e (fun x => ‖integral μ u v x‖ₑ) ≤ energy μ ρ e (envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖v x‖ₑ)) := by
  apply lintegral_mono; intro z; apply pow_le_pow_left'; apply mul_le_mul_right
  apply (enorm_integral_le_lintegral_enorm _).trans; apply lintegral_mono; intro x
  change ‖outer (u x) (v (z-x))‖ₑ ≤ ‖u x‖ₑ * ‖v (z-x)‖ₑ
  rw [← ofReal_norm,norm_outer,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]

omit [SecondCountableTopology Ω] [SFinite μ] in
private theorem congr_ae {u v u' v' : Ω → Velocity n} (hu : u=ᵐ[μ]u') (hv : v=ᵐ[μ]v') (z : Ω) :
    integral μ u v z=integral μ u' v' z := by
  apply integral_congr_ae; filter_upwards [hu,(preserve μ z).quasiMeasurePreserving.ae hv] with x hx hy
  rw [hx,show v (z-x)=v' (z-x) from hy]

variable [AddCommGroup U] [Module ℝ U] {raw : U → Ω → Velocity n}
omit [SecondCountableTopology Ω] [SFinite μ] in
theorem add_left (h : SpatialFlux.RawInput μ raw) (a b c : U) (z : Ω) :
    integral μ (raw (a+b)) (raw c) z = integral μ (raw a) (raw c) z+integral μ (raw b) (raw c) z := by
  rw [congr_ae μ (h.add a b) Filter.EventuallyEq.rfl z]
  simp only [integral,Pi.add_apply,addL,integral_add (integrable μ (h.mem a) (h.mem c) z) (integrable μ (h.mem b) (h.mem c) z)]

omit [SecondCountableTopology Ω] [SFinite μ] in
theorem add_right (h : SpatialFlux.RawInput μ raw) (a b c : U) (z : Ω) :
    integral μ (raw a) (raw (b+c)) z = integral μ (raw a) (raw b) z+integral μ (raw a) (raw c) z := by
  rw [congr_ae μ Filter.EventuallyEq.rfl (h.add b c) z]
  simp only [integral,Pi.add_apply,addR,integral_add (integrable μ (h.mem a) (h.mem b) z) (integrable μ (h.mem a) (h.mem c) z)]

omit [SecondCountableTopology Ω] [SFinite μ] in
theorem smul_left (h : SpatialFlux.RawInput μ raw) (c : ℝ) (a b : U) (z : Ω) :
    integral μ (raw (c • a)) (raw b) z = c • integral μ (raw a) (raw b) z := by
  rw [congr_ae μ (h.smul c a) Filter.EventuallyEq.rfl z]; simp only [integral,Pi.smul_apply,smulL,integral_smul]
omit [SecondCountableTopology Ω] [SFinite μ] in
theorem smul_right (h : SpatialFlux.RawInput μ raw) (c : ℝ) (a b : U) (z : Ω) :
    integral μ (raw a) (raw (c • b)) z = c • integral μ (raw a) (raw b) z := by
  rw [congr_ae μ Filter.EventuallyEq.rfl (h.smul c b) z]; simp only [integral,Pi.smul_apply,smulR,integral_smul]

#print axioms component
#print axioms energy_bound
end
end AttackOnStokes.Bridges.FluxMatrix