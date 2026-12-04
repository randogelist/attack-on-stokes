import Spine.Bridges.O4PeriodicReference
import Spine.Bridges.D2_TORUS

/-! # O4: physical smooth periodic data calibration

Use the actual nonzero, Hermitian, transverse Fourier coordinates of
the global Hilbert graph and the native Haar coefficient map of D2.
The critical trace order is q/2 in spatial dimension q+2.

Every physical smooth datum is encoded at the original critical
weight, using the native integer-order Parseval estimate. Conversely,
rapid Fourier arrays in the critical trace space are synthesized as
actual smooth mean-zero solenoidal fields. In particular the finite
spectral data core is contained in the physical smooth trace domain.

This is a source candidate. The equivalence below is set-level;
Fréchet continuity and time-dependent physical reference calibration
are separate obligations. No nonlinear coverage assertion is made.
-/

namespace AttackOnStokes.Bridges.O4PeriodicPhysicalData
open MeasureTheory Set Filter FourierTrace
open O4PeriodicHalfLine
open scoped ENNReal BigOperators ComplexConjugate Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (q : ℕ)
abbrev Freq := D2_TORUS.Frequency (q+2)
abbrev PhysicalData := D2_TORUS.physicalSpace (q+2)
def order : ℝ := (q : ℝ)/2

/-- The excluded mode is restored by zero, and every other coefficient
is decoded with its original physical Sobolev weight. -/
def raw (r : ℝ) (a : V q) : D2_TORUS.Coefficients (q+2) :=
  fun k i => if hk : k ≠ 0 then
    coefficients (model q) r a ⟨k,hk⟩ i else 0

@[simp] theorem raw_zero (r : ℝ) (a : V q) (i : Fin (q+2)) :
    raw q r a 0 i = 0 := by simp [raw]

theorem raw_nonzero (r : ℝ) (a : V q) (k : Freq q)
    (hk : k ≠ 0) (i : Fin (q+2)) :
    raw q r a k i = coefficients (model q) r a ⟨k,hk⟩ i := by
  simp [raw,hk]

private theorem point_admissible (a : V q) (k : Lattice (q+2)) :
    (∀ i, a.val ((model q).reflect k) i = conj (a.val k i)) ∧
      ∑ i, ((model q).coord k i : ℂ) * a.val k i = 0 := by
  have h : FourierTrace.admissible (model q) a.val := a.property
  exact Measure.ae_count_iff.mp h k

theorem raw_reality (r : ℝ) (a : V q) (k : Freq q) (i : Fin (q+2)) :
    raw q r a (-k) i = star (raw q r a k i) := by
  by_cases hk : k = 0
  · subst k
    simp
  · have hn := neg_ne_zero.mpr hk
    rw [raw_nonzero q r a (-k) hn i,raw_nonzero q r a k hk i]
    let l : Lattice (q+2) := ⟨k,hk⟩
    change coefficients (model q) r a ((model q).reflect l) i =
      star (coefficients (model q) r a l i)
    simp [coefficients,PiLp.smul_apply,Complex.real_smul,
      (model q).even l,(point_admissible q a l).1 i,Complex.star_def]

theorem raw_transverse (r : ℝ) (a : V q) (k : Freq q) :
    ∑ i, (k i : ℂ) * raw q r a k i = 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · let l : Lattice (q+2) := ⟨k,hk⟩
    have h := (point_admissible q a l).2
    change ∑ i, (k i : ℂ) * a.val l i = 0 at h
    simp only [raw, dif_pos hk,coefficients,PiLp.smul_apply,Complex.real_smul]
    simp_rw [mul_left_comm (↑(k _) : ℂ) (↑((model q).m l^(-r/2)) : ℂ)]
    rw [← Finset.mul_sum,h,mul_zero]

/-- Equality of the physical raw coefficients determines the original
Hilbert datum, not a reweighted or approximate copy. -/
theorem raw_injective (r : ℝ) : Function.Injective (raw q r) := by
  intro a b h
  apply Subtype.ext
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  have e : coefficients (model q) r a k = coefficients (model q) r b k := by
    ext i
    have hi := congrFun (congrFun h k.val) i
    simpa only [raw_nonzero q r a k.val k.property i,
      raw_nonzero q r b k.val k.property i] using hi
  change (model q).m k^(-r/2) • a.val k =
    (model q).m k^(-r/2) • b.val k at e
  exact (smul_right_injective (M:=Velocity (q+2))
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le ((model q).one_le k)) _).ne') e

/-- Finite-band support on the full integer lattice, including the
separately restored zero mode. -/
theorem raw_finite {a : V q} (ha : a ∈ O4PeriodicReference.dataCore q)
    (r : ℝ) (i : Fin (q+2)) :
    (Function.support (fun k => raw q r a k i)).Finite := by
  have hs := O4PeriodicReference.dataCore_finite q ha r
  apply (hs.image (fun k : Lattice (q+2) => k.val)).subset
  intro k hk
  by_cases hz : k = 0
  · subst k
    exact (hk (raw_zero q r a i)).elim
  · refine ⟨⟨k,hz⟩,?_,rfl⟩
    intro he
    apply hk
    rw [raw_nonzero q r a k hz i,he] <;> rfl

theorem finite_constraint {a : V q} (ha : a ∈ O4PeriodicReference.dataCore q)
    (r : ℝ) : D2_TORUS.Primes.Constraint (raw q r a) := by
  classical
  refine ⟨?_,raw_zero q r a,raw_reality q r a,raw_transverse q r a⟩
  intro m i
  let S := (raw_finite q ha r i).toFinset
  apply summable_of_ne_finset_zero (s:=S)
  intro k hk
  have hz : raw q r a k i = 0 := by
    by_contra hn
    apply hk
    change k ∈ (raw_finite q ha r i).toFinset
    simpa only [Set.Finite.mem_toFinset,Function.mem_support] using hn
  simp [hz]

/-- This predicate has no artificial regularity requirement: by D2
it is exactly the Fourier characterization of physical C∞σ,0. -/
def smoothData (a : V q) : Prop :=
  D2_TORUS.Primes.Constraint (raw q (order q) a)

theorem dataCore_smooth {a : V q} (ha : a ∈ O4PeriodicReference.dataCore q) :
    smoothData q a := finite_constraint q ha (order q)

theorem smoothData_dense : Dense {a : V q | smoothData q a} :=
  (O4PeriodicReference.dataCore_dense q).mono (fun _ h => dataCore_smooth q h)

def decode (a : V q) (ha : smoothData q a) : PhysicalData q :=
  ⟨ModifiedNSE.PhysicalFourierSynthesis.field (raw q (order q) a),
    D2_TORUS.reconstructed_admissible ha⟩

theorem decode_coeff (a : V q) (ha : smoothData q a) :
    ModifiedNSE.Physical.coeff (decode q a ha).val = raw q (order q) a :=
  D2_TORUS.reconstructed_coeff ha

/-- The actual critical trace encoding of any smooth datum exists by
integer-order physical Parseval, without a new summability premise. -/
private theorem encoding_exists (v : PhysicalData q) :
    ∃ a : V q, raw q (order q) a = ModifiedNSE.Physical.coeff v.val := by
  let M := model q
  let g (k : Lattice (q+2)) : Velocity (q+2) :=
    WithLp.toLp 2 (ModifiedNSE.Physical.coeff v.val k.val)
  let A (k : Lattice (q+2)) := M.m k^(order q/2) • g k
  have hfull : Summable (fun k : Freq q =>
      (4*Real.pi^2*D2_TORUS.Primes.squaredRadius k)^q *
        ∑ i, ‖ModifiedNSE.Physical.coeff v.val k i‖^2) := by
    have h := hasSum_sum (s:=Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin (q+2)))) =>
      D2_TORUS.physicalEnergyLevel_hasSum v i q [])
    exact (h.congr_fun (fun k => by
      simp [D2_TORUS.multiplier,Finset.mul_sum])).summable
  have hsub : Summable (fun k : Lattice (q+2) => M.m k^q * ‖g k‖^2) := by
    have h := hfull.comp_injective (show Function.Injective
      ((↑) : Lattice (q+2) → Freq q) from Subtype.val_injective)
    simpa only [Function.comp_def, M,model,CriticalDuhamel.Periodic.model,
      FourierTrace.periodic,if_true,zero_add,latticeEigen,
      D2_TORUS.Primes.squaredRadius,EuclideanSpace.norm_sq_eq,
      g,PiLp.toLp_apply] using h
  have hn (k : Lattice (q+2)) : ‖A k‖^2 ≤ M.m k^q * ‖g k‖^2 := by
    have hp := zero_lt_one.trans_le (M.one_le k)
    rw [show A k = M.m k^(order q/2) • g k from rfl,norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),mul_pow,
      ← Real.rpow_mul_natCast hp.le,
      show (order q/2)*(2:ℕ) = order q by ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (M.one_le k) (by
      unfold order
      have hh : 0 ≤ (q:ℝ) := by positivity
      linarith)
  have hA : MemLp A 2 M.μ := by
    apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable A).aestronglyMeasurable).2
    change Integrable (fun k => ‖A k‖^2) Measure.count
    apply integrable_count_iff.2
    simp only [norm_pow,norm_norm]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hn hsub
  have hv := D2_TORUS.physical_constrained v.property
  have hg : ∀ᵐ k ∂M.μ, (∀ i, g (M.reflect k) i = conj (g k i)) ∧
      ∑ i, (M.coord k i : ℂ)*g k i = 0 := by
    apply Filter.Eventually.of_forall
    intro k
    constructor
    · intro i
      simpa [g,M,model,CriticalDuhamel.Periodic.model,FourierTrace.periodic,
        Complex.star_def] using hv.2.2.1 k.val i
    · simpa [g,M,model,CriticalDuhamel.Periodic.model,FourierTrace.periodic] using
        hv.2.2.2 k.val
  obtain ⟨a,ha⟩ := FourierTrace.of_coefficients M (order q) g hA hg
  refine ⟨a,?_⟩
  funext k i
  by_cases hk : k = 0
  · subst k
    rw [raw_zero,hv.2.1]
  · have e := Measure.ae_count_iff.mp ha (⟨k,hk⟩ : Lattice (q+2))
    rw [raw_nonzero q (order q) a k hk i,e] <;> rfl

def encode (v : PhysicalData q) : V q := (encoding_exists q v).choose

theorem encode_coeff (v : PhysicalData q) :
    raw q (order q) (encode q v) = ModifiedNSE.Physical.coeff v.val :=
  (encoding_exists q v).choose_spec

theorem encode_smooth (v : PhysicalData q) : smoothData q (encode q v) := by
  unfold smoothData
  rw [encode_coeff]
  exact D2_TORUS.physical_constrained v.property

theorem decode_encode (v : PhysicalData q) :
    decode q (encode q v) (encode_smooth q v) = v := by
  apply Subtype.ext
  change ModifiedNSE.PhysicalFourierSynthesis.field (raw q (order q) (encode q v)) = v.val
  rw [encode_coeff]
  exact ModifiedNSE.PhysicalFourierSynthesis.field_coeff v.val v.property

theorem encode_decode (a : V q) (ha : smoothData q a) :
    encode q (decode q a ha) = a := by
  apply raw_injective q (order q)
  rw [encode_coeff,decode_coeff]

/-- The original physical smooth trace space and the rapidly decaying
critical Hilbert data are exactly the same data in two coordinates.
This is NOT yet the topological or Lie isomorphism. -/
def GGH_PERIODIC_PHYSICAL_DATUM_EQUIV :
    PhysicalData q ≃ {a : V q // smoothData q a} where
  toFun v := ⟨encode q v,encode_smooth q v⟩
  invFun a := decode q a.val a.property
  left_inv := decode_encode q
  right_inv a := Subtype.ext (encode_decode q a.val a.property)

theorem encode_range : range (encode q) = {a : V q | smoothData q a} := by
  ext a
  constructor
  · rintro ⟨v,rfl⟩
    exact encode_smooth q v
  · intro h
    exact ⟨decode q a h,encode_decode q a h⟩

theorem physical_trace_dense : Dense (range (encode q)) := by
  rw [encode_range]
  exact smoothData_dense q

/-- The density of physical smooth initial traces is no longer an
extra O4 hypothesis. Every finite spectral reference center has a
physical datum with precisely its original Fourier coefficients. -/
theorem finite_center_physical {x : Coordinate q}
    (hx : x ∈ O4PeriodicReference.referenceCore q) :
    ∃ a : PhysicalData q, encode q a = O4PeriodicGraph.trace q x :=
  ⟨decode q x.fst (dataCore_smooth q hx.1),
    encode_decode q x.fst (dataCore_smooth q hx.1)⟩

#check @GGH_PERIODIC_PHYSICAL_DATUM_EQUIV
#check @physical_trace_dense
#check @finite_center_physical

end
end AttackOnStokes.Bridges.O4PeriodicPhysicalData
