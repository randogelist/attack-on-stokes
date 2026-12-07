import ModifiedNSE.PhysicalFourierDerivatives
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Spine.Bridges.Prelude

/-! # D2-TORUS · ARITHMETICAL_CINF_SIGMA_DIMENSIONAL_PERIODIC

Scope. Use Haar probability and the character exp(2πi k·x). Fix d distinct primes. Set G_d to
their multiplicative subgroup in the positive rationals. Coefficients vanish at 1, satisfy
b(g⁻¹)=conj b(g), and valuation(g)·b(g)=0, with all polynomially weighted ℓ¹ moments finite.

Registered identity. b_{e(k)}=â(k), u(x)=Σ_g b_g exp(2πi v(g)·x); ∂ₜb_g=−4π²ν|v(g)|²b_g−2πi
P_{v(g)}Σ_{hr=g}(b_h·v(r))b_r for g≠1.

Proof status in the dossier. Derived on the registered inputs. The T³ arithmetic equivalence and
arbitrary-dimensional ordinary synthesis and transport have local sources. The all-dimensional
prime-index Fréchet equivalence and its fully reindexed evolution follow on paper and still need
native assembly. Coordinate recovery alone gives no PDE admission.

Dossier: endpoints/subspines/D2-TORUS.md
-/

namespace AttackOnStokes.Bridges.D2_TORUS

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (U B K G : Type*) where
  index : K ≃ G
  fourier : U → B
  physicalCoeff : U → K → ℂ
  coeff : B → G → ℂ
  solenoidal : U → Prop
  constrained : B → Prop
  energy : ℕ → U → ℝ
  weightedSum : ℕ → B → ℝ
  coeffDt : B → G → ℂ
  zeroMode : G
  solves : U → Prop
  inverseFourier : B → U
  nu : ℝ
  frequencySq : G → ℝ
  projectedConvolution : B → G → ℂ

variable {U B K G : Type*} [TopologicalSpace U] [TopologicalSpace B] (ctx : Context U B K G)

/-- Prime valuations reindex each Fourier mode bijectively and transport the linear constraints.
Inputs: toPrime, encodeUnit_add, physical_reality, physical_coeff_solenoidal. -/
def step1 : Prop :=
  ∀ u k, ctx.coeff (ctx.fourier u) (ctx.index k) = ctx.physicalCoeff u k

/-- The transform is a real Fréchet-linear equivalence onto the constrained rapidly decreasing
sequences. Inputs: S1, ANALYTICAL_EMPORER_IDENTITY, physical_moment_summable, field_coeff,
field_contDiff. -/
def step2 : Prop :=
  Set.BijOn ctx.fourier {u | ctx.solenoidal u} {b | ctx.constrained b} ∧
  ContinuousOn ctx.fourier {u | ctx.solenoidal u} ∧
  ContinuousOn ctx.inverseFourier {b | ctx.constrained b} ∧
  (∀ u, ctx.solenoidal u → ctx.inverseFourier (ctx.fourier u) = u) ∧
  (∀ b, ctx.constrained b → ctx.solenoidal (ctx.inverseFourier b) ∧
    ctx.fourier (ctx.inverseFourier b) = b)

/-- The same identification preserves Sobolev energies and the sign of the physical equation.
Inputs: S2, term, rhs, transport_zero. -/
def step3 : Prop :=
  ∀ u, ctx.solves u → (∀ m, ctx.energy m u = ctx.weightedSum m (ctx.fourier u)) ∧ ∀ g, g ≠
    ctx.zeroMode → ctx.coeffDt (ctx.fourier u) g = -(4 * (Real.pi : ℂ) ^ 2 * ctx.nu *
    ctx.frequencySq g) * ctx.coeff (ctx.fourier u) g - (2 * (Real.pi : ℂ) * Complex.I) *
    ctx.projectedConvolution (ctx.fourier u) g

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

noncomputable section
open scoped BigOperators Topology
open Filter

abbrev Frequency (d : ℕ) := Fin d → ℤ
abbrev Coefficients (d : ℕ) := Frequency d → Fin d → ℂ

structure Primes (d : ℕ) where
  p : Fin d → ℕ
  prime : ∀ i, (p i).Prime
  distinct : Function.Injective p

namespace Primes
variable {d : ℕ} (P : Primes d)

def encode (k : Frequency d) : ℚ := ∏ j, (P.p j : ℚ) ^ k j

theorem positive (k : Frequency d) : 0 < P.encode k :=
  Finset.prod_pos (fun j _ => zpow_pos (by exact_mod_cast (P.prime j).pos) _)

@[simp] theorem encode_zero : P.encode 0 = 1 := by simp [encode]

theorem encode_add (k l : Frequency d) : P.encode (k+l) = P.encode k * P.encode l := by
  unfold encode
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => zpow_add₀ (by exact_mod_cast (P.prime j).ne_zero) _ _)

private theorem prime_valuation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    padicValRat p (q : ℚ) = if p = q then 1 else 0 := by
  by_cases he : p=q
  · subst q
    simpa using padicValRat.self hp.one_lt
  · have hn : ¬p ∣ q := fun h => he ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    simp [he,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hn]

def valuations (a : ℚ) : Frequency d := fun j => padicValRat (P.p j) a

@[simp] theorem decode_encode (k : Frequency d) : P.valuations (P.encode k) = k := by
  funext i
  let : Fact (P.p i).Prime := ⟨P.prime i⟩
  have hn (j : Fin d) : (P.p j : ℚ)^k j ≠ 0 :=
    zpow_ne_zero _ (by exact_mod_cast (P.prime j).ne_zero)
  have he (s : Finset (Fin d)) : padicValRat (P.p i) (∏ j ∈ s, (P.p j : ℚ)^k j) =
      ∑ j ∈ s, k j*(if i=j then 1 else 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,padicValRat.mul (hn j)
        (Finset.prod_ne_zero_iff.mpr (fun z _ => hn z)),padicValRat.zpow,ih,
        prime_valuation (P.prime i) (P.prime j)]
      simp [P.distinct.eq_iff]
  simpa [valuations,encode] using he Finset.univ

def unit (k : Frequency d) : ℚˣ := Units.mk0 _ (P.positive k).ne'

@[simp] theorem unit_zero : P.unit 0 = 1 := Units.ext (P.encode_zero)
@[simp] theorem unit_add (k l : Frequency d) : P.unit (k+l) = P.unit k * P.unit l := Units.ext (P.encode_add k l)
@[simp] theorem unit_neg (k : Frequency d) : P.unit (-k) = (P.unit k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←P.unit_add]
  simp

def subgroup : Subgroup ℚˣ where
  carrier := Set.range P.unit
  one_mem' := ⟨0,P.unit_zero⟩
  mul_mem' := by rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩; exact ⟨k+l,P.unit_add k l⟩
  inv_mem' := by rintro _ ⟨k,rfl⟩; exact ⟨-k,P.unit_neg k⟩

abbrev Index := ↥P.subgroup

def valuation (g : P.Index) : Frequency d := P.valuations (g.val : ℚ)

def index : Frequency d ≃ P.Index where
  toFun k := ⟨P.unit k,k,rfl⟩
  invFun := P.valuation
  left_inv := P.decode_encode
  right_inv := by
    rintro ⟨v,k,rfl⟩
    apply Subtype.ext
    exact congrArg P.unit (P.decode_encode k)

@[simp] theorem valuation_index (k : Frequency d) : P.valuation (P.index k) = k := P.index.left_inv k
@[simp] theorem index_valuation (g : P.Index) : P.index (P.valuation g) = g := P.index.right_inv g
@[simp] theorem index_zero : P.index 0 = 1 := Subtype.ext P.unit_zero
@[simp] theorem index_add (k l : Frequency d) : P.index (k+l) = P.index k * P.index l := Subtype.ext (P.unit_add _ _)
@[simp] theorem index_neg (k : Frequency d) : P.index (-k) = (P.index k)⁻¹ := Subtype.ext (P.unit_neg _)
@[simp] theorem valuation_one : P.valuation 1 = 0 := by rw [←P.index_zero,P.valuation_index]
@[simp] theorem valuation_inv (g : P.Index) : P.valuation (g⁻¹) = -P.valuation g := by
  obtain ⟨k,rfl⟩ := P.index.surjective g
  rw [←P.index_neg,P.valuation_index,P.valuation_index]
@[simp] theorem valuation_mul (g h : P.Index) : P.valuation (g*h) = P.valuation g + P.valuation h := by
  obtain ⟨k,rfl⟩ := P.index.surjective g
  obtain ⟨l,rfl⟩ := P.index.surjective h
  rw [←P.index_add,P.valuation_index,P.valuation_index,P.valuation_index]

end Primes
end

noncomputable section
open scoped BigOperators Topology
open Filter
namespace Primes
variable {d : ℕ} (P : Primes d)

abbrev Arithmetic := P.Index → Fin d → ℂ

def toArithmetic (v : Coefficients d) (g : P.Index) := v (P.valuation g)
def toLattice (b : P.Arithmetic) (k : Frequency d) := b (P.index k)

@[simp] theorem toLattice_toArithmetic (v : Coefficients d) : P.toLattice (P.toArithmetic v) = v := by
  funext k i
  simp [toLattice,toArithmetic]
@[simp] theorem toArithmetic_toLattice (v : P.Arithmetic) : P.toArithmetic (P.toLattice v) = v := by
  funext g i
  simp [toLattice,toArithmetic]

def reindex : Coefficients d ≃ₗ[ℝ] P.Arithmetic where
  toFun := P.toArithmetic
  invFun := P.toLattice
  left_inv := P.toLattice_toArithmetic
  right_inv := P.toArithmetic_toLattice
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def weight (m : ℕ) (k : Frequency d) : ℝ := (1+∑ j, |(k j : ℝ)|)^m
def moment (m : ℕ) (i : Fin d) (v : Coefficients d) : ℝ := ∑' k, weight m k * ‖v k i‖
def primeMoment (m : ℕ) (i : Fin d) (b : P.Arithmetic) : ℝ := ∑' g, weight m (P.valuation g) * ‖b g i‖

@[simp] theorem primeMoment_reindex (m : ℕ) (i : Fin d) (v : Coefficients d) :
    P.primeMoment m i (P.toArithmetic v) = moment m i v :=
  P.index.symm.tsum_eq (fun k => weight m k * ‖v k i‖)

def Constraint (v : Coefficients d) := (∀ m i, Summable (fun k => weight m k * ‖v k i‖)) ∧
  (∀ i, v 0 i = 0) ∧ (∀ k i, v (-k) i = star (v k i)) ∧ ∀ k, ∑ i, (k i : ℂ)*v k i = 0
def PrimeConstraint (b : P.Arithmetic) := (∀ m i, Summable (fun g => weight m (P.valuation g) * ‖b g i‖)) ∧
  (∀ i, b 1 i = 0) ∧ (∀ g i, b (g⁻¹) i = star (b g i)) ∧ ∀ g, ∑ i, (P.valuation g i : ℂ)*b g i = 0

@[simp] theorem reindex_constraint (v : Coefficients d) : P.PrimeConstraint (P.toArithmetic v) ↔ Constraint v := by
  constructor
  · rintro ⟨hm,hz,hr,hs⟩
    exact ⟨fun m i => (P.index.symm.summable_iff (f := fun k => weight m k * ‖v k i‖)).mp (hm m i),
      fun i => by simpa [toArithmetic] using hz i,fun k i => by simpa [toArithmetic] using hr (P.index k) i,
      fun k => by simpa [toArithmetic] using hs (P.index k)⟩
  · rintro ⟨hm,hz,hr,hs⟩
    exact ⟨fun m i => (P.index.symm.summable_iff (f := fun k => weight m k * ‖v k i‖)).mpr (hm m i),
      fun i => by simpa [toArithmetic] using hz i,fun g i => by simpa [toArithmetic] using hr (P.valuation g) i,
      fun g => hs (P.valuation g)⟩

def squaredRadius (k : Frequency d) : ℝ := ∑ j, (k j : ℝ)^2
def sobolevWeight (m : ℕ) (k : Frequency d) : ℝ := if k = 0 then 0 else (4*Real.pi^2*squaredRadius k)^m

def sobolev (m : ℕ) (v : Coefficients d) := ∑' k, sobolevWeight m k * ∑ i, ‖v k i‖ ^ 2
def primeSobolev (m : ℕ) (b : P.Arithmetic) := ∑' g, sobolevWeight m (P.valuation g) * ∑ i, ‖b g i‖ ^ 2

@[simp] theorem primeSobolev_reindex (m : ℕ) (v : Coefficients d) :
    P.primeSobolev m (P.toArithmetic v) = sobolev m v := P.index.symm.tsum_eq (fun k => sobolevWeight m k * ∑ i, ‖v k i‖^2)

def convolution (v : Coefficients d) (k : Frequency d) (i : Fin d) : ℂ :=
  ∑' l : Frequency d, (∑ j, v l j * ((k j-l j : ℤ) : ℂ)) * v (k-l) i

def primeConvolution (b : P.Arithmetic) (g : P.Index) (i : Fin d) : ℂ :=
  ∑' h : P.Index, (∑ j, b h j * (P.valuation (h⁻¹*g) j : ℂ)) * b (h⁻¹*g) i

@[simp] theorem convolution_reindex (v : Coefficients d) (k : Frequency d) (i : Fin d) :
    P.primeConvolution (P.toArithmetic v) (P.index k) i = convolution v k i := by
  unfold primeConvolution convolution
  rw [←P.index.tsum_eq]
  apply tsum_congr
  intro l
  simp [toArithmetic,sub_eq_neg_add]

theorem zero_convolution {v : Coefficients d} (hs : ∀ k, ∑ j, (k j : ℂ)*v k j = 0) (i : Fin d) :
    P.primeConvolution (P.toArithmetic v) 1 i = 0 := by
  rw [←P.index_zero,P.convolution_reindex]
  unfold convolution
  calc
    _ = ∑' _ : Frequency d, (0 : ℂ) := by
      apply tsum_congr
      intro l
      have hh : (∑ j, v l j * (((0 : Frequency d) j-l j : ℤ) : ℂ)) = 0 := by
        simpa [mul_comm,←Finset.sum_neg_distrib] using congrArg Neg.neg (hs l)
      rw [hh,zero_mul]
    _ = 0 := tsum_zero

end Primes
end

noncomputable section
open scoped ENNReal BigOperators Topology
open Filter MeasureTheory UnitAddTorus
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : ℕ}

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

def wave (c : Frequency d → ℂ) : C(Torus d,ℂ) := ∑' k, c k • mFourier k

private theorem wave_summable {c : Frequency d → ℂ} (h : Summable (fun k => ‖c k‖)) :
    Summable (fun k => c k • mFourier k) :=
  Summable.of_norm (by simpa only [norm_smul,mFourier_norm,mul_one] using h)

theorem wave_apply {c : Frequency d → ℂ} (hc : Summable (fun k => ‖c k‖)) (x : Torus d) :
    wave c x = ∑' k, mFourier k x * c k := by
  simpa [wave, mul_comm] using (ContinuousMap.evalCLM ℂ x).map_tsum (wave_summable hc)

theorem wave_real {c : Frequency d → ℂ} (hc : Summable (fun k => ‖c k‖))
    (hr : ∀ k, c (-k) = star (c k)) (x : Torus d) : ((wave c x).re : ℂ) = wave c x := by
  apply Complex.conj_eq_iff_re.mp
  rw [wave_apply hc,Complex.conj_tsum]
  calc
    _ = ∑' k : Frequency d, mFourier (-k) x * c (-k) := by
      apply tsum_congr
      intro k
      simp [mFourier_neg, hr]
    _ = _ := tsum_comp_neg (fun k : Frequency d => mFourier k x * c k)

def haarCoefficient (k : Frequency d) : C(Torus d,ℂ) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : Frequency d => ℂ) 2 k).comp
    (mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousMap.toLp 2 volume ℂ))

theorem haarCoefficient_eq (k : Frequency d) (f : C(Torus d,ℂ)) :
    haarCoefficient k f = mFourierCoeff f k :=
  (mFourierBasis_repr (f.toLp 2 volume ℂ) k).trans (mFourierCoeff_toLp f k)

theorem coefficient_wave {c : Frequency d → ℂ} (hc : Summable (fun k => ‖c k‖)) (k : Frequency d) :
    mFourierCoeff (wave c) k = c k := by
  classical
  rw [←haarCoefficient_eq]
  unfold wave
  rw [(haarCoefficient k).map_tsum (wave_summable hc)]
  have he (j : Frequency d) : (haarCoefficient k) (c j • mFourier j) = if j=k then c k else 0 := by
    rw [map_smul]
    have hb : haarCoefficient k (mFourier j) = (lp.single (E := fun _ : Frequency d => ℂ) 2 j 1) k := by
      change mFourierBasis.repr (mFourierLp 2 j) k = _
      rw [← coe_mFourierBasis,mFourierBasis.repr_self]
    rw [hb]
    by_cases h : j=k
    · subst k
      simp
    · simp [lp.single_apply,h]
  simp_rw [he]
  simp

/-- Fourier analysis at the zeroth order, with normalized Haar and no
unnormalized Euclidean coordinate volume involved. -/
theorem parseval_haar (a : C(Torus d,ℂ)) :
    HasSum (fun k : Frequency d => ‖mFourierCoeff a k‖^2) (∫ x, ‖a x‖^2) := by
  have h := hasSum_sq_mFourierCoeff (a.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [a.coeFn_toAEEqFun (μ := volume)] with x hx
  simp [hx]

end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

private theorem haar_product_eq_volume : Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) =
    (volume : Measure (Torus d)) := by
  have hc : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one,one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change _ = Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))
  rw [hc]

theorem coefficient_zero (v : Physical.Field d) (i : Fin d) :
    Physical.coeff v 0 i = ∫ x : Torus d, (v x i : ℂ) := by
  change (∫ x, mFourier (-(0 : Frequency d)) x • (v x i : ℂ) ∂Measure.pi
    (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _
  rw [haar_product_eq_volume]
  simp [mFourier_zero]

private theorem mean_component {v : Physical.Field d} (h : Continuous v) (i : Fin d) :
    (((∫ x, v x) i : ℝ) : ℂ) = Physical.coeff v 0 i := by
  have hint := h.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  rw [coefficient_zero]
  exact (L.integral_comp_comm hint).symm

private theorem physical_reality (v : Physical.Field d) (k : Frequency d) (i : Fin d) :
    Physical.coeff v (-k) i = star (Physical.coeff v k i) := by
  unfold Physical.coeff mFourierCoeff
  simp only [neg_neg,smul_eq_mul,Complex.star_def]
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [mFourier_neg]

theorem physical_constrained {v : Physical.Field d} (h : Periodic.Admissible v) :
    Primes.Constraint (Physical.coeff v) := by
  refine ⟨fun m i => LatticeMoments.physical_moment_summable v h m i,?_,
    fun k i => physical_reality v k i, DimensionInitial.physical_coeff_solenoidal v h⟩
  intro i
  rw [←mean_component (InitialEnergy.continuous_of_admissible h),h.2.2]
  simp

private theorem abs_summable {v : Coefficients d} (h : Primes.Constraint v) (i : Fin d) :
    Summable (fun k => ‖v k i‖) := by simpa [Primes.weight] using h.1 0 i

theorem reconstructed_coeff {b : Coefficients d} (h : Primes.Constraint b) :
    Physical.coeff (PhysicalFourierSynthesis.field b) = b := by
  funext k i
  have hs := abs_summable h i
  have period (x : Torus d) : PhysicalFourierSynthesis.scalar (fun l => b l i) x = wave (fun l => b l i) x :=
    (wave_apply hs x).symm
  have he : (fun x : Torus d => ((PhysicalFourierSynthesis.field b x i : ℝ) : ℂ)) = wave (fun k => b k i) := by
    funext x
    change ((PhysicalFourierSynthesis.scalar _ x).re : ℂ) = _
    rw [period]
    exact wave_real hs (fun l => h.2.2.1 l i) x
  change mFourierCoeff (fun x : Torus d => ((PhysicalFourierSynthesis.field b x i : ℝ) : ℂ)) k = _
  rw [he,coefficient_wave hs]

theorem reconstructed_admissible {b : Coefficients d} (h : Primes.Constraint b) :
    Periodic.Admissible (PhysicalFourierSynthesis.field b) := by
  have hm (i : Fin d) (m : ℕ) := h.1 m i
  refine ⟨PhysicalFourierSynthesis.field_contDiff b hm,
    PhysicalFourierSynthesis.divergence_field b hm h.2.2.2,?_⟩
  have cont : Continuous (PhysicalFourierSynthesis.field b) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    apply continuous_pi
    intro i
    have e : (fun x : Torus d => PhysicalFourierSynthesis.field b x i) =
        (fun x => (wave (fun l => b l i) x).re) := by
      funext x
      exact congrArg Complex.re (wave_apply (abs_summable h i) x).symm
    change Continuous (fun x : Torus d => PhysicalFourierSynthesis.field b x i)
    rw [e]
    exact Complex.continuous_re.comp (wave _).continuous
  ext i
  have hh := mean_component cont i
  rw [reconstructed_coeff h,h.2.1] at hh
  change (∫ x, PhysicalFourierSynthesis.field b x) i = (0 : ℝ)
  exact Complex.ofReal_eq_zero.mp hh

/-- On every finite unit torus the forward map is the normalized Haar
coefficient and the inverse is the actual smooth real Fourier series. -/
def physicalEquiv {d : ℕ} (P : Primes d) :
    {u : Physical.Field d // Periodic.Admissible u} ≃ {b : P.Arithmetic // P.PrimeConstraint b} where
  toFun u := ⟨P.toArithmetic (Physical.coeff u.1),(P.reindex_constraint _).mpr (physical_constrained u.2)⟩
  invFun b := ⟨PhysicalFourierSynthesis.field (P.toLattice b.1),
    reconstructed_admissible ((P.reindex_constraint _).mp (by simpa using b.2))⟩
  left_inv u := by apply Subtype.ext; simp [PhysicalFourierSynthesis.field_coeff u.1 u.2]
  right_inv b := by
    apply Subtype.ext
    have h := (P.reindex_constraint (P.toLattice b.1)).mp (by simpa using b.2)
    simp [reconstructed_coeff h]

end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

private theorem weight_nonnegative {d : ℕ} (m : ℕ) (k : Frequency d) : 0 ≤ Primes.weight m k := by
  unfold Primes.weight
  positivity

def latticeSpace (d : ℕ) : Submodule ℝ (Coefficients d) where
  carrier := {b | Primes.Constraint b}
  zero_mem' := by simp [Primes.Constraint]
  add_mem' := by
    rintro a b ⟨ha,hza,hra,hsa⟩ ⟨hb,hzb,hrb,hsb⟩
    refine ⟨?_,fun i => by simp [hza i,hzb i],fun j i => by simp [hra j i,hrb j i],?_⟩
    · intro m i
      apply Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonnegative _ _) (norm_nonneg _)) _ ((ha m i).add (hb m i))
      intro k
      simp only [Pi.add_apply, ←mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonnegative _ _)
    · intro k
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hsa k,hsb k,add_zero]
  smul_mem' := by
    rintro c a ⟨ha,hza,hra,hsa⟩
    refine ⟨?_,fun i => by simp [hza i],fun j i => by simp [hra j i,Complex.real_smul],?_⟩
    · intro m i
      simpa only [Pi.smul_apply,norm_smul,mul_left_comm] using (ha m i).mul_left ‖c‖
    · intro k
      simp only [Pi.smul_apply,Complex.real_smul,mul_left_comm (↑(k _):ℂ),
        ←Finset.mul_sum,hsa k,mul_zero]

def constrainedSpace (P : Primes d) : Submodule ℝ P.Arithmetic :=
  (latticeSpace d).comap P.reindex.symm.toLinearMap

theorem mem_constrainedSpace (P : Primes d) {b : P.Arithmetic} :
    b ∈ constrainedSpace P ↔ P.PrimeConstraint b := by
  change Primes.Constraint (P.toLattice b) ↔ _
  rw [←P.reindex_constraint,P.toArithmetic_toLattice]

private theorem field_add {a b : Coefficients d} (ha : Primes.Constraint a) (hb : Primes.Constraint b) :
    PhysicalFourierSynthesis.field (a+b) = PhysicalFourierSynthesis.field a + PhysicalFourierSynthesis.field b := by
  funext x
  ext i
  have sm (v : Coefficients d) (hv : Primes.Constraint v) : Summable (fun k : Frequency d => mFourier k x * v k i) := by
    apply Summable.of_norm_bounded (show Summable (fun k : Frequency d => ‖v k i‖) by simpa [Primes.weight] using hv.1 0 i)
    intro k
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ((mFourier k).norm_coe_le_norm x) (norm_nonneg _)).trans (by simp [mFourier_norm])
  change (∑' k : Frequency d, mFourier k x * (a k i+b k i)).re =
    (∑' k : Frequency d, mFourier k x * a k i).re + (∑' k : Frequency d, mFourier k x * b k i).re
  simp only [mul_add,(sm a ha).tsum_add (sm b hb),Complex.add_re]

private theorem field_smul (c : ℝ) (v : Coefficients d) :
    PhysicalFourierSynthesis.field (c • v) = c • PhysicalFourierSynthesis.field v := by
  funext x
  ext i
  change (∑' k : Frequency d, mFourier k x * ((c:ℂ)*v k i)).re = c*(∑' k : Frequency d, mFourier k x * v k i).re
  simp [mul_left_comm _ (c:ℂ),tsum_mul_left,Complex.mul_re]

def physicalSpace (d : ℕ) : Submodule ℝ (Physical.Field d) where
  carrier := {v | Periodic.Admissible v}
  zero_mem' := by
    have H := reconstructed_admissible (show Primes.Constraint (0 : Coefficients d) from (latticeSpace d).zero_mem)
    have hz : PhysicalFourierSynthesis.field (0 : Coefficients d) = 0 := by
      simpa using field_smul (0 : ℝ) (0 : Coefficients d)
    rwa [hz] at H
  add_mem' := by
    intro u v hu hv
    have a := physical_constrained hu
    have b := physical_constrained hv
    have c := reconstructed_admissible (show Primes.Constraint (Physical.coeff u + Physical.coeff v) from
      (latticeSpace d).add_mem a b)
    simpa [field_add a b,PhysicalFourierSynthesis.field_coeff u hu,PhysicalFourierSynthesis.field_coeff v hv] using c
  smul_mem' := by
    intro c u hu
    have v := reconstructed_admissible (show Primes.Constraint (c • Physical.coeff u) from
      (latticeSpace d).smul_mem c (physical_constrained hu))
    simpa [field_smul,PhysicalFourierSynthesis.field_coeff u hu] using v

def fourierLinearEquiv (P : Primes d) : physicalSpace d ≃ₗ[ℝ] constrainedSpace P :=
  LinearEquiv.symm {
    toFun b := ⟨PhysicalFourierSynthesis.field (P.toLattice b.val),reconstructed_admissible b.property⟩
    invFun u := ⟨P.toArithmetic (Physical.coeff u.val),by
      change Primes.Constraint (P.toLattice (P.toArithmetic (Physical.coeff u.val)))
      rw [P.toLattice_toArithmetic]
      exact physical_constrained u.property⟩
    left_inv := fun b => Subtype.ext (by
      simp [reconstructed_coeff (show Primes.Constraint (P.toLattice b.val) from b.property)])
    right_inv := fun u => Subtype.ext (by simp [PhysicalFourierSynthesis.field_coeff u.val u.property])
    map_add' := fun a b => Subtype.ext (field_add a.property b.property)
    map_smul' := fun c a => Subtype.ext (field_smul c (P.toLattice a.val)) }

end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

private theorem monomial_shift (k p : Frequency d) (G : C(Torus d,ℂ)) :
    mFourierCoeff (mFourier p * G : C(Torus d,ℂ)) k = mFourierCoeff G (k-p) := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards with x
  change mFourier (-k) x * (mFourier p x * G x) = mFourier (-(k-p)) x * G x
  rw [←mul_assoc,←mFourier_add,neg_sub]
  congr 2
  abel

theorem product_coefficient {c : Frequency d → ℂ} (hc : Summable (fun k => ‖c k‖))
    (G : C(Torus d,ℂ)) (k : Frequency d) :
    mFourierCoeff (wave c * G : C(Torus d,ℂ)) k = ∑' p, c p * mFourierCoeff G (k-p) := by
  let L : C(Torus d,ℂ) →L[ℂ] ℂ := (haarCoefficient k).comp ((ContinuousLinearMap.mul ℂ _).flip G)
  have hs : Summable (fun p => c p • mFourier p) := Summable.of_norm
    (by simpa only [norm_smul,mFourier_norm,mul_one] using hc)
  calc
    _ = L (wave c) := (haarCoefficient_eq k _).symm
    _ = ∑' p, L (c p • mFourier p) := L.map_tsum hs
    _ = _ := by
      apply tsum_congr
      intro p
      rw [map_smul]
      change c p * haarCoefficient k (mFourier p * G) = _
      rw [haarCoefficient_eq,monomial_shift]

def componentMap {u : Physical.Field d} (hu : Periodic.Admissible u) (j : Fin d) : C(Torus d,ℂ) :=
  ⟨fun x => (u x j : ℂ), Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp
    (InitialEnergy.continuous_of_admissible hu))⟩

private theorem absCoeff {u : Physical.Field d} (hu : Periodic.Admissible u) (i : Fin d) :
    Summable (fun k => ‖Physical.coeff u k i‖) := by
  simpa [Primes.weight] using (physical_constrained hu).1 0 i

theorem componentWave {u : Physical.Field d} (hu : Periodic.Admissible u) (j : Fin d) :
    wave (fun k => Physical.coeff u k j) = componentMap hu j := by
  ext x
  exact (wave_apply (absCoeff hu j) x).trans (PhysicalFourierSynthesis.scalar_coeff u hu j x)

def partialMap {u : Physical.Field d} (_hu : Periodic.Admissible u) (j i : Fin d) : C(Torus d,ℂ) :=
  wave (fun k => PhysicalFourierSynthesis.derivativeSymbol j k * Physical.coeff u k i)

private theorem absPartial {u : Physical.Field d} (hu : Periodic.Admissible u) (j i : Fin d) :
    Summable (fun k => ‖PhysicalFourierSynthesis.derivativeSymbol j k * Physical.coeff u k i‖) := by
  simpa [LatticeMoments.wienerWeight] using PhysicalFourierSynthesis.derivative_moments
    (fun k => Physical.coeff u k i) (fun m => LatticeMoments.physical_moment_summable u hu m i) j 0

theorem partialMap_eq {u : Physical.Field d} (hu : Periodic.Admissible u) (j i : Fin d) (x : Torus d) :
    partialMap hu j i x = (Periodic.coordinateDerivative (fun a => u a i) j x : ℂ) := by
  have H := PhysicalFourierSynthesis.coordinateDerivative_scalar (fun k => Physical.coeff u k i)
    (fun m => LatticeMoments.physical_moment_summable u hu m i) j x
  simp_rw [PhysicalFourierSynthesis.scalar_coeff u hu i,Complex.ofReal_re] at H
  rw [H]
  have hr (k : Frequency d) :
      PhysicalFourierSynthesis.derivativeSymbol j (-k) * Physical.coeff u (-k) i =
        star (PhysicalFourierSynthesis.derivativeSymbol j k * Physical.coeff u k i) := by
    rw [(physical_constrained hu).2.2.1]
    simp [PhysicalFourierSynthesis.derivativeSymbol]
  have h := wave_real (absPartial hu j i) hr x
  unfold PhysicalFourierSynthesis.scalar
  rw [←wave_apply (absPartial hu j i) x]
  exact h.symm

def physicalConvection {u : Physical.Field d} (hu : Periodic.Admissible u) (i : Fin d) : C(Torus d,ℂ) :=
  ∑ j : Fin d, componentMap hu j * partialMap hu j i

theorem convection_eq {u : Physical.Field d} (hu : Periodic.Admissible u) (i : Fin d) (x : Torus d) :
    physicalConvection hu i x = ((∑ j, u x j * Periodic.coordinateDerivative (fun a => u a i) j x : ℝ) : ℂ) := by
  simp [physicalConvection,ContinuousMap.sum_apply,componentMap,partialMap_eq]

/-- The arithmetic convolution of the reindexed Haar coefficients is the
actual physical convection coefficient, with the angular frequency taken
from the differentiated factor. -/
theorem prime_transport (P : Primes d) {u : Physical.Field d} (hu : Periodic.Admissible u)
    (k : Frequency d) (i : Fin d) :
    mFourierCoeff (physicalConvection hu i) k =
      (2*(Real.pi : ℂ)*Complex.I)*P.primeConvolution (P.toArithmetic (Physical.coeff u)) (P.index k) i := by
  let c := Physical.coeff u
  let S := @PhysicalFourierSynthesis.derivativeSymbol d
  have he (j : Fin d) : haarCoefficient k (componentMap hu j * partialMap hu j i) =
      ∑' l : Frequency d, c l j * (S j (k-l) * c (k-l) i) := by
    rw [haarCoefficient_eq,←componentWave,product_coefficient (absCoeff hu j)]
    apply tsum_congr
    intro l
    rw [show mFourierCoeff (partialMap hu j i) (k-l) =
      PhysicalFourierSynthesis.derivativeSymbol j (k-l) * c (k-l) i from coefficient_wave (absPartial hu j i) _]
  have summableTerm (j : Fin d) : Summable (fun l : Frequency d => c l j * (S j (k-l) * c (k-l) i)) := by
    let B := ∑' r : Frequency d, ‖S j r * c r i‖
    apply Summable.of_norm_bounded ((absCoeff hu j).mul_right B)
    intro l
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((absPartial hu j i).le_tsum (k-l) (fun r _ => norm_nonneg _)) (norm_nonneg _)
  rw [←haarCoefficient_eq,physicalConvection,map_sum,P.convolution_reindex]
  simp only [he]
  rw [←Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => summableTerm j)]
  unfold Primes.convolution
  rw [←tsum_mul_left]
  apply tsum_congr
  intro l
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [S,PhysicalFourierSynthesis.derivativeSymbol,c]
  ring


end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

def jets (v : Torus d → ℝ) : List (Fin d) → Torus d → ℝ
  | [] => v
  | j :: w => fun x => Periodic.coordinateDerivative (jets v w) j x

def multiplier (w : List (Fin d)) (k : Frequency d) : ℂ :=
  (w.map (fun j => PhysicalFourierSynthesis.derivativeSymbol j k)).prod

def derived (w : List (Fin d)) (b : Frequency d → ℂ) (k : Frequency d) := multiplier w k * b k

private theorem derived_moments (w : List (Fin d)) {b : Frequency d → ℂ}
    (h : ∀ m, Summable (fun k => Primes.weight m k * ‖b k‖)) :
    ∀ m, Summable (fun k => Primes.weight m k * ‖derived w b k‖) := by
  induction w with
  | nil => simpa [derived,multiplier] using h
  | cons j w ih =>
    intro m
    simpa [derived,multiplier,mul_assoc,Primes.weight,LatticeMoments.wienerWeight] using PhysicalFourierSynthesis.derivative_moments
      (derived w b) ih j m

theorem derived_summable (w : List (Fin d)) {b : Frequency d → ℂ}
    (h : ∀ m, Summable (fun k => Primes.weight m k * ‖b k‖)) :
    Summable (fun k => ‖derived w b k‖) := by
  simpa [Primes.weight] using derived_moments w h 0

private theorem derived_reality (w : List (Fin d)) {b : Frequency d → ℂ} (h : ∀ k, b (-k)=star (b k)) :
    ∀ k, derived w b (-k) = star (derived w b k) := by
  induction w with
  | nil => simpa [derived,multiplier] using h
  | cons j w ih =>
    intro k
    simp only [derived,multiplier,List.map_cons,List.prod_cons,mul_assoc] at ih ⊢
    rw [ih k,star_mul]
    simp [PhysicalFourierSynthesis.derivativeSymbol,mul_comm]

def jetMap (v : physicalSpace d) (w : List (Fin d)) (i : Fin d) : C(Torus d,ℂ) :=
  wave (derived w (fun k => Physical.coeff v.val k i))

theorem jetMap_eq (v : physicalSpace d) (w : List (Fin d)) (i : Fin d) (x : Torus d) :
    jetMap v w i x = (jets (fun a => v.val a i) w x : ℂ) := by
  let c (k : Frequency d) := Physical.coeff v.val k i
  have hc := physical_constrained v.property
  have mom (m : ℕ) := hc.1 m i
  have eqWave (w : List (Fin d)) (a : Torus d) :
      wave (derived w c) a = PhysicalFourierSynthesis.scalar (derived w c) a :=
    wave_apply (derived_summable w mom) a
  have re (w : List (Fin d)) (a : Torus d) := wave_real (derived_summable w mom)
    (derived_reality w (fun k => hc.2.2.1 k i)) a
  induction w generalizing x with
  | nil =>
    have h0 : derived ([] : List (Fin d)) c = c := by funext l; simp [derived,multiplier]
    change wave (derived [] c) x = _
    rw [h0]
    exact congrArg (fun F : C(Torus d,ℂ) => F x) (componentWave v.property i)
  | cons j w ih =>
    have he : (fun a => (PhysicalFourierSynthesis.scalar (derived w c) a).re) = jets (fun a => v.val a i) w := by
      funext a
      rw [←eqWave]
      exact congrArg Complex.re (ih a)
    have h := PhysicalFourierSynthesis.coordinateDerivative_scalar (derived w c) (derived_moments w mom) j x
    rw [he] at h
    change wave (derived (j::w) c) x = (Periodic.coordinateDerivative _ j x : ℂ)
    rw [h]
    have hval : derived (j::w) c = (fun k => PhysicalFourierSynthesis.derivativeSymbol j k * derived w c k) := by
      funext k
      simp [derived,multiplier,mul_assoc]
    rw [←hval,←eqWave]
    exact (re (j::w) x).symm

theorem coefficient_jetMap (v : physicalSpace d) (w : List (Fin d)) (i : Fin d) (k : Frequency d) :
    mFourierCoeff (jetMap v w i) k = multiplier w k * Physical.coeff v.val k i :=
  coefficient_wave (derived_summable w (fun m => (physical_constrained v.property).1 m i)) k

private theorem multiplier_norm (w : List (Fin d)) (k : Frequency d) :
    ‖multiplier w k‖ ≤ (2*Real.pi)^w.length * Primes.weight w.length k := by
  let R := 1 + ∑ j : Fin d, |(k j : ℝ)|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  induction w with
  | nil => simp [multiplier,Primes.weight]
  | cons j w ih =>
    have hj : |(k j : ℝ)| ≤ R := by
      dsimp [R]
      linarith [Finset.single_le_sum (fun (i : Fin d) _ => abs_nonneg (k i : ℝ)) (Finset.mem_univ j)]
    have hsym : ‖PhysicalFourierSynthesis.derivativeSymbol j k‖ ≤ (2*Real.pi)*R := by
      simp only [PhysicalFourierSynthesis.derivativeSymbol,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos Real.pi_pos,Complex.norm_I,mul_one,Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left hj (by positivity)
    simp only [multiplier,List.map_cons,List.prod_cons,norm_mul] at *
    refine (mul_le_mul hsym ih (norm_nonneg _) (by positivity)).trans_eq ?_
    change (2*Real.pi*R) * ((2*Real.pi)^w.length * R^w.length) =
      (2*Real.pi)^(w.length+1) * R^(w.length+1)
    ring

theorem jet_norm_le_moment (v : physicalSpace d) (w : List (Fin d)) (i : Fin d) :
    ‖jetMap v w i‖ ≤ (2*Real.pi)^w.length * Primes.moment w.length i (Physical.coeff v.val) := by
  have mom := (physical_constrained v.property).1
  let c (k : Frequency d) := Physical.coeff v.val k i
  have h := derived_summable w (fun m => mom m i)
  have hc : Summable (fun k : Frequency d => ‖derived w c k • mFourier k‖) := by
    simpa only [norm_smul,mFourier_norm,mul_one] using h
  apply (norm_tsum_le_tsum_norm hc).trans
  unfold Primes.moment
  rw [←tsum_mul_left]
  apply hc.tsum_le_tsum _ ((mom w.length i).mul_left ((2*Real.pi)^w.length))
  intro k
  simp only [norm_smul,mFourier_norm,mul_one,derived,norm_mul]
  simpa [c,mul_assoc] using mul_le_mul_of_nonneg_right (multiplier_norm w k) (norm_nonneg (c k))

end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

theorem haarCoefficient_bound (F : C(Torus d,ℂ)) (k : Frequency d) :
    ‖mFourierCoeff F k‖ ≤ ‖F‖ := by
  let μ : Measure (Torus d) := Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  change ‖∫ x, mFourier (-k) x • F x ∂μ‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  have hc : Continuous (fun x => ‖mFourier (-k) x • F x‖) := ((mFourier (-k)).continuous.smul F.continuous).norm
  calc
    _ ≤ ∫ _ : Torus d, ‖F‖ ∂μ := by
      apply integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _)
      intro x
      change ‖mFourier (-k) x • F x‖ ≤ ‖F‖
      rw [norm_smul]
      have h := (mFourier (-k)).norm_coe_le_norm x
      rw [mFourier_norm] at h
      simpa only [one_mul] using mul_le_mul h (F.norm_coe_le_norm x) (norm_nonneg _) zero_le_one
    _ = _ := by simp

/-- Finite physical jet budget, using the sup norms of actual coordinate
derivatives of orders at most n+length(w). -/
def jetBudget (v : physicalSpace d) (i : Fin d) : ℕ → List (Fin d) → ℝ
  | 0,w => ‖jetMap v w i‖
  | n+1,w => jetBudget v i n w + ∑ j : Fin d, jetBudget v i n (j::w)

theorem norm_symbol (j : Fin d) (k : Frequency d) :
    ‖PhysicalFourierSynthesis.derivativeSymbol j k‖ = 2*Real.pi*|(k j : ℝ)| := by
  simp [PhysicalFourierSynthesis.derivativeSymbol,norm_mul,Complex.norm_intCast,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

theorem weight_coefficient_le_jets (v : physicalSpace d) (i : Fin d) (n : ℕ) (w : List (Fin d)) (k : Frequency d) :
    Primes.weight n k * ‖multiplier w k * Physical.coeff v.val k i‖ ≤ jetBudget v i n w := by
  induction n generalizing w with
  | zero =>
    simpa [Primes.weight,jetBudget,coefficient_jetMap] using haarCoefficient_bound (jetMap v w i) k
  | succ n ih =>
    let C := ‖multiplier w k * Physical.coeff v.val k i‖
    have hn : 0 ≤ Primes.weight n k := by unfold Primes.weight; positivity
    have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    have hterm (j : Fin d) : Primes.weight n k * (|(k j : ℝ)| * C) ≤ jetBudget v i n (j::w) := by
      apply le_trans _ (ih (j::w))
      apply mul_le_mul_of_nonneg_left _ hn
      have hval : multiplier (j::w) k * Physical.coeff v.val k i =
          PhysicalFourierSynthesis.derivativeSymbol j k * (multiplier w k * Physical.coeff v.val k i) := by
        simp [multiplier,mul_assoc]
      rw [hval,norm_mul,norm_symbol]
      change |(k j : ℝ)| * C ≤ (2*Real.pi*|(k j : ℝ)|)*C
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (abs_nonneg (k j : ℝ))
    have h := add_le_add (ih w) (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j))
    change _ ≤ jetBudget v i n w + ∑ j : Fin d, jetBudget v i n (j::w)
    refine le_trans (le_of_eq ?_) h
    change (1+∑ j, |(k j : ℝ)|)^(n+1)*C =
      Primes.weight n k * C + ∑ j, Primes.weight n k * (|(k j : ℝ)| * C)
    simp only [Primes.weight,pow_succ,←Finset.mul_sum,←Finset.sum_mul]
    ring

theorem inverse_weight_summable (d : ℕ) : Summable (fun k : Frequency d => (Primes.weight (d+1) k)⁻¹) := by
  let w := fun k : Frequency d => Primes.weight (d+1) k
  have hw (k : Frequency d) : 1 ≤ w k := by
    change 1 ≤ (1+∑ j : Fin d, |(k j : ℝ)|)^(d+1)
    apply one_le_pow₀
    linarith [Finset.sum_nonneg (fun (j : Fin d) (_ : j ∈ Finset.univ) => abs_nonneg (k j : ℝ))]
  let b := fun k : Frequency d => (((w k)⁻¹ : ℝ) : ℂ)
  have he (k : Frequency d) : ‖b k‖ = (w k)⁻¹ := by
    change ‖(((w k)⁻¹ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hw k)))]
  have sum := LatticeMoments.moment_summable_of_power_bound b 0 ((d : ℝ)+1) (by
    intro k
    simp only [Nat.zero_add,he]
    have hcoord (j : Fin d) : |(k j : ℝ)|^(d+1) ≤ w k := by
      apply pow_le_pow_left₀ (abs_nonneg _) _ _
      have hj : |(k j : ℝ)| ≤ ∑ i : Fin d, |(k i : ℝ)| := Finset.single_le_sum (fun i _ => abs_nonneg (k i : ℝ)) (Finset.mem_univ j)
      linarith
    have htot : (∑ j : Fin d, |(k j : ℝ)|^(d+1)) ≤ (d : ℝ) * w k := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcoord j)
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (zero_lt_one.trans_le (hw k))).mpr
    linarith [hw k])
  simpa only [he,LatticeMoments.wienerWeight,pow_zero,one_mul,w] using sum

def inverseWeightMass (d : ℕ) := ∑' k : Frequency d, (Primes.weight (d+1) k)⁻¹

theorem moment_le_jetBudget (v : physicalSpace d) (i : Fin d) (m : ℕ) :
    Primes.moment m i (Physical.coeff v.val) ≤ jetBudget v i (m+(d+1)) [] * inverseWeightMass d := by
  let B := jetBudget v i (m+(d+1)) []
  unfold Primes.moment inverseWeightMass
  rw [←tsum_mul_left]
  apply ((physical_constrained v.property).1 m i).tsum_le_tsum _ ((inverse_weight_summable d).mul_left B)
  intro k
  have h := weight_coefficient_le_jets v i (m+(d+1)) [] k
  simp only [multiplier,List.map_nil,List.prod_nil,one_mul] at h
  have hp : 0 < Primes.weight (d+1) k := by unfold Primes.weight; positivity
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  simpa [Primes.weight,pow_add,mul_assoc,mul_left_comm,mul_comm] using h

end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev haarVolume (d : ℕ) : Measure (Torus d) := volume

def physicalEnergyLevel (v : physicalSpace d) (i : Fin d) : ℕ → List (Fin d) → ℝ
  | 0,w => ∫ x, ‖jetMap v w i x‖^2 ∂haarVolume d
  | r+1,w => ∑ j : Fin d, physicalEnergyLevel v i r (j::w)

def physicalSobolevEnergy (v : physicalSpace d) (r : ℕ) := ∑ i : Fin d, physicalEnergyLevel v i r []

private theorem symbol_sum (k : Frequency d) :
    (∑ j, ‖PhysicalFourierSynthesis.derivativeSymbol j k‖ ^ 2) = 4*Real.pi^2*Primes.squaredRadius k := by
  unfold Primes.squaredRadius
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : ‖PhysicalFourierSynthesis.derivativeSymbol j k‖ = 2*Real.pi*|(k j : ℝ)| := by
    simp [PhysicalFourierSynthesis.derivativeSymbol,Complex.norm_intCast,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [hs,mul_pow,sq_abs]
  ring

theorem physicalEnergyLevel_hasSum (v : physicalSpace d) (i : Fin d) (r : ℕ) (w : List (Fin d)) :
    HasSum (fun k : Frequency d => (4*Real.pi^2*Primes.squaredRadius k)^r *
      ‖multiplier w k * Physical.coeff v.val k i‖^2) (physicalEnergyLevel v i r w) := by
  induction r generalizing w with
  | zero =>
    simpa only [physicalEnergyLevel,pow_zero,one_mul,coefficient_jetMap] using parseval_haar (jetMap v w i)
  | succ r ih =>
    have H := hasSum_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => ih (j::w))
    refine H.congr_fun ?_
    intro k
    let R := 4*Real.pi^2*Primes.squaredRadius k
    let B := ‖multiplier w k * Physical.coeff v.val k i‖^2
    have he (j : Fin d) : ‖multiplier (j::w) k * Physical.coeff v.val k i‖^2 =
        ‖PhysicalFourierSynthesis.derivativeSymbol j k‖^2 * B := by
      change ‖(PhysicalFourierSynthesis.derivativeSymbol j k * multiplier w k) * _‖ ^ 2 = _
      rw [mul_assoc,norm_mul,mul_pow]
    change R^(r+1)*B = ∑ j : Fin d, R^r * ‖multiplier (j::w) k * Physical.coeff v.val k i‖^2
    simp only [he,←Finset.mul_sum,←Finset.sum_mul,symbol_sum]
    change R^(r+1)*B = R^r*(R*B)
    ring

theorem physical_sobolev_prime (P : Primes d) (v : physicalSpace d) (r : ℕ) :
    physicalSobolevEnergy v r = P.primeSobolev r (P.toArithmetic (Physical.coeff v.val)) := by
  rw [P.primeSobolev_reindex]
  unfold physicalSobolevEnergy Primes.sobolev
  have H := hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => physicalEnergyLevel_hasSum v i r [])
  symm
  apply HasSum.tsum_eq
  refine H.congr_fun ?_
  intro k
  by_cases hk : k=0
  · subst k
    simp [Primes.sobolevWeight,(physical_constrained v.property).2.1,multiplier]
  · simp [Primes.sobolevWeight,hk,multiplier,Finset.mul_sum]

end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

def lapMap (v : physicalSpace d) (i : Fin d) : C(Torus d,ℂ) := ∑ j : Fin d, jetMap v [j,j] i

theorem lapMap_eq (v : physicalSpace d) (i : Fin d) (x : Torus d) :
    lapMap v i x = ((∑ j, Periodic.coordinateDerivative
      (fun y => Periodic.coordinateDerivative (fun z => v.val z i) j y) j x : ℝ) : ℂ) := by
  simp [lapMap,ContinuousMap.sum_apply,jetMap_eq,jets]

private theorem lap_coeff (v : physicalSpace d) (i : Fin d) (k : Frequency d) :
    haarCoefficient k (lapMap v i) = -(4*(Real.pi : ℂ)^2*(Primes.squaredRadius k : ℂ)) * Physical.coeff v.val k i := by
  rw [lapMap,map_sum]
  simp only [haarCoefficient_eq,coefficient_jetMap,←Finset.sum_mul]
  congr 1
  unfold Primes.squaredRadius
  push_cast
  rw [Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [multiplier,PhysicalFourierSynthesis.derivativeSymbol]
  ring_nf
  simp

private theorem lattice_sq_sum (k : Frequency d) :
    (latticeSq k : ℂ) = ∑ j, (k j : ℂ)^2 := by simp [latticeSq]

private theorem lattice_sq_ne_zero {k : Frequency d} (h : k ≠ 0) : (latticeSq k : ℂ) ≠ 0 := by
  have hex : ∃ j, k j ≠ 0 := by
    by_contra! he
    exact h (funext he)
  obtain ⟨j,hj⟩ := hex
  have hp : 0 < (k j)^2 := sq_pos_of_ne_zero hj
  have hx : 0 < latticeSq k := hp.trans_le (Finset.single_le_sum (fun (l : Fin d) _ => sq_nonneg (k l)) (Finset.mem_univ j))
  exact_mod_cast hx.ne'

/-- The derivative prescribed here is the ordinary derivative of a smooth path
in the real field space, evaluated in each uniform component norm. -/
def UniformDerivative (u : ℝ → physicalSpace d) (du : physicalSpace d) (t : ℝ) :=
  ∀ i, HasDerivWithinAt (fun s => componentMap (u s).property i) (componentMap du.property i) (Set.Ici 0) t

theorem coeff_derivative {u : ℝ → physicalSpace d} {du : physicalSpace d} {t : ℝ}
    (h : UniformDerivative u du t) (k : Frequency d) (i : Fin d) :
    HasDerivWithinAt (fun s => Physical.coeff (u s).val k i) (Physical.coeff du.val k i) (Set.Ici 0) t := by
  let L : C(Torus d,ℂ) →L[ℝ] ℂ := (haarCoefficient k).restrictScalars ℝ
  have he (v : physicalSpace d) : L (componentMap v.property i) = Physical.coeff v.val k i := haarCoefficient_eq _ _
  simpa only [Function.comp_def,he] using L.hasFDerivAt.comp_hasDerivWithinAt t (h i)

private theorem component_derivative {u : ℝ → physicalSpace d} {du : physicalSpace d} {t : ℝ}
    (ht : 0 ≤ t) (h : UniformDerivative u du t) (x : Torus d) (i : Fin d) :
    derivWithin (fun s => (u s).val x i) (Set.Ici 0) t = du.val x i := by
  let L : C(Torus d,ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousMap.evalCLM ℝ x)
  have he (v : physicalSpace d) : L (componentMap v.property i) = v.val x i := rfl
  have H := L.hasFDerivAt.comp_hasDerivWithinAt t (h i)
  simpa only [Function.comp_def,he] using H.derivWithin (uniqueDiffOn_Ici _ _ ht)

theorem signed_prime_evolution (P : Primes d) (ν : ℝ) (u : ℝ → physicalSpace d) (du : physicalSpace d)
    (p : Periodic.Pressure d) (t : ℝ) (ht : 0 ≤ t) (hdt : UniformDerivative u du t)
    (hp : ContDiff ℝ ∞ (fun x : Fin d → ℝ => p t (fun j => (x j : UnitAddCircle))))
    (heq : Periodic.EquationAt ν (fun s => (u s).val) p t) (g : P.Index) (hg : g ≠ 1) (i : Fin d) :
    derivWithin (fun s => (fourierLinearEquiv P (u s)).val g i) (Set.Ici 0) t =
      -(4*(Real.pi : ℂ)^2*ν*(Primes.squaredRadius (P.valuation g) : ℂ)) * (fourierLinearEquiv P (u t)).val g i -
        (2*(Real.pi : ℂ)*Complex.I)*lerayMode (P.valuation g) (P.primeConvolution (fourierLinearEquiv P (u t)).val g) i := by
  let k := P.valuation g
  let a := u t
  let C := (2*(Real.pi : ℂ)*Complex.I)
  let A := -(4*(Real.pi : ℂ)^2*ν*(Primes.squaredRadius k : ℂ))
  let V := Physical.coeff a.val k
  let D := Physical.coeff du.val k
  let B := P.primeConvolution ((fourierLinearEquiv P) a).val g
  let Q := mFourierCoeff (fun x => (p t x : ℂ)) k
  have hk : k ≠ 0 := by
    intro hk
    apply hg
    rw [←P.index_valuation g,show P.valuation g = 0 from hk,P.index_zero]
  have ha : Periodic.Admissible a.val := a.property
  let gradient (j : Fin d) : C(Torus d,ℂ) :=
    (ν : ℂ) • lapMap a j - componentMap du.property j - physicalConvection ha j
  have hgval (j : Fin d) (x : Torus d) : gradient j x = (Periodic.coordinateDerivative (p t) j x : ℂ) := by
    have H := heq x j
    rw [component_derivative ht hdt x j] at H
    change (ν : ℂ) * lapMap a j x - (du.val x j : ℂ) - physicalConvection ha j x = _
    rw [lapMap_eq,convection_eq ha]
    exact_mod_cast (show ν * (∑ l, Periodic.coordinateDerivative (fun y => Periodic.coordinateDerivative
      (fun z => a.val z j) l y) l x) - du.val x j -
      ∑ l, a.val x l * Periodic.coordinateDerivative (fun y => a.val y j) l x =
      Periodic.coordinateDerivative (p t) j x by linarith)
  have mode (j : Fin d) : D j + C*B j + C*(k j : ℂ)*Q = A*V j := by
    have H := DimensionInitial.coefficient_coordinateDerivative (p t) hp j k
    rw [show (fun z => (Periodic.coordinateDerivative (p t) j z : ℂ)) =
         (fun z => gradient j z) from funext (fun z => (hgval j z).symm)] at H
    rw [←haarCoefficient_eq,show gradient j = (ν : ℂ) • lapMap a j - componentMap du.property j - physicalConvection ha j from rfl,map_sub,map_sub,map_smul,lap_coeff,
      haarCoefficient_eq,haarCoefficient_eq,prime_transport P ha] at H
    rw [show P.index k = g from P.index_valuation _] at H
    change (ν : ℂ) * (-(4 * (Real.pi : ℂ)^2 * (Primes.squaredRadius k : ℂ)) * V j) -
       D j - C*B j = _ at H
    dsimp [A,C,Q] at *
    push_cast at H
    linear_combination -H
  have Ds : ∑ j, (k j : ℂ)*D j = 0 := (physical_constrained du.property).2.2.2 k
  have Vs : ∑ j, (k j : ℂ)*V j = 0 := (physical_constrained a.property).2.2.2 k
  have dot : C*(∑ j, (k j : ℂ)*B j) + C*Q*(latticeSq k : ℂ) = 0 := by
    have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => congrArg ((k j : ℂ) * ·) (mode j))
    simp only [mul_add,Finset.sum_add_distrib,Ds,zero_add] at H
    have hc (j : Fin d) : (k j : ℂ)*(C*B j)=C*((k j : ℂ)*B j) := by ring
    have hq (j : Fin d) : (k j : ℂ)*(C*(k j : ℂ)*Q)=C*Q*(k j : ℂ)^2 := by ring
    have hv (j : Fin d) : (k j : ℂ)*(A*V j)=A*((k j : ℂ)*V j) := by ring
    simpa only [hc,hq,hv,←Finset.mul_sum,Vs,mul_zero,←lattice_sq_sum] using H
  change derivWithin (fun s => Physical.coeff (u s).val k i) (Set.Ici 0) t = A*V i-C*lerayMode k B i
  rw [(coeff_derivative hdt k i).derivWithin (uniqueDiffOn_Ici _ _ ht)]
  change D i = _
  rw [lerayMode,if_neg hk]
  field_simp [lattice_sq_ne_zero hk]
  linear_combination (latticeSq k : ℂ) * mode i - (k i : ℂ)*dot

end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

private theorem nonnegativeWeight (m : ℕ) (k : Frequency d) : 0 ≤ Primes.weight m k := by
  unfold Primes.weight
  positivity

def momentLevel (P : Primes d) (b : constrainedSpace P) (m : ℕ) (i : Fin d) : lp (fun _ : P.Index => ℂ) 1 :=
  ⟨fun g => Primes.weight m (P.valuation g) • b.val g i, memℓp_gen (by
    simp only [ENNReal.toReal_one,Real.rpow_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonnegativeWeight _ _)]
    exact ((mem_constrainedSpace P).mp b.property).1 m i)⟩

theorem momentLevel_sub (P : Primes d) (b c : constrainedSpace P) (m : ℕ) (i : Fin d) :
    momentLevel P (b-c) m i = momentLevel P b m i - momentLevel P c m i := by
  ext g
  change (Primes.weight m (P.valuation g)) • (b.val g i-c.val g i) =
    (Primes.weight m (P.valuation g)) • b.val g i - (Primes.weight m (P.valuation g)) • c.val g i
  rw [smul_sub]

theorem norm_momentLevel (P : Primes d) (b : constrainedSpace P) (m : ℕ) (i : Fin d) :
    ‖momentLevel P b m i‖ = P.primeMoment m i b.val := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one,Real.rpow_one,one_div,inv_one]
  unfold Primes.primeMoment
  apply tsum_congr
  intro g
  change ‖Primes.weight m (P.valuation g) • b.val g i‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonnegativeWeight _ _)]

@[instance_reducible] def physicalTopology (d : ℕ) : TopologicalSpace (physicalSpace d) :=
  TopologicalSpace.induced (fun v => fun w i => jetMap v w i) inferInstance

@[instance_reducible] def primeTopology (P : Primes d) : TopologicalSpace (constrainedSpace P) :=
  TopologicalSpace.induced (momentLevel P) inferInstance

private theorem coeff_sub (P : Primes d) (u v : physicalSpace d) (k : Frequency d) (i : Fin d) :
    Physical.coeff (u-v).val k i = Physical.coeff u.val k i - Physical.coeff v.val k i := by
  have H := congrArg (fun b : constrainedSpace P => b.val (P.index k) i) (map_sub (fourierLinearEquiv P) u v)
  change Physical.coeff (u-v).val (P.valuation (P.index k)) i =
    Physical.coeff u.val (P.valuation (P.index k)) i - Physical.coeff v.val (P.valuation (P.index k)) i at H
  simpa using H

theorem jetMap_sub (P : Primes d) (u v : physicalSpace d) (w : List (Fin d)) (i : Fin d) :
    jetMap (u-v) w i = jetMap u w i - jetMap v w i := by
  let c (a : physicalSpace d) := fun k : Frequency d => derived w (fun l => Physical.coeff a.val l i) k • mFourier k
  have sm (a : physicalSpace d) : Summable (c a) := by
    apply Summable.of_norm
    simp only [c,norm_smul,mFourier_norm,mul_one]
    exact derived_summable w (fun m => (physical_constrained a.property).1 m i)
  change (∑' k, c (u-v) k) = (∑' k, c u k) - ∑' k, c v k
  rw [←(sm u).tsum_sub (sm v)]
  apply tsum_congr
  intro k
  simp only [c,derived,coeff_sub P,mul_sub]
  exact sub_smul (multiplier w k * Physical.coeff u.val k i) (multiplier w k * Physical.coeff v.val k i) (mFourier k)

private theorem jetBudget_tendsto {ι : Type*} (l : Filter ι) (u : ι → physicalSpace d)
    (h : ∀ w i, Tendsto (fun z => ‖jetMap (u z) w i‖) l (𝓝 0)) (i : Fin d) (n : ℕ) (w : List (Fin d)) :
    Tendsto (fun z => jetBudget (u z) i n w) l (𝓝 0) := by
  induction n generalizing w with
  | zero => exact h w i
  | succ n ih =>
    have H := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun j _ => ih (j::w))
    simpa only [jetBudget,Finset.sum_const_zero,add_zero] using (ih w).add H

theorem continuous_prime_fourier (P : Primes d) :
    Continuous[physicalTopology d,primeTopology P] (fourierLinearEquiv P) := by
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  have hi : Topology.IsInducing (fun v : physicalSpace d => fun w i => jetMap v w i) := ⟨rfl⟩
  have hj : Topology.IsInducing (momentLevel P) := ⟨rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro v
  apply hj.tendsto_nhds_iff.mpr
  rw [tendsto_pi_nhds]
  intro m
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hid := hi.tendsto_nhds_iff.mp ((tendsto_id : Tendsto id (𝓝 v) (𝓝 v)))
  have jets (w : List (Fin d)) (j : Fin d) : Tendsto (fun a : physicalSpace d => ‖jetMap (a-v) w j‖) (𝓝 v) (𝓝 0) := by
    simp only [jetMap_sub P]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hid w) j)
  have he (a : physicalSpace d) :
      ‖momentLevel P ((fourierLinearEquiv P) a) m i - momentLevel P ((fourierLinearEquiv P) v) m i‖ =
      Primes.moment m i (Physical.coeff (a-v).val) := by
    rw [←momentLevel_sub,←map_sub,norm_momentLevel]
    exact P.primeMoment_reindex _ _ _
  apply squeeze_zero (fun a => norm_nonneg _) (fun a => (he a).le.trans (moment_le_jetBudget (a-v) i m))
  simpa using (jetBudget_tendsto _ _ jets i (m+(d+1)) []).mul_const (inverseWeightMass d)

theorem continuous_prime_synthesis (P : Primes d) :
    Continuous[primeTopology P,physicalTopology d] (fourierLinearEquiv P).symm := by
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  have hi : Topology.IsInducing (fun v : physicalSpace d => fun w i => jetMap v w i) := ⟨rfl⟩
  have hj : Topology.IsInducing (momentLevel P) := ⟨rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro b
  apply hi.tendsto_nhds_iff.mpr
  rw [tendsto_pi_nhds]
  intro w
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hid := hj.tendsto_nhds_iff.mp ((tendsto_id : Tendsto id (𝓝 b) (𝓝 b)))
  have hdiff := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hid w.length) i)
  apply squeeze_zero (fun _ => norm_nonneg _) (fun c => ?_) (by simpa using hdiff.const_mul ((2*Real.pi)^w.length))
  change ‖jetMap ((fourierLinearEquiv P).symm c) w i - jetMap ((fourierLinearEquiv P).symm b) w i‖ ≤
    (2*Real.pi)^w.length * ‖momentLevel P c w.length i - momentLevel P b w.length i‖
  rw [←jetMap_sub P,←map_sub,←momentLevel_sub,norm_momentLevel]
  apply (jet_norm_le_moment _ _ _).trans_eq
  congr 1
  let a := (fourierLinearEquiv P).symm (c-b)
  have H := P.primeMoment_reindex w.length i (Physical.coeff a.val)
  change Primes.moment _ _ _ = _
  rw [←H]
  exact congrArg (fun f : constrainedSpace P => P.primeMoment w.length i f.val) ((fourierLinearEquiv P).apply_symm_apply _)

end

noncomputable section
open scoped ENNReal BigOperators Topology ContDiff
open Filter MeasureTheory UnitAddTorus ModifiedNSE
variable {d : ℕ}

/-- The real-linear Fourier map with the topology of uniform physical jets and
the topology of the weighted prime-index ℓ¹ norms. -/
def fourierFrechetEquiv (P : Primes d) :
    letI : TopologicalSpace (physicalSpace d) := physicalTopology d
    letI : TopologicalSpace (constrainedSpace P) := primeTopology P
    physicalSpace d ≃L[ℝ] constrainedSpace P := by
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  exact { fourierLinearEquiv P with
    continuous_toFun := continuous_prime_fourier P
    continuous_invFun := continuous_prime_synthesis P }

/-- Evaluate the field identification on time paths at the indicated time and
component. In particular the velocity derivative is an actual derivative in C⁰
and the solution predicate uses the registered physical equation with pressure. -/
def physicalContext (P : Primes d) (ν t : ℝ) (i : Fin d) : Context
    (ℝ → physicalSpace d) (ℝ → constrainedSpace P) (Frequency d) P.Index where
  index := P.index
  fourier := fun u s => fourierLinearEquiv P (u s)
  physicalCoeff := fun u k => Physical.coeff (u t).val k i
  coeff := fun b g => (b t).val g i
  solenoidal := fun u => ∀ s, Periodic.Admissible (u s).val
  constrained := fun b => ∀ s, P.PrimeConstraint (b s).val
  energy := fun m u => physicalSobolevEnergy (u t) m
  weightedSum := fun m b => P.primeSobolev m (b t).val
  coeffDt := fun b g => derivWithin (fun s => (b s).val g i) (Set.Ici 0) t
  zeroMode := 1
  solves := fun u => 0 ≤ t ∧ ∃ (du : physicalSpace d) (p : Periodic.Pressure d),
    UniformDerivative u du t ∧ ContDiff ℝ ∞ (fun x : Fin d → ℝ => p t (fun j => (x j : UnitAddCircle))) ∧
      Periodic.EquationAt ν (fun s => (u s).val) p t
  inverseFourier := fun b s => (fourierLinearEquiv P).symm (b s)
  nu := ν
  frequencySq := fun g => Primes.squaredRadius (P.valuation g)
  projectedConvolution := fun b g => lerayMode (P.valuation g) (P.primeConvolution (b t).val g) i

/-- All D2 clauses on Haar Fourier coefficients, prime valuations and the actual
physical equation. The subtypes already impose the constraints on every slice. -/
theorem nativeConclusion (P : Primes d) (ν t : ℝ) (i : Fin d) :
    letI : TopologicalSpace (physicalSpace d) := physicalTopology d
    letI : TopologicalSpace (constrainedSpace P) := primeTopology P
    conclusion (physicalContext P ν t i) := by
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  have inv₁ (u : ℝ → physicalSpace d) : (physicalContext P ν t i).inverseFourier ((physicalContext P ν t i).fourier u) = u :=
    funext (fun s => (fourierLinearEquiv P).symm_apply_apply _)
  have inv₂ (b : ℝ → constrainedSpace P) : (physicalContext P ν t i).fourier ((physicalContext P ν t i).inverseFourier b) = b :=
    funext (fun s => (fourierLinearEquiv P).apply_symm_apply _)
  refine ⟨?_,⟨?_,?_,?_,fun u _ => inv₁ u,fun b _ => ⟨fun s => ((fourierLinearEquiv P).symm (b s)).property,inv₂ b⟩⟩,?_⟩
  · intro u k
    change Physical.coeff (u t).val (P.valuation (P.index k)) i = _
    rw [P.valuation_index]
    rfl
  · refine ⟨fun u _ s => (mem_constrainedSpace P).mp ((fourierLinearEquiv P) (u s)).property,fun a _ b _ he => ?_,
      fun b _ => ⟨_,fun s => ((fourierLinearEquiv P).symm (b s)).property,inv₂ b⟩⟩
    exact (inv₁ a).symm.trans ((congrArg (physicalContext P ν t i).inverseFourier he).trans (inv₁ b))
  · exact (continuous_pi (fun s => (continuous_prime_fourier P).comp (continuous_apply s))).continuousOn
  · exact (continuous_pi (fun s => (continuous_prime_synthesis P).comp (continuous_apply s))).continuousOn
  · rintro u ⟨ht,du,p,hdt,hp,heq⟩
    exact ⟨fun m => physical_sobolev_prime P (u t) m,
      fun g hg => signed_prime_evolution P ν u du p t ht hdt hp heq g hg i⟩

end

end AttackOnStokes.Bridges.D2_TORUS
