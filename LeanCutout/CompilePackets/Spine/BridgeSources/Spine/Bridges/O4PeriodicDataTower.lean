import Spine.Bridges.O4PeriodicPhysicalReference
import Spine.Bridges.FrechetTower
import Spine.Bridges.DomainFrechetIsomorphism

/-! # O4: cofinal Hilbert data tower for the physical periodic smooth core

All levels are the native weighted real solenoidal Fourier Hilbert
carrier, decoded at order q/2+j. The lowering multiplier is the
actual identity of physical coefficients across adjacent orders.

The tower is complete by FrechetTower.closed. Rapid decay follows from
all Hilbert levels and the native lattice inverse-weight summability.
Every physical smooth datum has precisely one coherent tower. This
candidate establishes algebraic calibration and estimates of the
smooth topology; no nonlinear trajectory persistence is assumed.
-/
namespace AttackOnStokes.Bridges.O4PeriodicDataTower

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O4PeriodicPhysicalData
open scoped ENNReal InnerProductSpace Topology BigOperators ComplexConjugate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable (q : ℕ)

def levelOrder (j : ℕ) : ℝ := order q + (j:ℝ)

theorem levelOrder_zero : levelOrder q 0 = order q := by simp [levelOrder]

theorem levelOrder_succ (j : ℕ) :
    levelOrder q (j+1) = levelOrder q j+1 := by
  simp [levelOrder,Nat.cast_add,add_assoc]

abbrev down (_j : ℕ) : V q →L[ℝ] V q := J (model q)
abbrev DataTower := FrechetTower.coherent (E:=fun _ => V q) (down q)

theorem adjacent_raw (r : ℝ) (a : V q) :
    raw q r (J (model q) a) = raw q (r+1) a := by
  funext k i
  by_cases hk : k = 0
  · subst k
    simp
  · rw [raw_nonzero q r _ k hk i,raw_nonzero q (r+1) a k hk i]
    exact congrArg (fun z : Velocity (q+2) => z i)
      (Measure.ae_count_iff.mp (adjacent_coefficients (model q) r a) ⟨k,hk⟩)

/-- The physical coefficients at level j are literally those at level zero. -/
theorem raw_coherent (a : DataTower q) (j : ℕ) :
    raw q (levelOrder q j) (a.val j) = raw q (order q) (a.val 0) := by
  induction j with
  | zero => rw [levelOrder_zero]
  | succ j ih =>
    rw [levelOrder_succ,← adjacent_raw q (levelOrder q j) (a.val (j+1))]
    exact (congrArg (raw q (levelOrder q j)) (a.property j)).trans ih

private theorem encoding_exists (j : ℕ) (v : PhysicalData q) :
    ∃ a : V q, raw q (levelOrder q j) a = ModifiedNSE.Physical.coeff v.val := by
  let M := model q
  let g (k : Lattice (q+2)) : Velocity (q+2) :=
    WithLp.toLp 2 (ModifiedNSE.Physical.coeff v.val k.val)
  let A (k : Lattice (q+2)) := M.m k^(levelOrder q j/2) • g k
  have hfull : Summable (fun k : Freq q =>
      (4*Real.pi^2*D2_TORUS.Primes.squaredRadius k)^(q+j) *
        ∑ i, ‖ModifiedNSE.Physical.coeff v.val k i‖^2) := by
    have h := hasSum_sum (s:=Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin (q+2)))) =>
      D2_TORUS.physicalEnergyLevel_hasSum v i (q+j) [])
    exact (h.congr_fun (fun k => by
      simp [D2_TORUS.multiplier,Finset.mul_sum])).summable
  have hsub : Summable (fun k : Lattice (q+2) => M.m k^(q+j) * ‖g k‖^2) := by
    have h := hfull.comp_injective (show Function.Injective
      ((↑) : Lattice (q+2) → Freq q) from Subtype.val_injective)
    simpa only [Function.comp_def, M,model,CriticalDuhamel.Periodic.model,
      FourierTrace.periodic,if_true,zero_add,latticeEigen,
      D2_TORUS.Primes.squaredRadius,EuclideanSpace.norm_sq_eq,
      g,PiLp.toLp_apply] using h
  have hn (k : Lattice (q+2)) : ‖A k‖^2 ≤ M.m k^(q+j) * ‖g k‖^2 := by
    have hp := zero_lt_one.trans_le (M.one_le k)
    rw [show A k = M.m k^(levelOrder q j/2) • g k from rfl,norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),mul_pow,
      ← Real.rpow_mul_natCast hp.le,
      show (levelOrder q j/2)*(2:ℕ) = levelOrder q j by ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (M.one_le k) (by
      unfold levelOrder order
      push_cast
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
  obtain ⟨a,ha⟩ := FourierTrace.of_coefficients M (levelOrder q j) g hA hg
  refine ⟨a,?_⟩
  funext k i
  by_cases hk : k = 0
  · subst k
    rw [raw_zero,hv.2.1]
  · have e := Measure.ae_count_iff.mp ha (⟨k,hk⟩ : Lattice (q+2))
    rw [raw_nonzero q (levelOrder q j) a k hk i,e] <;> rfl

def encodeLevel (j : ℕ) (v : PhysicalData q) : V q :=
  (encoding_exists q j v).choose

theorem encodeLevel_coeff (j : ℕ) (v : PhysicalData q) :
    raw q (levelOrder q j) (encodeLevel q j v) =
      ModifiedNSE.Physical.coeff v.val :=
  (encoding_exists q j v).choose_spec

theorem encodeLevel_zero (v : PhysicalData q) :
    encodeLevel q 0 v = encode q v := by
  apply raw_injective q (order q)
  rw [← levelOrder_zero q,encodeLevel_coeff,levelOrder_zero,encode_coeff]

theorem encodeLevel_down (j : ℕ) (v : PhysicalData q) :
    down q j (encodeLevel q (j+1) v) = encodeLevel q j v := by
  apply raw_injective q (levelOrder q j)
  change raw q (levelOrder q j) (J (model q) (encodeLevel q (j+1) v)) = _
  rw [adjacent_raw,← levelOrder_succ,encodeLevel_coeff,encodeLevel_coeff]

/-- Every physical smooth solenoidal datum has its actual all-order
weighted Fourier coordinates, compatibly with the original trace. -/
def encodeTower (v : PhysicalData q) : DataTower q :=
  ⟨fun j => encodeLevel q j v,fun j => encodeLevel_down q j v⟩

private theorem point_bound (a : V q) (k : Lattice (q+2)) :
    ‖a.val k‖ ≤ ‖a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change _ ≤ ‖a.val‖^2
  rw [← real_inner_self_eq_norm_sq a.val,L2.inner_def]
  have hi := (Lp.memLp a.val).integrable_norm_pow (p:=2) (by decide)
  have hh := setIntegral_le_integral (s:={k}) hi (.of_forall fun _ => sq_nonneg _)
  change (∫ ξ in {k}, ‖a.val ξ‖^2 ∂Measure.count) ≤ _ at hh
  simpa [real_inner_self_eq_norm_sq] using hh

private theorem coordinate_bound (k : Lattice (q+2)) (i : Fin (q+2)) :
    |(k.val i : ℝ)| ≤ Real.sqrt ((model q).m k) := by
  apply (Real.le_sqrt (abs_nonneg _) (zero_le_one.trans ((model q).one_le k))).2
  rw [sq_abs]
  have hs : (k.val i : ℝ)^2 ≤ ∑ j : Fin (q+2), (k.val j : ℝ)^2 :=
    Finset.single_le_sum (f:=fun j : Fin (q+2) => (k.val j : ℝ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply hs.trans
  change _ ≤ 0 + latticeEigen k
  rw [zero_add,latticeEigen]
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    FourierScale.one_le_four_pi_sq

/-- A polynomial lattice moment of the decoded coefficient is bounded
pointwise by a sufficiently high native Hilbert norm. -/
theorem weighted_coefficient_bound (a : V q) (j : ℕ)
    (k : Freq q) (i : Fin (q+2)) :
    D2_TORUS.Primes.weight j k * ‖raw q (levelOrder q j) a k i‖ ≤
      ((q:ℝ)+3)^j * ‖a‖ := by
  by_cases hk : k = 0
  · subst k
    simp only [raw_zero,norm_zero,mul_zero]
    positivity
  let l : Lattice (q+2) := ⟨k,hk⟩
  let m := (model q).m l
  have hm : 1 ≤ m := (model q).one_le l
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hsum : (∑ i : Fin (q+2), |(k i : ℝ)|) ≤ ((q:ℝ)+2)*Real.sqrt m := by
    calc
      _ ≤ ∑ _i : Fin (q+2), Real.sqrt m :=
        Finset.sum_le_sum (fun i _ => coordinate_bound q l i)
      _ = _ := by simp [Finset.sum_const,Nat.cast_add,nsmul_eq_mul]
  have hw : 1+(∑ i : Fin (q+2), |(k i : ℝ)|) ≤ ((q:ℝ)+3)*Real.sqrt m := by
    have h1 := Real.one_le_sqrt.mpr hm
    linarith
  have hpow : D2_TORUS.Primes.weight j k ≤ ((q:ℝ)+3)^j*m^((j:ℝ)/2) := by
    unfold D2_TORUS.Primes.weight
    calc
      _ ≤ (((q:ℝ)+3)*Real.sqrt m)^j :=
        pow_le_pow_left₀ (by positivity) hw _
      _ = _ := by
        rw [mul_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
        congr 2 <;> ring
  have hn : ‖raw q (levelOrder q j) a k i‖ ≤
      m^(-(levelOrder q j)/2) * ‖a‖ := by
    rw [raw_nonzero q _ a k hk i]
    change ‖(m^(-(levelOrder q j)/2) • a.val l) i‖ ≤ _
    rw [PiLp.smul_apply,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
    exact mul_le_mul_of_nonneg_left
      ((PiLp.norm_apply_le (a.val l) i).trans (point_bound q a l))
      (Real.rpow_nonneg hp.le _)
  calc
    _ ≤ (((q:ℝ)+3)^j*m^((j:ℝ)/2)) *
        (m^(-(levelOrder q j)/2)*‖a‖) :=
      mul_le_mul hpow hn (norm_nonneg _) (by positivity)
    _ = ((q:ℝ)+3)^j * m^(-order q/2) * ‖a‖ := by
      calc
        _ = ((q:ℝ)+3)^j * (m^((j:ℝ)/2)*m^(-(levelOrder q j)/2)) * ‖a‖ := by ring
        _ = _ := by
          rw [← Real.rpow_add hp]
          congr 2 <;> (unfold levelOrder; ring)
    _ ≤ _ := by
      have h : m^(-order q/2) ≤ 1 := by
        rw [← Real.rpow_zero m]
        apply Real.rpow_le_rpow_of_exponent_le hm
        unfold order
        have hq : 0 ≤ (q:ℝ) := by positivity
        linarith
      have hC : 0 ≤ ((q:ℝ)+3)^j := by positivity
      exact mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h hC)
        (norm_nonneg _)

/-- The inverse-weight mass already proved in D2 turns cofinal Hilbert
bounds into the actual all-polynomial weighted ℓ¹ smoothness condition. -/
theorem rapid_of_tower (a : DataTower q) :
    smoothData q (a.val 0) := by
  unfold smoothData
  refine ⟨?_,raw_zero q _ _,raw_reality q _ _,raw_transverse q _ _⟩
  intro m i
  let j := m+(q+2+1)
  let C := ((q:ℝ)+3)^j*‖a.val j‖
  have hb (k : Freq q) :
      D2_TORUS.Primes.weight m k * ‖raw q (order q) (a.val 0) k i‖ ≤
        C * (D2_TORUS.Primes.weight (q+2+1) k)⁻¹ := by
    have h := weighted_coefficient_bound q (a.val j) j k i
    rw [raw_coherent q a j] at h
    have hp : 0 < D2_TORUS.Primes.weight (q+2+1) k := by
      unfold D2_TORUS.Primes.weight
      positivity
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hp).mpr
    change _ ≤ C
    simpa [j,C,D2_TORUS.Primes.weight,pow_add,mul_assoc,mul_left_comm,mul_comm] using h
  exact Summable.of_nonneg_of_le (fun _ => by unfold D2_TORUS.Primes.weight; positivity)
    hb ((D2_TORUS.inverse_weight_summable (q+2)).mul_left C)

theorem moment_bound (a : DataTower q) (m : ℕ) (i : Fin (q+2)) :
    let j := m+(q+2+1)
    D2_TORUS.Primes.moment m i (raw q (order q) (a.val 0)) ≤
      (((q:ℝ)+3)^j*‖a.val j‖)*D2_TORUS.inverseWeightMass (q+2) := by
  let j := m+(q+2+1)
  let C := ((q:ℝ)+3)^j*‖a.val j‖
  have hr := rapid_of_tower q a
  change D2_TORUS.Primes.Constraint (raw q (order q) (a.val 0)) at hr
  change (∑' k, D2_TORUS.Primes.weight m k * ‖raw q (order q) (a.val 0) k i‖)
    ≤ C*D2_TORUS.inverseWeightMass (q+2)
  unfold D2_TORUS.inverseWeightMass
  rw [← tsum_mul_left]
  apply (hr.1 m i).tsum_le_tsum _ ((D2_TORUS.inverse_weight_summable (q+2)).mul_left C)
  intro k
  have h := weighted_coefficient_bound q (a.val j) j k i
  rw [raw_coherent q a j] at h
  have hp : 0 < D2_TORUS.Primes.weight (q+2+1) k := by
    unfold D2_TORUS.Primes.weight
    positivity
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  simpa [j,C,D2_TORUS.Primes.weight,pow_add,mul_assoc,mul_left_comm,mul_comm] using h

/-- Read the same smooth datum from the critical level of its tower. -/
def decodeTower (a : DataTower q) : PhysicalData q :=
  decode q (a.val 0) (rapid_of_tower q a)

theorem decodeTower_coeff (a : DataTower q) :
    ModifiedNSE.Physical.coeff (decodeTower q a).val =
      raw q (order q) (a.val 0) :=
  decode_coeff q _ _

theorem decode_encodeTower (v : PhysicalData q) :
    decodeTower q (encodeTower q v) = v := by
  apply Subtype.ext
  change ModifiedNSE.PhysicalFourierSynthesis.field
    (raw q (order q) (encodeLevel q 0 v)) = v.val
  rw [encodeLevel_zero,encode_coeff]
  exact ModifiedNSE.PhysicalFourierSynthesis.field_coeff v.val v.property

theorem encode_decodeTower (a : DataTower q) :
    encodeTower q (decodeTower q a) = a := by
  apply Subtype.ext
  funext j
  apply raw_injective q (levelOrder q j)
  change raw q (levelOrder q j) (encodeLevel q j (decodeTower q a)) =
    raw q (levelOrder q j) (a.val j)
  rw [encodeLevel_coeff,decodeTower_coeff,raw_coherent]

/-- The entire original smooth periodic data class, not just finite
polynomials, is the coherent cofinal Hilbert tower. -/
def GGH_PERIODIC_COFINAL_DATUM_EQUIV : PhysicalData q ≃ DataTower q where
  toFun := encodeTower q
  invFun := decodeTower q
  left_inv := decode_encodeTower q
  right_inv := encode_decodeTower q

theorem tower_complete : CompleteSpace (DataTower q) := inferInstance

theorem tower_trace_injective :
    Function.Injective (FrechetTower.ev (down q) 0) := by
  intro a b h
  apply Subtype.ext
  funext j
  apply raw_injective q (levelOrder q j)
  rw [raw_coherent,raw_coherent]
  exact congrArg (raw q (order q)) h

/-- Explicit control of every physical uniform spatial jet by one
cofinal Hilbert level, with the native Fourier synthesis bound. -/
theorem jet_bound (a : DataTower q) (w : List (Fin (q+2))) (i : Fin (q+2)) :
    let j := w.length+(q+2+1)
    ‖D2_TORUS.jetMap (decodeTower q a) w i‖ ≤
      (2*Real.pi)^w.length *
        ((((q:ℝ)+3)^j*‖a.val j‖)*D2_TORUS.inverseWeightMass (q+2)) := by
  apply (D2_TORUS.jet_norm_le_moment (decodeTower q a) w i).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [decodeTower_coeff]
  exact moment_bound q a w.length i

/-- Linearity is established on literal coefficients, not by choosing
an arbitrary identification of the two infinite-dimensional spaces. -/
theorem raw_add (r : ℝ) (a b : V q) :
    raw q r (a+b) = raw q r a + raw q r b := by
  funext k i
  by_cases hk : k = 0
  · subst k
    simp
  · let l : Lattice (q+2) := ⟨k,hk⟩
    have e := Measure.ae_count_iff.mp (Lp.coeFn_add a.val b.val) l
    change (a+b).val l = a.val l+b.val l at e
    simp only [Pi.add_apply,raw_nonzero q r _ k hk i,coefficients]
    rw [e,smul_add,PiLp.add_apply]

theorem raw_smul (r c : ℝ) (a : V q) :
    raw q r (c • a) = c • raw q r a := by
  funext k i
  by_cases hk : k = 0
  · subst k
    simp
  · let l : Lattice (q+2) := ⟨k,hk⟩
    have e := Measure.ae_count_iff.mp (Lp.coeFn_smul c a.val) l
    change (c • a).val l = c • a.val l at e
    simp only [Pi.smul_apply,raw_nonzero q r _ k hk i,coefficients]
    rw [e,smul_comm ((model q).m l^(-r/2)) c,PiLp.smul_apply]

private abbrev primes := DomainFrechetIsomorphism.coordinatePrimes (q+2)

private theorem physical_coeff_add (v w : PhysicalData q) :
    ModifiedNSE.Physical.coeff (v+w).val =
      ModifiedNSE.Physical.coeff v.val + ModifiedNSE.Physical.coeff w.val := by
  funext k i
  let p := primes q
  have h := congrArg (fun b : D2_TORUS.constrainedSpace p => b.val (p.index k) i)
    ((D2_TORUS.fourierLinearEquiv p).map_add v w)
  change ModifiedNSE.Physical.coeff (v+w).val (p.valuation (p.index k)) i =
    ModifiedNSE.Physical.coeff v.val (p.valuation (p.index k)) i +
      ModifiedNSE.Physical.coeff w.val (p.valuation (p.index k)) i at h
  simpa only [D2_TORUS.Primes.valuation_index,Pi.add_apply] using h

private theorem physical_coeff_smul (c : ℝ) (v : PhysicalData q) :
    ModifiedNSE.Physical.coeff (c • v).val = c • ModifiedNSE.Physical.coeff v.val := by
  funext k i
  let p := primes q
  have h := congrArg (fun b : D2_TORUS.constrainedSpace p => b.val (p.index k) i)
    ((D2_TORUS.fourierLinearEquiv p).map_smul c v)
  change ModifiedNSE.Physical.coeff (c • v).val (p.valuation (p.index k)) i =
    c • ModifiedNSE.Physical.coeff v.val (p.valuation (p.index k)) i at h
  simpa only [D2_TORUS.Primes.valuation_index,Pi.smul_apply] using h

/-- This is the actual real-linear equivalence of the smooth physical
datum with its coherent weighted Hilbert coordinates. -/
def GGH_PERIODIC_COFINAL_DATUM_LINEAR_EQUIV : PhysicalData q ≃ₗ[ℝ] DataTower q where
  toEquiv := GGH_PERIODIC_COFINAL_DATUM_EQUIV q
  map_add' v w := by
    apply Subtype.ext
    funext j
    apply raw_injective q (levelOrder q j)
    change raw q (levelOrder q j) (encodeLevel q j (v+w)) =
      raw q (levelOrder q j) (encodeLevel q j v + encodeLevel q j w)
    rw [raw_add,encodeLevel_coeff,encodeLevel_coeff,encodeLevel_coeff]
    exact physical_coeff_add q v w
  map_smul' c v := by
    apply Subtype.ext
    funext j
    apply raw_injective q (levelOrder q j)
    change raw q (levelOrder q j) (encodeLevel q j (c • v)) =
      raw q (levelOrder q j) (c • encodeLevel q j v)
    rw [raw_smul,encodeLevel_coeff,encodeLevel_coeff]
    exact physical_coeff_smul q c v

theorem decodeTower_sub (a b : DataTower q) :
    decodeTower q (a-b) = decodeTower q a-decodeTower q b :=
  (GGH_PERIODIC_COFINAL_DATUM_LINEAR_EQUIV q).symm.map_sub a b

/-- Continuity from the complete cofinal Hilbert tower into the original
D2 uniform-jet topology follows from the actual Fourier moment bound. -/
theorem continuous_decodeTower :
    Continuous[inferInstance,D2_TORUS.physicalTopology (q+2)] (decodeTower q) := by
  letI : TopologicalSpace (PhysicalData q) := D2_TORUS.physicalTopology (q+2)
  have hi : Topology.IsInducing (fun v : PhysicalData q =>
      fun w i => D2_TORUS.jetMap v w i) := ⟨rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro a
  apply hi.tendsto_nhds_iff.mpr
  rw [tendsto_pi_nhds]
  intro w
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let j := w.length+(q+2+1)
  have hzero : Tendsto (fun b : DataTower q => ‖(b-a).val j‖) (𝓝 a) (𝓝 0) := by
    have h := ((FrechetTower.ev (down q) j).continuous.continuousAt (x:=a)).tendsto
    have h' := (h.sub_const ((FrechetTower.ev (down q) j) a)).norm
    simpa only [← map_sub,sub_self,norm_zero] using h'
  apply squeeze_zero (fun b => norm_nonneg _)
  · intro b
    rw [← D2_TORUS.jetMap_sub (primes q),← decodeTower_sub q]
    exact jet_bound q (b-a) w i
  · simpa only [mul_zero,zero_mul] using
      (((hzero.const_mul (((q:ℝ)+3)^j)).mul_const
        (D2_TORUS.inverseWeightMass (q+2))).const_mul ((2*Real.pi)^w.length))

#check @GGH_PERIODIC_COFINAL_DATUM_EQUIV
#check @GGH_PERIODIC_COFINAL_DATUM_LINEAR_EQUIV
#check @continuous_decodeTower
#check @tower_complete
#check @tower_trace_injective
#check @jet_bound

end
end AttackOnStokes.Bridges.O4PeriodicDataTower
