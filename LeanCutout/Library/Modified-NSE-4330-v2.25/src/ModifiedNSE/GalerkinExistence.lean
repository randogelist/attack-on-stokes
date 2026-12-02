import ModifiedNSE.EnergyCancellation
import ModifiedNSE.Kinetic
import SingularClosure.GalerkinInvariant

/-! Forward Galerkin trajectories on the real solenoidal Fourier space in every dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set
open scoped BigOperators ContDiff

noncomputable section
namespace ModifiedNSE
namespace FiniteDynamics

variable {d : ℕ}

def RealSymmetric (c : Coeff d) : Prop := ∀ k i, c (-k) i = star (c k i)

def Solenoidal (c : Coeff d) : Prop := ∀ k, (∑ i : Fin d, (k i : ℂ) * c k i) = 0

private theorem latticeSq_neg (k : Mode d) : latticeSq (-k) = latticeSq k := by
  simp [latticeSq]

private theorem neg_mem {N : ℕ} {k : Mode d} (hk : k ∈ unitModes d N) :
    -k ∈ unitModes d N := by
  classical
  unfold unitModes at hk ⊢
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
  obtain ⟨⟨q, rfl⟩, hn, hsq⟩ := hk
  refine ⟨⟨fun i => ⟨2 * N - (q i).val, by have hi := (q i).isLt; omega⟩, ?_⟩,
    neg_ne_zero.mpr hn, ?_⟩
  · funext i
    change ((2 * N - (q i).val : ℕ) : ℤ) - (N : ℤ) =
      -(((q i).val : ℤ) - (N : ℤ))
    have hi := (q i).isLt
    omega
  · rwa [latticeSq_neg]

private theorem transport_reality (N : ℕ) (c : Coeff d) (hc : RealSymmetric c) :
    RealSymmetric (transportMode N c) := by
  classical
  intro k i
  let term : Mode d → Mode d → ℂ := fun q p =>
    (∑ j : Fin d, c p j * ((q j - p j : ℤ) : ℂ)) *
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I * c (q - p) i
  have hterm (p : Mode d) : term (-k) (-p) = star (term k p) := by
    have hsub : -k - -p = -(k - p) := by abel
    have hsum : (∑ j : Fin d, c (-p) j * (((-k) j - (-p) j : ℤ) : ℂ)) =
        -(star (∑ j : Fin d, c p j * ((k j - p j : ℤ) : ℂ))) := by
      rw [star_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hc p j]
      simp only [Pi.neg_apply, Int.cast_sub, Int.cast_neg, star_mul, star_sub, star_intCast]
      ring
    dsimp only [term]
    rw [hsub, hsum, hc]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  change (∑ p ∈ unitModes d N, term (-k) p) = star (∑ p ∈ unitModes d N, term k p)
  rw [star_sum]
  apply Finset.sum_nbij' (fun p => -p) (fun p => -p)
    (fun p hp => neg_mem hp) (fun p hp => neg_mem hp)
  · intro p hp
    simp
  · intro p hp
    simp
  · intro p hp
    simpa only [neg_neg] using hterm (-p)

private theorem leray_neg_star (k : Mode d) (v : Fin d → ℂ) :
    lerayMode (-k) (fun i => star (v i)) = fun i => star (lerayMode k v i) := by
  funext i
  by_cases hk : k = 0
  · subst k
    simp [lerayMode]
  · simp [lerayMode, hk, neg_ne_zero.mpr hk, latticeSq_neg, Complex.star_def,
      map_sum, mul_comm, mul_left_comm, mul_assoc]

private theorem rhs_reality (ν : ℝ) (N : ℕ) (c : Coeff d) (hc : RealSymmetric c) :
    RealSymmetric (periodicGalerkinRhs ν N c) := by
  intro k i
  have htrans : transportMode N c (-k) = fun j => star (transportMode N c k j) :=
    funext (transport_reality N c hc k)
  unfold periodicGalerkinRhs
  rw [htrans, leray_neg_star, hc]
  simp [latticeSq_neg, Complex.star_def]

private theorem leray_solenoidal (k : Mode d) (v : Fin d → ℂ) :
    (∑ i : Fin d, (k i : ℂ) * lerayMode k v i) = 0 := by
  classical
  by_cases hk : k = 0
  · subst k
    simp
  have hn : latticeSq k ≠ 0 := by
    intro hz
    apply hk
    funext i
    have hle : (k i) ^ 2 ≤ latticeSq k :=
      Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
    rw [hz] at hle
    change k i = 0
    nlinarith [sq_nonneg (k i)]
  have hden : (latticeSq k : ℂ) ≠ 0 := by exact_mod_cast hn
  have hsq : (∑ i : Fin d, (k i : ℂ) ^ 2) = (latticeSq k : ℂ) := by
    unfold latticeSq
    push_cast <;> rfl
  have hterm (i : Fin d) :
      (k i : ℂ) * ((k i : ℂ) * (∑ j : Fin d, (k j : ℂ) * v j) / (latticeSq k : ℂ)) =
        (k i : ℂ) ^ 2 * (∑ j : Fin d, (k j : ℂ) * v j) / (latticeSq k : ℂ) := by ring
  simp only [lerayMode, hk, if_false, mul_sub, Finset.sum_sub_distrib, hterm]
  rw [← Finset.sum_div, ← Finset.sum_mul, hsq]
  field_simp [hden] <;> ring

private theorem rhs_solenoidal (ν : ℝ) (N : ℕ) (c : Coeff d) (hc : Solenoidal c) :
    Solenoidal (periodicGalerkinRhs ν N c) := by
  intro k
  have hpoint (i : Fin d) :
      (k i : ℂ) * (-((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ) * c k i) =
        -((ν * (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) : ℝ) : ℂ) * ((k i : ℂ) * c k i) := by ring
  simp only [periodicGalerkinRhs, mul_sub, Finset.sum_sub_distrib, hpoint,
    ← Finset.mul_sum, hc k, leray_solenoidal, mul_zero, sub_zero]

def truncate (N : ℕ) (c : Coeff d) : Coeff d :=
  fun k i => if k ∈ unitModes d N then c k i else 0

private theorem cutoff_reality (N : ℕ) {c : Coeff d} (hc : RealSymmetric c) :
    RealSymmetric (truncate N c) := by
  intro k i
  by_cases hk : k ∈ unitModes d N
  · simp [truncate, hk, neg_mem hk, hc k i]
  · have hnk : -k ∉ unitModes d N := fun h => hk (by simpa using neg_mem h)
    simp [truncate, hk, hnk]

private theorem cutoff_solenoidal (N : ℕ) {c : Coeff d} (hc : Solenoidal c) :
    Solenoidal (truncate N c) := by
  intro k
  by_cases hk : k ∈ unitModes d N
  · simpa [truncate, hk] using hc k
  · simp [truncate, hk]

abbrev State (d N : ℕ) := EuclideanSpace ℂ (↥(unitModes d N) × Fin d)

def extend (N : ℕ) (z : State d N) : Coeff d :=
  fun k i => if hk : k ∈ unitModes d N then z (⟨k, hk⟩, i) else 0

theorem extend_add (N : ℕ) (z w : State d N) :
    extend N (z + w) = extend N z + extend N w := by
  funext k i
  by_cases hk : k ∈ unitModes d N <;> simp [extend, hk]

theorem extend_smul (N : ℕ) (r : ℝ) (z : State d N) :
    extend N (r • z) = r • extend N z := by
  funext k i
  by_cases hk : k ∈ unitModes d N <;> simp [extend, hk]

theorem extend_zero (d N : ℕ) :
    extend N (0 : State d N) = 0 := by
  funext k i
  simp [extend]

theorem extend_support (N : ℕ) (z : State d N)
    (k : Mode d) (hk : k ∉ unitModes d N) (i : Fin d) :
    extend N z k i = 0 := by
  simp [extend, hk]

theorem extend_apply (N : ℕ) (z : State d N)
    (k : ↥(unitModes d N)) (i : Fin d) :
    extend N z k.val i = z (k, i) := by
  simp [extend, k.property]

/-- The actual real, divergence-free finite Fourier subspace. -/
def invariantSpace (d N : ℕ) : Submodule ℝ (State d N) where
  carrier := {z | RealSymmetric (extend N z) ∧
    Solenoidal (extend N z)}
  zero_mem' := by
    change RealSymmetric (extend N (0 : State d N)) ∧ Solenoidal (extend N (0 : State d N))
    rw [extend_zero]
    constructor
    · intro k i
      simp
    · intro k
      simp
  add_mem' := by
    intro z w hz hw
    change RealSymmetric (extend N (z + w)) ∧
      Solenoidal (extend N (z + w))
    rw [extend_add]
    constructor
    · intro k i
      simpa using congrArg₂ (· + ·) (hz.1 k i) (hw.1 k i)
    · intro k
      simpa only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hz.2 k, hw.2 k,
        add_zero] using (add_zero (0 : ℂ))
  smul_mem' := by
    intro r z hz
    change RealSymmetric (extend N (r • z)) ∧
      Solenoidal (extend N (r • z))
    rw [extend_smul]
    constructor
    · intro k i
      simp only [Pi.smul_apply, star_smul, star_trivial, hz.1 k i]
    · intro k
      simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, hz.2 k, smul_zero]

abbrev Intrinsic (d N : ℕ) := invariantSpace d N

/-- The ambient polynomial field, written in Hilbert coordinates. -/
def ambientRhs (d : ℕ) (ν : ℝ) (N : ℕ) (z : State d N) :
    State d N :=
  WithLp.toLp 2 (fun ki => periodicGalerkinRhs ν N (extend N z) ki.1.val ki.2)

theorem extend_rhs (ν : ℝ) (N : ℕ) (z : State d N) :
    extend N (ambientRhs d ν N z) =
      truncate N (periodicGalerkinRhs ν N (extend N z)) := by
  funext k i
  by_cases hk : k ∈ unitModes d N <;>
    simp [extend, ambientRhs, truncate, hk]

theorem ambientRhs_mem (ν : ℝ) (N : ℕ)
    (z : Intrinsic d N) :
    ambientRhs d ν N z.val ∈ invariantSpace d N := by
  change RealSymmetric (extend N (ambientRhs d ν N z.val)) ∧
    Solenoidal (extend N (ambientRhs d ν N z.val))
  rw [extend_rhs]
  exact ⟨cutoff_reality N (rhs_reality ν N _ z.property.1),
    cutoff_solenoidal N (rhs_solenoidal ν N _ z.property.2)⟩

private theorem contDiff_extend (N : ℕ) (k : Mode d) (i : Fin d) :
    ContDiff ℝ ∞ (fun z : State d N => extend N z k i) := by
  classical
  by_cases hk : k ∈ unitModes d N
  · simp only [extend, dif_pos hk]
    exact (contDiff_apply ℝ ℂ ((⟨k, hk⟩ : ↥(unitModes d N)), i)).comp PiLp.contDiff_ofLp
  · simp only [extend, dif_neg hk]
    exact contDiff_const

private theorem contDiff_transport (N : ℕ) (k : Mode d) :
    ContDiff ℝ ∞ (fun z : State d N => transportMode N (extend N z) k) := by
  apply contDiff_pi.2
  intro i
  unfold transportMode
  apply ContDiff.sum
  intro p hp
  apply ContDiff.mul _ (contDiff_extend N (k - p) i)
  apply ContDiff.mul _ contDiff_const
  apply ContDiff.mul _ contDiff_const
  apply ContDiff.sum
  intro j _
  exact (contDiff_extend N p j).mul contDiff_const

private theorem contDiff_leray (k : Mode d) :
    ContDiff ℝ ∞ (lerayMode k) := by
  classical
  by_cases hk : k = 0
  · have hzero : lerayMode k = (fun _ : Fin d → ℂ => (0 : Fin d → ℂ)) := by
      funext v
      unfold lerayMode
      exact if_pos hk
    rw [hzero]
    exact contDiff_zero_fun (𝕜 := ℝ) (n := ∞) (E := Fin d → ℂ) (F := Fin d → ℂ)
  · apply contDiff_pi.2
    intro i
    simp only [lerayMode, hk, if_false]
    apply (contDiff_apply ℝ ℂ i).sub
    apply ContDiff.div_const
    apply ContDiff.mul contDiff_const
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul (contDiff_apply ℝ ℂ j)

theorem contDiff_ambientRhs (d : ℕ) (ν : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (ambientRhs d ν N) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.2
  intro ki
  change ContDiff ℝ ∞ (fun z : State d N => periodicGalerkinRhs ν N (extend N z) ki.1.val ki.2)
  unfold periodicGalerkinRhs
  apply (contDiff_const.mul (contDiff_extend N ki.1.val ki.2)).sub
  exact (contDiff_pi.1 ((contDiff_leray ki.1.val).comp (contDiff_transport N ki.1.val))) ki.2

/-- The intrinsic field on the invariant state space. The projection below is
equal to the original polynomial field because tangency was proved above. -/
def intrinsicRhs (d : ℕ) (ν : ℝ) (N : ℕ) :
    Intrinsic d N → Intrinsic d N :=
  fun z => (invariantSpace d N).orthogonalProjectionOnto
    (ambientRhs d ν N z.val)

theorem intrinsicRhs_coe (ν : ℝ) (N : ℕ) (z : Intrinsic d N) :
    (intrinsicRhs d ν N z).val = ambientRhs d ν N z.val := by
  exact (invariantSpace d N).starProjection_eq_self_iff.mpr
    (ambientRhs_mem ν N z)

theorem contDiff_intrinsicRhs (d : ℕ) (ν : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (intrinsicRhs d ν N) := by
  exact (invariantSpace d N).orthogonalProjectionOnto.contDiff.comp
    ((contDiff_ambientRhs d ν N).comp
      (invariantSpace d N).subtypeL.contDiff)

/-- The intrinsic Hilbert pairing is exactly the concrete finite Fourier
energy pairing, with no change of nonlinear vector field. -/
theorem intrinsicRhs_inner (ν : ℝ) (N : ℕ) (z : Intrinsic d N) :
    inner (𝕜 := ℝ) z (intrinsicRhs d ν N z) =
      ∑ k ∈ unitModes d N, ∑ i : Fin d,
        (star (extend N z.val k i) *
          periodicGalerkinRhs ν N (extend N z.val) k i).re := by
  change inner (𝕜 := ℝ) z.val (intrinsicRhs d ν N z).val = _
  rw [intrinsicRhs_coe, PiLp.inner_apply]
  simp only [Complex.inner, ← Complex.star_def, Fintype.sum_prod_type]
  change (∑ k : ↥(unitModes d N), ∑ i : Fin d,
    (periodicGalerkinRhs ν N (extend N z.val) k.val i * star (z.val (k, i))).re) = _
  calc
    _ = ∑ k : ↥(unitModes d N), ∑ i : Fin d,
        (star (extend N z.val k.val i) *
          periodicGalerkinRhs ν N (extend N z.val) k.val i).re := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro i hi
      rw [extend_apply]
      congr 1
      exact mul_comm _ _
    _ = _ := Finset.sum_coe_sort (unitModes d N)
      (fun k => ∑ i : Fin d,
        (star (extend N z.val k i) *
          periodicGalerkinRhs ν N (extend N z.val) k i).re)

theorem intrinsicRhs_dissipative (ν : ℝ) (hν : 0 ≤ ν) (N : ℕ) (z : Intrinsic d N) :
    inner (𝕜 := ℝ) z (intrinsicRhs d ν N z) ≤ 0 := by
  rw [intrinsicRhs_inner]
  let c := extend N z.val
  have hzero := projectedTransport_energy_zero N c (extend_support N z.val) z.property.1 z.property.2
  have hpoint (k : Mode d) (i : Fin d) :
      (star (c k i) * periodicGalerkinRhs ν N c k i).re =
        -ν * ((2 * Real.pi) ^ 2 * (latticeSq k : ℝ) * Complex.normSq (c k i)) -
        (star (c k i) * lerayMode k (transportMode N c k) i).re := by
    rw [periodicGalerkinRhs, SingularClosure.complex_viscous_pairing]
    ring
  change (∑ k ∈ unitModes d N, ∑ i : Fin d, (star (c k i) * periodicGalerkinRhs ν N c k i).re) ≤ 0
  calc
    _ = -ν * kineticDissipation N c := by
      simp only [hpoint, kineticDissipation, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hzero, sub_zero]
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (kineticDissipation_nonneg N c)

/-- Global forward existence on the actual invariant Fourier state space. -/
theorem intrinsicRhs_global_exists (ν : ℝ) (hν : 0 ≤ ν) (N : ℕ)
    (z₀ : Intrinsic d N) :
    ∃ z : ℝ → Intrinsic d N, z 0 = z₀ ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivAt z (intrinsicRhs d ν N (z t)) t := by
  exact SingularClosure.forwardGlobalSolution_exists (intrinsicRhs d ν N)
    ((contDiff_intrinsicRhs d ν N).of_le (by norm_num))
    (intrinsicRhs_dissipative ν hν N) z₀

/-- A single intrinsic derivative supplies every retained coefficient's
derivative in the original Fourier ODE. -/
theorem invariantGalerkin_curve_coefficient_deriv
    (ν : ℝ) (N : ℕ) (z : ℝ → Intrinsic d N) (t : ℝ)
    (hz : HasDerivAt z (intrinsicRhs d ν N (z t)) t)
    (k : Mode d) (hk : k ∈ unitModes d N) (i : Fin d) :
    HasDerivAt (fun s => extend N (z s).val k i)
      (periodicGalerkinRhs ν N (extend N (z t).val) k i) t := by
  have hambient := SingularClosure.coe_hasDerivAt (invariantSpace d N) z _ t hz
  have hcoord :=
    ((EuclideanSpace.proj (𝕜 := ℂ) ((⟨k, hk⟩ : ↥(unitModes d N)), i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hambient
  change HasDerivAt (fun s => (z s).val ((⟨k, hk⟩ : ↥(unitModes d N)), i))
    ((intrinsicRhs d ν N (z t)).val ((⟨k, hk⟩ : ↥(unitModes d N)), i)) t at hcoord
  rw [intrinsicRhs_coe] at hcoord
  change HasDerivAt (fun s => (z s).val ((⟨k, hk⟩ : ↥(unitModes d N)), i))
    (periodicGalerkinRhs ν N (extend N (z t).val) k i) t at hcoord
  have hfun : (fun s => extend N (z s).val k i) =
      (fun s => (z s).val ((⟨k, hk⟩ : ↥(unitModes d N)), i)) := by
    funext s
    exact extend_apply N (z s).val ⟨k, hk⟩ i
  rw [hfun]
  exact hcoord

private def initialState (N : ℕ) (a : Coeff d) (hr : RealSymmetric a) (hs : Solenoidal a) :
    Intrinsic d N := by
  let z : State d N := WithLp.toLp 2 (fun ki => a ki.1.val ki.2)
  have he : extend N z = truncate N a := by
    funext k i
    by_cases hk : k ∈ unitModes d N <;> simp [extend, truncate, z, hk]
  refine ⟨z, ?_⟩
  change RealSymmetric (extend N z) ∧ Solenoidal (extend N z)
  rw [he]
  exact ⟨cutoff_reality N hr, cutoff_solenoidal N hs⟩

theorem tower_exists {ν : ℝ} (hν : 0 ≤ ν) (a : Coeff d)
    (hr : RealSymmetric a) (hs : Solenoidal a) : Nonempty (PeriodicGalerkinTower ν a) := by
  classical
  choose z hz0 hzd using fun N : ℕ =>
    intrinsicRhs_global_exists ν hν N (initialState N a hr hs)
  refine ⟨{
    coeff := fun N t => extend N (z N t).val
    support := fun N t _ => extend_support N (z N t).val
    reality := fun N t _ => (z N t).property.1
    solenoidal := fun N t _ => (z N t).property.2
    initial := ?_
    equation := ?_
  }⟩
  · intro N k i
    rw [hz0 N]
    by_cases hk : k ∈ unitModes d N <;> simp [extend, initialState, hk]
  · intro N t ht k hk i
    exact (invariantGalerkin_curve_coefficient_deriv ν N (z N) t (hzd N t ht) k hk i).hasDerivWithinAt

end FiniteDynamics

/-- Every real, solenoidal coefficient datum admits a forward tower at nonnegative viscosity. -/
theorem periodicGalerkinTower_nonempty {d : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (a : Coeff d)
    (hreal : ∀ k i, a (-k) i = star (a k i))
    (hsol : ∀ k, (∑ j : Fin d, (k j : ℂ) * a k j) = 0) :
    Nonempty (PeriodicGalerkinTower ν a) :=
  FiniteDynamics.tower_exists hν a hreal hsol

end ModifiedNSE
