import FRONTDOOR_SPECIALISATION_1.WX_KREIN_PADIC_INTERSECTION.Input_uncompiled
import FRONTDOOR_SPECIALISATION_1.WX_PADIC_RESIDUE_MAP.Kernel_uncompiled
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
WX02 derived edge.

The central finite-dimensional intersection estimate is proved from native
rank-nullity. The only quantitative source input is an eventual upper bound
on the number of exact rational residue rows. No rank_lower field is assumed.
This file is intentionally marked uncompiled until an explicitly assigned
native E: worker is authorized.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation1

/-- Rank-nullity for the restriction of a finite-row linear map to a
finite-dimensional source subspace. The kernel is identified with the
intersection of that source subspace and the ambient kernel. -/
theorem finrank_intersection_ker_lower_bound
    {h m : ℕ}
    (V : Submodule ℚ (Coeff h))
    (f : Coeff h →ₗ[ℚ] (Fin m → ℚ))
    (hV : h ≤ Module.finrank ℚ V) :
    h - m ≤ Module.finrank ℚ (V ⊓ LinearMap.ker f) := by
  let fV : V →ₗ[ℚ] (Fin m → ℚ) := f.domRestrict V
  have hsum :
      Module.finrank ℚ (LinearMap.range fV) +
        Module.finrank ℚ (LinearMap.ker fV) =
          Module.finrank ℚ V :=
    fV.finrank_range_add_finrank_ker
  have hrange :
      Module.finrank ℚ (LinearMap.range fV) ≤ m := by
    calc
      Module.finrank ℚ (LinearMap.range fV) ≤
          Module.finrank ℚ (Fin m → ℚ) :=
        (LinearMap.range fV).finrank_le
      _ = m := by simp
  have hker : h - m ≤ Module.finrank ℚ (LinearMap.ker fV) := by
    omega
  have hker' :
      h - m ≤
        Module.finrank ℚ ((LinearMap.ker f).comap V.subtype) := by
    simpa [fV, LinearMap.ker_domRestrict] using hker
  have hdim :
      Module.finrank ℚ ((LinearMap.ker f).comap V.subtype) =
        Module.finrank ℚ (V ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq V
      ((LinearMap.ker f).comap V.subtype)]
    rw [Submodule.map_comap_subtype]
  rw [← hdim]
  exact hker'

/-- The actual WX01 row matrix has at most rowCount rows, so the exact
Krein/residue intersection has dimension at least h - rowCount. -/
theorem kreinResidueDimension_lower_bound
    (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ)
    (hPositive : h ≤ Module.finrank ℚ (kreinConstraintSubspace h)) :
    h - W1.rowCount p h ≤ kreinResidueDimension P W1 p h := by
  exact finrank_intersection_ker_lower_bound
    (kreinConstraintSubspace h)
    (residueLinearMap P W1 p h)
    hPositive

/-- The endpoint dimension is the actual finrank of the literal
Krein/residue intersection, not a separately postulated natural number. -/
noncomputable def WX_KREIN_PADIC_INTERSECTION.dimension
    {P : PrimeFamily} {W1 : WX_PADIC_RESIDUE_MAP P}
    (_W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (h : ℕ) : ℕ :=
  kreinResidueDimension P W1 p h

/-- Convert the residue-row density margin delta_p into the required
coefficient of K=7h. -/
/-- Matrix whose rows are the selected height-controlled basis vectors
of the literal Krein/residue intersection. -/
def coefficientMatrix (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1) (p : PrimeIndex P) (h : ℕ) :
    Matrix (Fin (W2.dimension p h)) (Fin (7*h+1)) ℝ :=
  fun i j => (W2.basisRow p h i j : ℝ)

/-- The selected source basis remains inside the actual positive Gram cone. -/
def WX_KREIN_PADIC_INTERSECTION.kappa
    {P : PrimeFamily} {W1 : WX_PADIC_RESIDUE_MAP P}
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) : ℝ :=
  W2.rowDensity p / 7

theorem WX_KREIN_PADIC_INTERSECTION.kappa_pos
    {P : PrimeFamily} {W1 : WX_PADIC_RESIDUE_MAP P}
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) :
    0 < W2.kappa p := by
  unfold WX_KREIN_PADIC_INTERSECTION.kappa
  positivity

theorem WX_KREIN_PADIC_INTERSECTION.kappa_scaled_le_one
    {P : PrimeFamily} {W1 : WX_PADIC_RESIDUE_MAP P}
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) :
    7 * W2.kappa p ≤ 1 := by
  unfold WX_KREIN_PADIC_INTERSECTION.kappa
  have h := W2.rowDensity_le_one p
  linarith

/-- WX02's quantitative rank_lower statement is now derived from:
(1) the source positive-subspace dimension;
(2) the WX01 eventual residue-row density bound;
(3) finite-dimensional rank-nullity.

No independent rank_lower assumption is stored in the WX02 structure. -/
theorem WX_KREIN_PADIC_INTERSECTION.rank_lower
    {P : PrimeFamily} {W1 : WX_PADIC_RESIDUE_MAP P}
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) :
    ∃ h0 : ℕ, ∀ h, h0 ≤ h →
      W2.kappa p * ((7*h : ℕ) : ℝ) ≤
        (W2.dimension p h : ℝ) := by
  obtain ⟨h0, hRows⟩ := W2.rowCount_bound p
  refine ⟨h0, ?_⟩
  intro h hh
  have hdimNat :=
    kreinResidueDimension_lower_bound P W1 p h (W2.positive_dimension h)
  have hRowsReal := hRows h hh
  have hRowsLeReal :
      (W1.rowCount p h : ℝ) ≤ (h : ℝ) := by
    calc
      (W1.rowCount p h : ℝ) ≤
          (1 - W2.rowDensity p) * (h : ℝ) := hRowsReal
      _ ≤ (h : ℝ) := by
        nlinarith [W2.rowDensity_pos p,
          (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))]
  have hRowsLeNat : W1.rowCount p h ≤ h := by
    exact_mod_cast hRowsLeReal
  have hdelta :
      W2.rowDensity p * (h : ℝ) ≤
        ((h - W1.rowCount p h : ℕ) : ℝ) := by
    rw [Nat.cast_sub hRowsLeNat]
    push_cast
    nlinarith [hRowsReal]
  have hdimReal :
      ((h - W1.rowCount p h : ℕ) : ℝ) ≤
        (W2.dimension p h : ℝ) := by
    exact_mod_cast hdimNat
  calc
    W2.kappa p * ((7*h : ℕ) : ℝ) =
        W2.rowDensity p * (h : ℝ) := by
          simp [WX_KREIN_PADIC_INTERSECTION.kappa]
          ring
    _ ≤ ((h - W1.rowCount p h : ℕ) : ℝ) := hdelta
    _ ≤ (W2.dimension p h : ℝ) := hdimReal

/-- The selected WX01 construction has exactly 2 p^2 padded rows. -/
def WX_KREIN_PADIC_INTERSECTION.constructedRowDensity
    (P : PrimeFamily) : PrimeIndex P → ℝ :=
  fun _ => (1 / 2 : ℝ)

theorem WX_KREIN_PADIC_INTERSECTION.constructedRowDensity_pos
    (P : PrimeFamily) (p : PrimeIndex P) :
    0 < WX_KREIN_PADIC_INTERSECTION.constructedRowDensity P p := by
  norm_num [WX_KREIN_PADIC_INTERSECTION.constructedRowDensity]

theorem WX_KREIN_PADIC_INTERSECTION.constructedRowDensity_le_one
    (P : PrimeFamily) (p : PrimeIndex P) :
    WX_KREIN_PADIC_INTERSECTION.constructedRowDensity P p ≤ 1 := by
  norm_num [WX_KREIN_PADIC_INTERSECTION.constructedRowDensity]

/-- The exact constant row count from WX01 gives a half-density margin
once h is at least 4 p^2. This supplies the generic row-count field for the
constructed WX01 matrix without an extra arithmetic hypothesis. -/
theorem WX_KREIN_PADIC_INTERSECTION.constructed_rowCount_bound
    (P : PrimeFamily) (p : PrimeIndex P) :
    ∃ h0 : ℕ, ∀ h, h0 ≤ h →
      ((WX01.constructed P).rowCount p h : ℝ) ≤
        (1 - WX_KREIN_PADIC_INTERSECTION.constructedRowDensity P p) * (h : ℝ) := by
  refine ⟨4 * p.val * p.val, ?_⟩
  intro h hh
  rw [WX01.constructed_rowCount]
  have hhR : 4 * (p.val : ℝ) ^ 2 ≤ (h : ℝ) := by
    exact_mod_cast hh
  norm_num [WX_KREIN_PADIC_INTERSECTION.constructedRowDensity]
  nlinarith

/-- WX01's source-derived matrix rank is at most p, not merely its padded
row count 2p^2. Intersecting the source Krein-constraint subspace with this
constructed kernel therefore costs at most p dimensions. -/
theorem WX_KREIN_PADIC_INTERSECTION.constructed_intersection_lower_bound
    (P : PrimeFamily) (p : PrimeIndex P) (h : ℕ)
    (hPositive : h ≤ Module.finrank ℚ (kreinConstraintSubspace h)) :
    h - p.val ≤
      kreinResidueDimension P (WX01.constructed P) p h := by
  have hWX01 :=
    WX01.intersection_dim_of_positive_dimension P p h
      (kreinConstraintSubspace h) hPositive
  simpa [kreinResidueDimension, kreinResidueIntersection,
    residueKernelSubspace, residueLinearMap,
    WX01.residueSubspace, WX01.residueLinearMap] using hWX01

/-- For the actual WX01 residue construction, the rank-based codimension
bound improves the generic row-count threshold: h >= 2p already gives
half the source dimension in the intersection. -/
theorem WX_KREIN_PADIC_INTERSECTION.rank_lower_of_constructed
    {P : PrimeFamily}
    (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
    (p : PrimeIndex P)
    (hDensity : W2.rowDensity p = (1 / 2 : ℝ)) :
    ∃ h0 : ℕ, ∀ h, h0 ≤ h →
      W2.kappa p * ((7*h : ℕ) : ℝ) ≤
        (W2.dimension p h : ℝ) := by
  refine ⟨2 * p.val, ?_⟩
  intro h hh
  have hdimNat :=
    WX_KREIN_PADIC_INTERSECTION.constructed_intersection_lower_bound
      P p h (W2.positive_dimension h)
  have hp_le : p.val ≤ h := by omega
  have hhalf :
      (h : ℝ) / 2 ≤ ((h - p.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp_le]
    have hhR : 2 * (p.val : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    push_cast
    linarith
  have hdimReal :
      ((h - p.val : ℕ) : ℝ) ≤ (W2.dimension p h : ℝ) := by
    exact_mod_cast hdimNat
  have hscale :
      W2.kappa p * ((7*h : ℕ) : ℝ) = (h : ℝ) / 2 := by
    simp [WX_KREIN_PADIC_INTERSECTION.kappa, hDensity]
    ring
  calc
    W2.kappa p * ((7*h : ℕ) : ℝ) = (h : ℝ) / 2 := hscale
    _ ≤ ((h - p.val : ℕ) : ℝ) := hhalf
    _ ≤ (W2.dimension p h : ℝ) := hdimReal

/-- The selected basis vectors inherit the source Beukers positivity because
the residue intersection is a subspace of the source Krein-constraint space. -/
theorem WX_KREIN_PADIC_INTERSECTION.basisRow_positive
    {P : PrimeFamily} {W1 : WX_PADIC_RESIDUE_MAP P}
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (h : ℕ)
    (i : Fin (W2.dimension p h)) :
    0 < beukersQuadraticEnergy h (W2.basisRow p h i) := by
  have hi : W2.basisRow p h i ≠ 0 :=
    LinearIndependent.ne_zero i (W2.independent p h)
  exact W2.positive_gram h (W2.basisRow p h i)
    (W2.row_mem p h i).1 hi

end NumberTheory.FrontdoorSpecialisation1
