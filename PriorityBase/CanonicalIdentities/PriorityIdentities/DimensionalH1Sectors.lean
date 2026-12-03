import PriorityIdentities.EuclideanH1Sectors
import PriorityIdentities.PeriodicH1Sectors

/-! The physical solenoidal H¹ sector identity on Euclidean space and the unit torus.
Each permutation labels the same ordering of Fourier coordinate magnitudes on both domains. -/

namespace PriorityIdentities.DimensionalH1Sectors

open scoped BigOperators
noncomputable section

inductive Domain where
  | euclidean
  | periodic

/-- The order-one solenoidal space for the given physical domain and dimension. -/
abbrev Field (d : ℕ) : Domain → Type
  | .euclidean => EuclideanH1Sectors.PhysicalH1Sigma d
  | .periodic => PeriodicH1Sectors.H1Sigma d

def h1Norm {d : ℕ} : (Ω : Domain) → Field d Ω → ℝ
  | .euclidean, u => @norm (EuclideanH1Sectors.PhysicalH1Sigma d) _ u
  | .periodic, u => ‖(u : PeriodicH1Sectors.H1Sigma d).val‖

def sector {d : ℕ} (p : Equiv.Perm (Fin d)) : (Ω : Domain) → Field d Ω → Field d Ω
  | .euclidean, u => EuclideanH1Sectors.sector p u
  | .periodic, u => PeriodicH1Sectors.sector p u

/-- The squared norms of all coordinate-order sectors sum to the original squared H¹ norm. -/
theorem sum_norm_sector_sq {d : ℕ} (Ω : Domain) (u : Field d Ω) :
    (∑ p : Equiv.Perm (Fin d), (h1Norm Ω (sector p Ω u)) ^ 2) = (h1Norm Ω u) ^ 2 := by
  cases Ω with
  | euclidean => exact EuclideanH1Sectors.sum_norm_sector_sq u
  | periodic => exact PeriodicH1Sectors.sum_norm_sector_sq u

#print axioms sum_norm_sector_sq

end
end PriorityIdentities.DimensionalH1Sectors
