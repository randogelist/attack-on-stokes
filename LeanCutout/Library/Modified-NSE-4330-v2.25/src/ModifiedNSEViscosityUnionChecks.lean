import ModifiedNSE.ViscosityUnion

/-! Public statements of the viscosity-union theorem. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section

example (d : ℕ) :
    (⋃ v : {ν : ℝ // 0 < ν}, ViscosityUnion.fourierClass d v.val) =
      {a : Physical.Field d | Periodic.Admissible a} :=
  ViscosityUnion.iUnion_fourierClass_eq_smoothData d

example {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    {ν : ℝ} (hν : 0 < ν) (hlarge : ViscosityUnion.viscosityThreshold a ≤ ν) :
    a ∈ ViscosityUnion.fourierClass d ν :=
  ViscosityUnion.mem_fourierClass_of_large a ha ν hν hlarge

example {d : ℕ} {ν : ℝ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    (hν : 0 < ν) (hlarge : ViscosityUnion.viscosityThreshold a ≤ ν)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    spectralSquare (unitModes d N) (g.coeff N t) ≤
      (2 * Real.pi) ^ (d - 1) * ViscosityUnion.initialMoment a ^ 2 :=
  ViscosityUnion.all_cutoffs_bound a ha ν hν.le hlarge g N t ht

end
end ModifiedNSE
