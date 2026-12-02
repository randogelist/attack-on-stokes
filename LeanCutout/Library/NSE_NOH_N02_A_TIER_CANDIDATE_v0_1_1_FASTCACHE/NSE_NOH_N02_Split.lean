import NSE_NOH_N02

/-!
# N02 extension: exact scalar/planar coefficient splitting

The support hypothesis is on the spectral coefficient field.  This module
proves the unique decomposition of such a field into its scalar and planar
parts, its divergence-free equivalence, and finite-frequency mass splitting.
It does NOT identify these abstract coefficients with Fourier coefficients
of the physical L2 equivalence class and does NOT close invariantSplit.
-/

set_option autoImplicit false
set_option maxHeartbeats 0

namespace NSE_NOH

noncomputable section

abbrev N02PlanarField := N02Mode2 → Fin 2 → ℂ
abbrev N02ScalarField := N02Mode2 → ℂ
abbrev N02ThreeComponentField := N02Mode2 → Fin 3 → ℂ

def N02LiftField (f : N02ThreeComponentField) : N02Coeff :=
  fun k j => if k 0 = 0 then f (N02ModeRestrict k) j else 0

def N02JoinedField (w : N02ScalarField) (v : N02PlanarField) :
    N02ThreeComponentField :=
  fun h => ![w h, v h 0, v h 1]

def N02ScalarExtract (F : N02Coeff) : N02ScalarField :=
  fun h => F (N02ModeEmbed h) 0

def N02PlanarExtract (F : N02Coeff) : N02PlanarField :=
  fun h i => F (N02ModeEmbed h) (Fin.succ i)

def N02PlanarVectorSolenoidal (v : N02PlanarField) : Prop :=
  ∀ h : N02Mode2, (h 0 : ℂ) * v h 0 + (h 1 : ℂ) * v h 1 = 0

/- N02LiftField is exactly supported in the zero-first-coordinate modes. -/
theorem n02_lift_support (f : N02ThreeComponentField) :
    N02ZeroCoordinateSupport (N02LiftField f) := by
  intro k hk j
  simp [N02LiftField, hk]

theorem n02_lift_derivative_zero (f : N02ThreeComponentField) :
    N02ModeDerivativeZero (N02LiftField f) := by
  exact n02_mode_derivative_zero_of_support _ (n02_lift_support f)

/- The extract/reassemble maps are inverse on their specified domains. -/
theorem n02_extract_lift (f : N02ThreeComponentField) :
    N02CoeffExtract (N02LiftField f) = f := by
  funext h j
  change (if (N02ModeEmbed h) 0 = 0
      then f (N02ModeRestrict (N02ModeEmbed h)) j else 0) = f h j
  rw [n02_restrict_embed]
  simp [N02ModeEmbed]

theorem n02_lift_extract (F : N02Coeff)
    (hF : N02ModeDerivativeZero F) :
    N02LiftField (N02CoeffExtract F) = F := by
  funext k j
  change (if k 0 = 0
      then N02CoeffExtract F (N02ModeRestrict k) j else 0) = F k j
  exact (n02_coeff_reconstruct F hF k j).symm

theorem n02_lift_injective : Function.Injective N02LiftField := by
  intro f g hfg
  have hh : N02CoeffExtract (N02LiftField f) =
      N02CoeffExtract (N02LiftField g) := congrArg N02CoeffExtract hfg
  rw [n02_extract_lift f, n02_extract_lift g] at hh
  exact hh

/- The image of the lift is precisely the zero-derivative spectral space. -/
theorem n02_lift_range_iff (F : N02Coeff) :
    (∃ f : N02ThreeComponentField, F = N02LiftField f) ↔
      N02ModeDerivativeZero F := by
  constructor
  · rintro ⟨f, hf⟩
    rw [hf]
    exact n02_lift_derivative_zero f
  · intro hF
    exact ⟨N02CoeffExtract F, (n02_lift_extract F hF).symm⟩

/- The split into one scalar and two planar vector components is exact. -/
theorem n02_extract_join_exact (F : N02Coeff) :
    N02JoinedField (N02ScalarExtract F) (N02PlanarExtract F) =
      N02CoeffExtract F := by
  funext h j
  fin_cases j <;> rfl

theorem n02_full_spectral_split (F : N02Coeff)
    (hF : N02ModeDerivativeZero F) :
    F = N02LiftField
      (N02JoinedField (N02ScalarExtract F) (N02PlanarExtract F)) := by
  calc
    F = N02LiftField (N02CoeffExtract F) :=
      (n02_lift_extract F hF).symm
    _ = N02LiftField
      (N02JoinedField (N02ScalarExtract F) (N02PlanarExtract F)) := by
      rw [n02_extract_join_exact F]

/- The scalar is unconstrained; only the planar vector contributes divergence. -/
theorem n02_planar_solenoidal_join (w : N02ScalarField)
    (v : N02PlanarField) :
    N02PlanarSolenoidal (N02LiftField (N02JoinedField w v)) ↔
      N02PlanarVectorSolenoidal v := by
  have hval (h : N02Mode2) (j : Fin 3) :
      N02LiftField (N02JoinedField w v) (N02ModeEmbed h) j =
        N02JoinedField w v h j := by
    exact congrFun (congrFun
      (n02_extract_lift (N02JoinedField w v)) h) j
  constructor
  · intro hs h
    have hz := hs h
    rw [hval h 1, hval h 2] at hz
    simpa [N02JoinedField] using hz
  · intro hs h
    have hz := hs h
    rw [hval h 1, hval h 2]
    simpa [N02JoinedField] using hz

theorem n02_full_solenoidal_join (w : N02ScalarField)
    (v : N02PlanarField) :
    N02ModeSolenoidal (N02LiftField (N02JoinedField w v)) ↔
      N02PlanarVectorSolenoidal v := by
  exact (n02_divfree_iff_planar_under_support
    _ (n02_lift_support (N02JoinedField w v))).trans
      (n02_planar_solenoidal_join w v)

/- Exact finite-frequency energy split, independent of any Plancherel theorem. -/
theorem n02_energy_join_at (w : N02ScalarField)
    (v : N02PlanarField) (h : N02Mode2) :
    (∑ j : Fin 3, ‖N02JoinedField w v h j‖ ^ (2 : ℕ)) =
      ‖w h‖ ^ (2 : ℕ) +
        ∑ j : Fin 2, ‖v h j‖ ^ (2 : ℕ) := by
  simp [N02JoinedField, Fin.sum_univ_succ]

theorem n02_energy_join_finset (w : N02ScalarField)
    (v : N02PlanarField) (S : Finset N02Mode2) :
    S.sum (fun h => ∑ j : Fin 3, ‖N02JoinedField w v h j‖ ^ (2 : ℕ)) =
      S.sum (fun h => ‖w h‖ ^ (2 : ℕ) +
        ∑ j : Fin 2, ‖v h j‖ ^ (2 : ℕ)) := by
  apply Finset.sum_congr rfl
  intro h _
  exact n02_energy_join_at w v h

end
end NSE_NOH
