import EmporerGRH.Spine.Energy

/-! Specializations of the two Herglotz endpoints to actual Dirichlet
zeros. Blocks, rank classes and verifiers are supplied where used. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
open scoped Classical

theorem fixed_orbit (p : Bool) (t : ℕ) :
    shift^[t] (origin (certificate p).location.rows) = basePoint := by
  rw [shifted_frame, show frame (certificate p).location.rows t = fun _ => false from
    funext (compact_frame_blank p t)]
  rfl

theorem site_zero (p : Bool) (t : ℕ) :
    sample (shift^[t] (origin (certificate p).location.rows)) = 0 :=
  (line_iff_site _ (certificate p).rows_mono t).mp (compact_line p)

theorem projection_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : Blocks H) (p : Bool) (t : ℕ) :
    B.proj (frame (certificate p).location.rows t) = 0 := by
  apply norm_eq_zero.mp
  rw [projection_indicator B _ (certificate p).rows_mono t, if_pos (compact_line p)]

theorem profile_zero (A : RankClasses) (p : Bool) {r : ℝ} (hr : 0 < r) :
    finiteProfile A (certificate p).location.flags r = 0 := by
  rw [finiteProfile_eq _ _ hr, (certificate p).location.line_iff_mass.mp (compact_line p),
    Real.zero_rpow (inv_pos.mpr hr).ne']

theorem uniform_eq (A : RankClasses) (p : Bool) :
    uniformProfile A (certificate p).location.flags = if A.P = A.N then 0 else 2 := by
  rw [CROSS_INDICATORS, if_pos (compact_line p), zero_add]

theorem cell_values (p : Bool) {A : RankClasses} {R : ℕ → Bool}
    (V : VerifierData A R) (m : ℕ) :
    finiteObservationValue A (cellCosts (certificate p) R) m = 0 ∧
    tailObservationValue A (cellCosts (certificate p) R) m =
      (if A.P = A.N then 0 else 2) := by
  obtain ⟨_,_,_,hf,ht,_⟩ := EMPORER_HERGLOTZ_NEXT (certificate p) V m
  rw [if_pos (compact_line p)] at hf ht
  exact ⟨hf, (ht.trans (zero_add _))⟩

#print axioms cell_values
#print axioms fixed_orbit
#print axioms projection_zero
#print axioms profile_zero
#print axioms uniform_eq

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
