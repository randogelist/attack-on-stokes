import TheEndOfRH.GL2ScaledFailuresR12.Spine.Native

/-! R07 GL₂, revision 12. This extension targets (77). The fixed-slope
result is never used to infer WX03. The last theorem reuses the original
project route for the scaled-failure assertion. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.LitSym
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {M X : Type*} [Monoid X]

theorem GL2_NATIVE_BAND77 (F : CuspEigen K) (D : Twists M X)
    (h : Inputs D (nativeT F)) : Band77 (nativeT F) :=
  GL2_BAND77_OF_INPUTS h

theorem GL2_NATIVE_BAND77_OF_271 (F : CuspEigen K) (D : Twists M X) {J : ℕ}
    (hJ : 0 < J) (moments : JointMoments D (nativeT F) J)
    (contour : Contour270 D J) (test : Test271 D J) : Band77 (nativeT F) :=
  GL2_BAND77_OF_271 hJ moments contour test

theorem GL2_NATIVE_BAND77_OF_264 (F : CuspEigen K) (D : Twists M X)
    (upper : Tail261 D (nativeT F)) (test : Test264 D) : Band77 (nativeT F) :=
  band_of_few (few_of_tail upper) test

theorem GL2_NATIVE_BAND77_OF_286 (F : CuspEigen K) (D : Twists M X)
    (entry : Entry284 D (nativeT F)) (test : Test286 D) : Band77 (nativeT F) :=
  band_of_grid entry test

variable {I Y : Type*} [Group Y]

/-- r2. The three tests here use actual analytic orders and computed
short sums from one common series input for this native vector. -/
theorem GL2_NATIVE_BAND77_OF_EULER (F : CuspEigen K) (P : NativeEuler F I X Y)
    (h : Estimates P.twists (nativeT F)) : Band77 (nativeT F) :=
  GL2_BAND77_OF_ESTIMATES h

theorem GL2_NATIVE_CONCENTRATION_269 (F : CuspEigen K) (P : NativeEuler F I X Y)
    {J : ℕ} (hJ : 0 < J) (moments : MomentInput P.twists (nativeT F) J)
    (disk : DiskInput P.twists J) : Concentration269 P.twists (nativeT F) J :=
  concentration_of_estimates hJ moments disk

/-- Cofinal, nonvacuous form of the fixed-J conclusion. The prime supply
is explicit because the allowed moduli may have further restrictions.
The same constants, modulus window and generator work for all J powers. -/
theorem GL2_NATIVE_PROGRESSIONS_OF_NOT_BAND77 (F : CuspEigen K)
    (P : NativeEuler F I X Y) {J : ℕ} (hJ : 0 < J)
    (moments : MomentInput P.twists (nativeT F) J) (disk : DiskInput P.twists J)
    (supply : ∀ᶠ R : ℝ in atTop, ∃ v, P.twists.atMod R v)
    (fails : ¬ Band77 (nativeT F)) :
    ∃ c a C C₀ : ℝ, 0 < c ∧ 0 < a ∧ 0 < C ∧ 0 < C₀ ∧ ∀ B : ℝ, ∃ U R : ℝ,
      B ≤ U ∧ B ≤ R ∧ R = fixedR J U ∧ Threat (nativeT F) c U ∧
      (∃ v, P.twists.atMod R v) ∧
      ∀ v, P.twists.atMod R v → ∃ S : Finset X,
        lowerSize C R ≤ (S.card : ℝ) ∧ ∀ x ∈ S,
          x ∈ P.twists.generators v R ∧ P.twists.freq x ≤ 1 ∧
          P.twists.freq x ≤ C₀ / R ∧ lowerSize C R ≤ (P.twists.orderSq v x : ℝ) ∧
          (∀ j ∈ powers J, signal U ≤ powerValue P.twists v U x j ∧
            P.core.star v (x^j) ∧
            a * R ≤ (P.twists.counted v (x^j) : ℝ)) ∧
          ∀ j ∈ powers J, ∀ k ∈ powers J,
            (P.core.residue v (x^j))^2 = (P.core.residue v (x^k))^2 → j = k := by
  have hbad : ∃ c : ℝ, 0 < c ∧ ¬ (∀ᶠ U : ℝ in atTop, ¬ Threat (nativeT F) c U) := by
    by_contra hn
    apply fails
    apply band_of_no_threat
    intro c hc
    by_contra h
    exact hn ⟨c, hc, h⟩
  obtain ⟨c, hc, hbad'⟩ := hbad
  obtain ⟨a, ha, hcenter⟩ := peaks_of_product hJ
    (product_of_moments (joint_of_input hJ moments)) (contour_of_disk hJ disk)
  obtain ⟨C, C₀, hC, hC₀, hcount⟩ := hcenter c hc
  refine ⟨c, a, C, C₀, hc, ha, hC, hC₀, ?_⟩
  intro B
  have hlim := fixedR_limit hJ
  by_contra hn
  apply hbad'
  filter_upwards [eventually_ge_atTop B, hlim.eventually (eventually_ge_atTop B),
    hlim.eventually (eventually_ge_atTop (2 * (J : ℝ))),
    hlim.eventually supply, hcount] with U hU hR hJ' hmod hmany
  intro hth
  apply hn
  refine ⟨U, fixedR J U, hU, hR, rfl, hth, hmod, ?_⟩
  intro v hv
  obtain ⟨hsize, hsub⟩ := hmany hth v hv
  refine ⟨peaks P.twists J v C C₀ (fixedR J U) U, hsize, ?_⟩
  intro x hx
  obtain ⟨hg, hf, hz⟩ := Finset.mem_filter.mp (hsub hx)
  unfold peaks at hx
  obtain ⟨hnarrow, hord, hpower⟩ := Moments.selected_spec.mp hx
  have hfreq := (Finset.mem_filter.mp hnarrow).2
  obtain ⟨hs, hi⟩ := P.progression (v := v) (x := x) (J := J) hJ' hg
  exact ⟨hg, hf, hfreq, hord, fun j hj => ⟨hpower j hj, hs j hj, hz j hj⟩, hi⟩

theorem GL2_NATIVE_BAND77_OF_RELAXED_271 (F : CuspEigen K) (P : NativeEuler F I X Y)
    {J : ℕ} (hJ : 0 < J) (moments : MomentInput P.twists (nativeT F) J)
    (disk : DiskInput P.twists J) (test : Relaxed271 P.twists J) :
    Band77 (nativeT F) :=
  GL2_BAND77_OF_RELAXED_271 hJ moments disk test

theorem GL2_NATIVE_BAND77_OF_RAW_284 (F : CuspEigen K) (P : NativeEuler F I X Y)
    (raw : Raw284 P.twists (nativeT F)) (test : Test286 P.twists) : Band77 (nativeT F) :=
  band_of_grid (entry_of_raw raw) test

theorem GL2_NATIVE_BAND77_OF_CX_LIT_SYM (D : FamilyData.{u})
    (laws : LocalLaws (D.dataAt K)) (sat : SatakeComparison (D.dataAt K))
    (cx : CX_LIT_SYM D) (F : CuspEigen K) : Band77 (nativeT F) :=
  band_of_empty (native_empty_of_hecke F (hecke_bound laws (cx.cofinal K) sat F))

theorem GL2_SCALED_AND_BAND_OF_CX_LIT_SYM (D : FamilyData.{u})
    (laws : ∀ (L : Type u) [Field L] [NumberField L], LocalLaws (D.dataAt L))
    (rows : ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L),
      Nonempty (Comparison (D.dataAt L) F))
    (sat : ∀ (L : Type u) [Field L] [NumberField L], SatakeComparison (D.dataAt L))
    (cx : CX_LIT_SYM D) :
    R07GL2.Scaled.ScaledFailures.{u} ∧
      ∀ (L : Type u) [Field L] [NumberField L] (F : CuspEigen L), Band77 (nativeT F) := by
  refine ⟨R07GL2.Scaled.GL2_SCALED_FAILURES_OF_CX_LIT_SYM D laws rows cx, ?_⟩
  intro L _ _ F
  exact GL2_NATIVE_BAND77_OF_CX_LIT_SYM D (laws L) (sat L) cx F

end R07GL2.Scaled.R12
end
