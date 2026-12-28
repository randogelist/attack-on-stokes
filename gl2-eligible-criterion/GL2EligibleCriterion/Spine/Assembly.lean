import GL2EligibleCriterion.Spine.Local
import GL2EligibleCriterion.Spine.Analytic

/-! BX10. The entire seven plus six construction. The only possible
coincidence between different labels is that of the two fourth lifts. -/
set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts.Forward
open GL2Improvement GL2Improvement.Native GL2PairingData
open scoped Classical

universe u v w
variable {K : Type u} [Field K] [NumberField K] {A : Type v} {B : Type w}
  {T : LiftMap K A B} {D : GL2Mismatch.Pair K}

abbrev ScalarData (T : LiftMap K A B) (D : GL2Mismatch.Pair K) :=
  RankinFamily (places D) (coeff T D) (Spherical T D)

/-- The Euler series is transported along the exact prime-power trace
identities. The chosen omissions and the indices of all fibers are fixed. -/
theorem factorAt (F : Transfer T) (P : ScalarData T D) (h : Eligible T D)
    (i j : Label) :
    ∃ C : Factor (places D) (row (x D) (y D) i) (row (x D) (y D) j)
        (if source T D i = source T D j then 1 else 0),
      C.H = rightPart (negLog (P.L (source T D i) (source T D j))) ∧
      C.order = (fun _ => 0) := by
  rw [← coeff_eq F h i, ← coeff_eq F h j]
  exact GL2RankinSelbergProducts.Forward.BX09 P
    (spherical_source F h i) (spherical_source F h j)

theorem diagEntry (F : Transfer T) (P : ScalarData T D) (h : Eligible T D)
    (i : Label) : Entry (places D) (x D) (y D) i i 1 := by
  obtain ⟨C, _, _⟩ := factorAt F P h i i
  simp only [if_pos rfl] at C
  exact ⟨C⟩

theorem mixedEntry (F : Transfer T) (P : ScalarData T D) (h : Eligible T D)
    (i j : Label) (ne : source T D i ≠ source T D j) :
    Entry (places D) (x D) (y D) i j 0 := by
  obtain ⟨C, _, _⟩ := factorAt F P h i j
  simp only [if_neg ne] at C
  exact ⟨C⟩

theorem common (F : Transfer T) (P : ScalarData T D) (h : Eligible T D) :
    Seven (places D) (x D) (y D) := by
  have hu : T.ad D.left ≠ T.ad D.right := h.2.2
  exact {
    oo := diagEntry F P h .one
    ou := mixedEntry F P h .one .u (by simp [source])
    ov := mixedEntry F P h .one .v (by simp [source])
    ow := mixedEntry F P h .one .w (by simp [source])
    uv := mixedEntry F P h .u .v (by simp [source, hu])
    uw := mixedEntry F P h .u .w (by simp [source])
    ww := diagEntry F P h .w }

/-- In the distinct case the fourth against fourth entry has residue zero. -/
theorem distinct (F : Transfer T) (P : ScalarData T D) (h : Eligible T D)
    (ne : T.sym D.left ≠ T.sym D.right) : Six D := by
  refine ⟨mixedEntry F P h .v .w (by simp [source]), ?_⟩
  exact {
    oz := mixedEntry F P h .one .z (by simp [source])
    uz := mixedEntry F P h .u .z (by simp [source])
    vz := mixedEntry F P h .v .z (by simp [source])
    wz := mixedEntry F P h .w .z (by simp [source, ne])
    zz := diagEntry F P h .z }

theorem BX10 (F : Transfer T) (P : ScalarData T D) (h : Eligible T D) :
    Criterion D := by
  refine ⟨common F P h, ?_⟩
  intro diff
  exact distinct F P h (fun e => diff (fourths_equal F h e))

/-- The converse direction uses the false branch of the native equivalence,
so there is no need to assume a separate agreement comparison. -/
theorem fourth_iff (F : Transfer T) (P : ScalarData T D) (h : Eligible T D) :
    (T.sym D.left = T.sym D.right) ↔ FirstAgree (x D) (y D) := by
  constructor
  · intro e
    exact (all_iff_first D (BX10 F P h)).mp (fourths_equal F h e)
  · intro hagree
    by_contra hn
    have H : NativePD D False :=
      (native_distinct_iff D).mpr ⟨common F P h, distinct F P h hn⟩
    exact (native_flag D H).mpr hagree

/-- Necessity of adjoint inequivalence on the four-cusp locus.
This direction uses no scalar Rankin family. -/
theorem adjoints_ne (F : Transfer T) (h : FourCusps T D) (hc : Criterion D) :
    T.ad D.left ≠ T.ad D.right := by
  intro e
  have he : row (x D) (y D) .u = row (x D) (y D) .v := by
    rw [← coeff_of_cusps F h .u, ← coeff_of_cusps F h .v]
    simp only [source, e]
  have hxy : x D = y D := by
    funext i
    have hh := congrFun he i
    change x D i - 1 = y D i - 1 at hh
    linarith only [hh]
  obtain ⟨s, hp⟩ := (native_exists_iff D).mpr hc
  exact not_PD_of_equal (R := places D) (s := s) hxy hp

end GL2RankinSelbergProducts.Forward
end
