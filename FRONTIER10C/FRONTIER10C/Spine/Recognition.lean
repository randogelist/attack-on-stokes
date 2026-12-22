import FRONTIER10C.Spine.Test

/-! E08 gives soundness. Only the reverse implication uses the sampling theorem. -/

set_option autoImplicit false
namespace FRONTIER10C
open Filter

/-- An algebraic formal series over the rational field equals its constant term. -/
theorem algebraic_series_constant {H : Series} (ha : IsAlgebraic ℚ H) :
    H = PowerSeries.C (PowerSeries.constantCoeff H) := by
  let c : ℚ := PowerSeries.constantCoeff H
  have hc : IsIntegral ℚ (PowerSeries.C c : Series) := by
    rw [PowerSeries.C_eq_algebraMap]
    exact isIntegral_algebraMap
  have hd : IsAlgebraic ℚ (H - PowerSeries.C c) :=
    isAlgebraic_iff_isIntegral.mpr (ha.isIntegral.sub hc)
  by_contra hne
  have hsub : H - PowerSeries.C c ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨r, hr, z, hz⟩ :=
    hd.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hsub)
  rw [← PowerSeries.C_eq_algebraMap] at hz
  have eq := congrArg (PowerSeries.constantCoeff : Series →+* ℚ) hz
  apply hr
  simpa only [map_mul, map_sub, PowerSeries.constantCoeff_C, c, sub_self, zero_mul] using eq

theorem series_constant_iff (H : Series) :
    ¬ Nonconstant H ↔ H = PowerSeries.C (PowerSeries.constantCoeff H) := by
  constructor
  · intro hn
    apply PowerSeries.ext
    intro m
    by_cases h : m = 0
    · subst m
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C]
    · rw [PowerSeries.coeff_C_of_ne_zero h]
      by_contra hne
      exact hn ⟨m, Nat.pos_of_ne_zero h, hne⟩
  · rintro he ⟨m, hm, hn⟩
    apply hn
    exact (congrArg (PowerSeries.coeff m) he).trans
      (PowerSeries.coeff_C_of_ne_zero hm.ne')

theorem fixed_evaluation_injective (hi : E08) (t : Point) :
    Function.Injective (MvPolynomial.aeval (value t.val) : Poly →ₐ[ℚ] ℝ) := by
  unfold E08 at hi
  exact hi.comp (fun i : Coord => (i,t)) (fun _ _ h => congrArg Prod.fst h)

/-- Soundness needs no bound on a presentation and no recovery hypothesis. -/
theorem value_transcendental_of_nonconstant (hi : E08) (P : Poly) (t : Point)
    (hn : Nonconstant (expand P)) : Transcendental ℚ (atPoint P t) := by
  intro halg
  have hp : IsAlgebraic ℚ P :=
    (isAlgebraic_algHom_iff (MvPolynomial.aeval (value t.val) : Poly →ₐ[ℚ] ℝ)
      (fixed_evaluation_injective hi t)).mp halg
  have hs : IsAlgebraic ℚ (expand P) :=
    hp.algHom (MvPolynomial.aeval jet : Poly →ₐ[ℚ] Series)
  exact (series_constant_iff (expand P)).mpr (algebraic_series_constant hs) hn

theorem gate_sound_of_e08 (hi : E08) (P : Poly) {p : ℕ} (hg : Gate (expand P) p) :
    ∀ t : Point, Transcendental ℚ (atPoint P t) :=
  fun t => value_transcendental_of_nonconstant hi P t
    ((gate_iff_nonconstant _).mp ⟨p,hg⟩)

/-- One finite rectangle contains all labels of a polynomial.
The empty rectangle is allowed for a polynomial with empty support. -/
def slotCoord {s J : ℕ} (w : Fin s → Path) (u : Slot s J) : Coord :=
  (w u.1, u.2.val)

theorem slot_presentation (P : Poly) :
    ∃ (s J : ℕ) (w : Fin s → Path), Function.Injective w ∧
      ∃ Q : MvPolynomial (Slot s J) ℚ,
        MvPolynomial.rename (slotCoord (J := J) w) Q = P := by
  classical
  let S := P.vars.image Prod.fst
  let s := Fintype.card ↥S
  let e : (↥S) ≃ Fin s := Fintype.equivFin _
  let w : Fin s → Path := fun i => (e.symm i).val
  have hw : Function.Injective w := Subtype.val_injective.comp e.symm.injective
  let J := P.vars.sup Prod.snd
  refine ⟨s, J, w, hw, ?_⟩
  refine MvPolynomial.exists_rename_eq_of_vars_subset_range P
    (slotCoord (J := J) w) ?_ ?_
  · intro a b hab
    have h₁ : a.1 = b.1 := hw (congrArg Prod.fst hab)
    have h₂ : a.2 = b.2 := Fin.ext (congrArg Prod.snd hab)
    exact Prod.ext h₁ h₂
  · intro i hi
    have hi' : i ∈ P.vars := hi
    let x : ↥S := ⟨i.1, Finset.mem_image.mpr ⟨i,hi',rfl⟩⟩
    have hj : i.2 ≤ J := Finset.le_sup (f := Prod.snd) hi'
    refine ⟨(e x, ⟨i.2, Nat.lt_succ_of_le hj⟩), ?_⟩
    change ((e.symm (e x)).val, i.2) = i
    rw [e.symm_apply_apply] <;> rfl

theorem separated_depth {s : ℕ} (w : Fin s → Path) (hw : Function.Injective w)
    (D : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ Function.Injective (fun i => key (w i) n) ∧
      ∀ i, D < key (w i) n := by
  have hp : ∀ i j : Fin s, ∀ᶠ n in atTop,
      key (w i) n = key (w j) n → i = j := by
    intro i j
    rcases before_or_eq_or_before (w i) (w j) with ⟨m,hm⟩ | he | ⟨m,hm⟩
    · filter_upwards [eventually_ge_atTop m] with n hn
      exact fun he => False.elim ((key_order_persists hm hn).ne he)
    · exact Eventually.of_forall (fun _ _ => hw he)
    · filter_upwards [eventually_ge_atTop m] with n hn
      exact fun he => False.elim ((key_order_persists hm hn).ne he.symm)
  have hall : ∀ᶠ n in atTop, ∀ i j : Fin s, key (w i) n = key (w j) n → i = j :=
    eventually_all.mpr fun i => eventually_all.mpr (hp i)
  obtain ⟨n, hn, hd⟩ := (hall.and (eventually_ge_atTop (D+1))).exists
  refine ⟨n, by omega, fun {a b} => hn a b, fun i => ?_⟩
  have below (m : ℕ) : m ≤ key (w i) m := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (key_strict (w i) (Nat.lt_succ_self m)))
  exact lt_of_lt_of_le (show D < n from hd) (below n)

/-- Recognition of a constant formal series by sampling its finite presentation.
The degree and the separating depth are chosen internally. -/
theorem constant_presentation_of_e09 (hs : E09) (P : Poly)
    (hn : ¬ Nonconstant (expand P)) :
    P = MvPolynomial.C (PowerSeries.constantCoeff (expand P)) := by
  obtain ⟨s, J, w, hw, Q, hQ⟩ := slot_presentation P
  obtain ⟨n, hn₁, hi, hD⟩ := separated_depth w hw Q.totalDegree
  let c := PowerSeries.constantCoeff (expand P)
  have hq : Q = MvPolynomial.C c := by
    apply (hs s J Q.totalDegree n w hn₁ hi hD Q le_rfl).2 (MvPolynomial.C c)
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _)
    intro v _
    have he := (series_constant_iff _).mp hn
    change MvPolynomial.aeval jet P = PowerSeries.C c at he
    rw [← hQ, MvPolynomial.aeval_rename] at he
    change PowerSeries.coeff (sampleIndex w n v)
        (MvPolynomial.aeval (jet ∘ slotCoord (J := J) w) Q) =
      PowerSeries.coeff (sampleIndex w n v)
        (MvPolynomial.aeval (jet ∘ slotCoord (J := J) w) (MvPolynomial.C c))
    rw [MvPolynomial.aeval_C, ← PowerSeries.C_eq_algebraMap, he]
  rw [hq, MvPolynomial.rename_C] at hQ
  exact hQ.symm

theorem nonconstant_of_value_transcendental (hs : E09) (P : Poly) (t : Point)
    (ht : Transcendental ℚ (atPoint P t)) : Nonconstant (expand P) := by
  by_contra hn
  apply ht
  unfold atPoint
  rw [constant_presentation_of_e09 hs P hn, MvPolynomial.aeval_C]
  exact isAlgebraic_algebraMap _

theorem e10_of_e08_e09 (hi : E08) (hs : E09) : E10 :=
  fun P t => ⟨gate_iff_nonconstant (expand P),
    value_transcendental_of_nonconstant hi P t,
    nonconstant_of_value_transcendental hs P t⟩

end FRONTIER10C
