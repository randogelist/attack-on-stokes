import TheEndOfRH.GL2LitSymTransfer.Spine.Deletion
import TheEndOfRH.GL2LitSymTransfer.Spine.TraceRadius

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler GL2Mismatch Filter
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K}

/-- Change the finite omissions only. -/
def omitPrime (F : CuspEigen K) (w : PrimePlace K) : CuspEigen K where
  centralChar := F.centralChar
  f := F.f
  continuous_f := F.continuous_f
  nonzero := F.nonzero
  bounded := F.bounded
  automorphic := F.automorphic
  central := F.central
  cuspidal := F.cuspidal
  bad := insert w F.bad
  spherical := fun v h => F.spherical v (fun hv => h (Finset.mem_insert_of_mem hv))
  cosets := fun v h => F.cosets v (fun hv => h (Finset.mem_insert_of_mem hv))
  eigen := fun v h => F.eigen v (fun hv => h (Finset.mem_insert_of_mem hv))

theorem omitPrime_eigenvalue (F : CuspEigen K) (w v : PrimePlace K)
    (hv : v ∉ (omitPrime F w).bad) :
    eigenvalue (omitPrime F w) v = eigenvalue F v := by
  have h : v ∉ F.bad := fun h' => hv (Finset.mem_insert_of_mem h')
  exact (F.eigen v h).unique (eigenvalue_spec (omitPrime F w) v hv) (eigenvalue_spec F v h)

theorem omitPrime_system (F : CuspEigen K) (w : PrimePlace K) :
    systemOf (omitPrime F w) = systemOf F := by
  have h : ∀ᶠ v in (Filter.cofinite : Filter (PrimePlace K)),
      eigenvalue (omitPrime F w) v = eigenvalue F v := by
    have hgood : ∀ᶠ v in (Filter.cofinite : Filter (PrimePlace K)),
        v ∉ (omitPrime F w).bad := by
      change Set.Finite {v : PrimePlace K | ¬ v ∉ (omitPrime F w).bad}
      refine (omitPrime F w).bad.finite_toSet.subset ?_
      intro v hv
      change ¬ (v ∉ (omitPrime F w).bad) at hv
      exact Finset.mem_coe.mpr (Classical.byContradiction hv)
    exact hgood.mono (fun v hv => omitPrime_eigenvalue F w v hv)
  apply Subtype.ext
  change heckeClass (omitPrime F w) = heckeClass F
  apply Set.ext
  intro G
  constructor
  · rintro ⟨hc, hg⟩
    exact ⟨hc, (hg.and h).mono (fun _ hv => hv.1.trans hv.2)⟩
  · rintro ⟨hc, hg⟩
    exact ⟨hc, (hg.and h).mono (fun _ hv => hv.1.trans hv.2.symm)⟩

/-- On the positive axis the quartic detects twice the scalar height. -/
theorem deletionQuartic_zero_iff {Q : ℕ} (hQ : 2 ≤ Q) (z : ℂ)
    {t : ℝ} (ht : 0 < t) :
    deletionQuartic (‖z‖^2) ((Q : ℝ)^t) = 0 ↔
      2 * traceHeight Q z = t := by
  have hq : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 1 < Q from hQ)
  let r := (Q : ℝ)^(t/2)
  have hr : 1 < r := Real.one_lt_rpow hq (by positivity)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hsq : (Q : ℝ)^t = r^2 := by
    rw [pow_two]
    unfold r
    rw [← Real.rpow_add (zero_lt_one.trans hq), add_halves]
  have hne : 1 - (Q : ℝ)^t ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow hq ht).ne
  unfold deletionQuartic
  rw [← denominator, mul_eq_zero, or_iff_right (pow_ne_zero 2 hne), hsq]
  have hfac : 1 - (‖z‖^2-2)*r^2 + (r^2)^2 =
      (r^2 + 1 - ‖z‖*r) * (r^2 + 1 + ‖z‖*r) := by ring
  have hpos : 0 < r^2 + 1 + ‖z‖*r := by positivity
  rw [hfac, mul_eq_zero, or_iff_left hpos.ne']
  have hinv := div_mul_cancel₀ (1 : ℝ) hr0.ne'
  constructor
  · intro h
    have hz : ‖z‖ = r + 1/r := by
      apply mul_right_cancel₀ hr0.ne'
      linarith only [h, hinv]
    have he := traceHeight_unique (z := z) (t := t/2) hQ (by positivity) hz
    linarith only [he]
  · intro h
    have he : traceHeight Q z = t/2 := by linarith only [h]
    have hz := traceHeight_trace (z := z) hQ (by linarith only [h, ht])
    rw [← rpow_traceHeight hQ z, he] at hz
    change ‖z‖ = r + 1/r at hz
    rw [hz]
    linarith only [hinv]

theorem omitted_height_iff {F : CuspEigen K} {w : PrimePlace K} {P R : RegularPart K}
    (h : ReflectedDeletion D F (omitPrime F w) w P R)
    (hw : w ∉ F.bad) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) :
    2 * thetaOn D F (.inl w) = t ↔ 2 * traceHeight (q w) (eigenvalue F w) = t :=
  (h.zero_iff hw rfl (omitPrime_system F w) ht hu).symm.trans
    (deletionQuartic_zero_iff (EulerBox.two_le_norm w) _ ht)

end R07GL2.LitSym
end
