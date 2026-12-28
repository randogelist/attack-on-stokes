import GL2EligibleCriterion.Spine.Isolation

/-!
BX07. A twisted equation of analytic germs gives the divisor identity of
the isolated place. The normalizing factors in the Euler denominators
are nonvanishing and may be included in the unit of the equation.
-/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts.Forward
open Filter
open scoped Classical Topology

/-- The monic denominator polynomial evaluated in a reciprocal coordinate. -/
def localEuler (A : Multiset ℂ) (r : ℂ → ℂ) (z : ℂ) : ℂ :=
  (A.map (fun x => r z - x)).prod

/-- The cleared functional equation at the retained place. At each allowed
height the other factors contribute a single analytic unit. -/
structure TwistedEquation (q : ℝ) (A B : Multiset ℂ) where
  hq : 1 < q
  phase : ℂ
  phase_unit : ‖phase‖ = 1
  dualA : Multiset ℂ
  dualB : Multiset ℂ
  directA : SmallRoots q A
  directB : SmallRoots q B
  reflectedA : SmallRoots q dualA
  reflectedB : SmallRoots q dualB
  bad : Finset ℝ
  fe : ∀ z : ℂ, z.im ∉ bad →
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ U z ≠ 0 ∧
      localEuler A (reciprocal q phase) *
          localEuler dualB (fun w => reciprocal q phase⁻¹ (1 - w)) =ᶠ[𝓝 z]
        U * (localEuler B (reciprocal q phase) *
          localEuler dualA (fun w => reciprocal q phase⁻¹ (1 - w)))

/-- Repeated roots are counted once for each occurrence. A nonzero
coordinate derivative makes each individual vanishing factor simple. -/
private theorem localEuler_count {r : ℂ → ℂ} {z : ℂ} (hr : AnalyticAt ℂ r z)
    (hd : deriv r z ≠ 0) (A : Multiset ℂ) :
    AnalyticAt ℂ (localEuler A r) z ∧
      analyticOrderAt (localEuler A r) z = (Multiset.count (r z) A : ℕ∞) := by
  induction A using Multiset.induction_on with
  | empty =>
    have he : localEuler 0 r = (fun _ => (1 : ℂ)) := by
      funext w
      simp [localEuler]
    have h : AnalyticAt ℂ (fun _ => (1 : ℂ)) z := analyticAt_const
    rw [he]
    refine ⟨h, ?_⟩
    rw [h.analyticOrderAt_eq_zero.mpr one_ne_zero, Multiset.count_zero, Nat.cast_zero]
  | cons a A ih =>
    have he : localEuler (a ::ₘ A) r = localEuler A r * (fun w => r w - a) := by
      funext w
      rw [Pi.mul_apply, localEuler, Multiset.map_cons, Multiset.prod_cons, localEuler, mul_comm]
    have hsub : AnalyticAt ℂ (fun w => r w - a) z :=
      hr.sub (analyticAt_const (v := a))
    rw [he]
    refine ⟨ih.1.mul hsub, ?_⟩
    rw [analyticOrderAt_mul ih.1 hsub, ih.2]
    by_cases ha : r z = a
    · subst a
      rw [hr.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd, Multiset.count_cons_self,
        Nat.cast_add, Nat.cast_one]
    · rw [hsub.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr ha), add_zero,
        Multiset.count_cons_of_ne ha]

/-- Both direct and reflected coordinates have nonzero derivative. -/
private theorem reciprocal_regular {q : ℝ} {c : ℂ} (hq : 1 < q) (hc : c ≠ 0)
    {t : ℂ → ℂ} {z d : ℂ} (ht : AnalyticAt ℂ t z) (hd : HasDerivAt t d z) (hne : d ≠ 0) :
    AnalyticAt ℂ (fun w => reciprocal q c (t w)) z ∧
      deriv (fun w => reciprocal q c (t w)) z ≠ 0 := by
  let L : ℂ := (Real.log q : ℂ)
  have hL : L ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne'
  have hm : AnalyticAt ℂ (fun w => t w * L) z := ht.mul (analyticAt_const (v := L))
  have he : HasDerivAt (fun w => reciprocal q c (t w))
      (Complex.exp (t z * L) * (d * L) / c) z :=
    (hd.mul_const L).cexp.div_const c
  constructor
  · exact hm.cexp'.div_const (c := c)
  · rw [he.deriv]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hne hL)) hc

variable {q : ℝ} {A B : Multiset ℂ}

def TwistedEquation.toComparison (E : TwistedEquation q A B) : DivisorComparison A B where
  q := q
  hq := E.hq
  phase := E.phase
  phase_unit := E.phase_unit
  dualA := E.dualA
  dualB := E.dualB
  directA := E.directA
  directB := E.directB
  reflectedA := E.reflectedA
  reflectedB := E.reflectedB
  bad := E.bad
  fe := by
    intro z hz
    have hc : E.phase ≠ 0 := by
      intro he
      have hu := E.phase_unit
      rw [he, norm_zero] at hu
      exact zero_ne_one hu
    have hd : AnalyticAt ℂ (reciprocal q E.phase) z ∧ deriv (reciprocal q E.phase) z ≠ 0 :=
      reciprocal_regular E.hq hc (t := fun w => w) (z := z)
        analyticAt_id (hasDerivAt_id' z) one_ne_zero
    have ht : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
    have hr := reciprocal_regular E.hq (inv_ne_zero hc) ht
      ((hasDerivAt_id' z).const_sub (1 : ℂ)) (neg_ne_zero.mpr one_ne_zero)
    obtain ⟨hA, eA⟩ := localEuler_count hd.1 hd.2 A
    obtain ⟨hB, eB⟩ := localEuler_count hd.1 hd.2 B
    obtain ⟨hDA, eDA⟩ := localEuler_count hr.1 hr.2 E.dualA
    obtain ⟨hDB, eDB⟩ := localEuler_count hr.1 hr.2 E.dualB
    obtain ⟨U, hU, hu, he⟩ := E.fe z hz
    have ho := analyticOrderAt_congr he
    rw [analyticOrderAt_mul hA hDB, analyticOrderAt_mul hU (hB.mul hDA),
      analyticOrderAt_mul hB hDA, hU.analyticOrderAt_eq_zero.mpr hu,
      zero_add, eA, eDB, eB, eDA] at ho
    apply ENat.natCast_inj.mp
    rw [Nat.cast_add, Nat.cast_add]
    exact ho

/-- The functional equation with an analytic unit forces equality with multiplicities. -/
theorem BX07 (E : TwistedEquation q A B) : A = B :=
  E.toComparison.same

end GL2RankinSelbergProducts.Forward
end
