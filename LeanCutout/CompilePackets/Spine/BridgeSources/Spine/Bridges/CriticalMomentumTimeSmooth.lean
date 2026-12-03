import Spine.Bridges.CriticalWeightedTime
import PriorityIdentities.FouriermanRatePolynomial

namespace AttackOnStokes.Bridges.CriticalMomentumTimeSmooth
open MeasureTheory Set Filter Mejor.Fourierman
open scoped ENNReal Topology ContDiff
noncomputable section

variable {d : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
local notation "E" => Lp (EuclideanSpace ℂ (Fin d)) 1 μ
variable (wave : G → EuclideanSpace ℂ (Fin d)) (hw : Measurable wave)

/-- Expand the inhomogeneous weight (1+r)^n on the pure r^k Fourier coefficient families. -/
private def expand (U : ℕ → ℝ → E) : ℕ → ℕ → ℝ → E
  | 0,k,t => U k t
  | n+1,k,t => expand U n k t + expand U n (k+1) t

private theorem expand_rep {O : Set ℝ} (F : ℝ → E) (U : ℕ → ℝ → E)
    (u : ∀ k t, t ∈ O → ⇑(U k t) =ᵐ[μ] fun ξ => ‖wave ξ‖^k • F t ξ) :
    ∀ n k t, t ∈ O → ⇑(expand μ U n k t) =ᵐ[μ] fun ξ =>
      (fouriermanOrder wave n ξ * ‖wave ξ‖^k) • F t ξ := by
  intro n
  induction n with
  | zero => intro k t ht; simpa [expand,fouriermanOrder] using u k t ht
  | succ n ih =>
    intro k t ht
    filter_upwards [Lp.coeFn_add (expand μ U n k t) (expand μ U n (k+1) t),
      ih k t ht,ih (k+1) t ht] with ξ ha he hf
    change (expand μ U n k t + expand μ U n (k+1) t) ξ = _
    rw [ha,Pi.add_apply,he,hf,← add_smul]
    congr 1
    unfold fouriermanOrder
    rw [pow_succ (1+‖wave ξ‖),pow_succ (‖wave ξ‖)]
    ring

private theorem expand_cont {O : Set ℝ} (U : ℕ → ℝ → E)
    (h : ∀ k, ContinuousOn (U k) O) : ∀ n k, ContinuousOn (expand μ U n k) O := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact fun k => (ih k).add (ih (k+1))

include hw in
private theorem onSet {O : Set ℝ} (hO : UniqueDiffOn ℝ O) (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (ν : ℝ) (F : ℝ → E) (U : ℕ → ℝ → E) (cu : ∀ k, ContinuousOn (U k) O)
    (u : ∀ k t, t ∈ O → ⇑(U k t) =ᵐ[μ] fun ξ => ‖wave ξ‖^k • F t ξ)
    (df : ∀ t ∈ O, ∃ R : E, HasDerivWithinAt F R O t ∧
      ⇑R =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t))
    (lift : ∀ (w : G → ℝ) (x y wx wy : ℝ → E), ContinuousOn y O → ContinuousOn wy O →
      (∀ t ∈ O, HasDerivWithinAt x (y t) O t) →
      (∀ t ∈ O, ⇑(wx t) =ᵐ[μ] fun ξ => w ξ • x t ξ) →
      (∀ t ∈ O, ⇑(wy t) =ᵐ[μ] fun ξ => w ξ • y t ξ) →
      ∀ t ∈ O, HasDerivWithinAt wx (wy t) O t) :
    ∀ k, ContDiffOn ℝ ∞ (U k) O := by
  let A (n : ℕ) := expand μ U n 0
  have rep (n : ℕ) (t : ℝ) (ht : t ∈ O) :
      ⇑(A n t) =ᵐ[μ] fun ξ => fouriermanOrder wave n ξ • F t ξ := by
    simpa [A] using expand_rep μ wave F U u n 0 t ht
  let P := fouriermanOrderRate μ wave hw hsub ν
  let R (n : ℕ) (t : ℝ) := P n (A (n+2) t)
  have rate (n : ℕ) (t : ℝ) (ht : t ∈ O) : ⇑(R n t) =ᵐ[μ] fun ξ =>
      fouriermanOrder wave n ξ • fouriermanMomentumRate μ wave ν (F t) ξ :=
    fourierman_order_rate_ae μ wave hw hsub ν n _ _ (rep _ t ht)
  have baseRate (t : ℝ) (ht : t ∈ O) :
      ⇑(R 0 t) =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t) := by
    simpa [fouriermanOrder] using rate 0 t ht
  have cR (n : ℕ) : ContinuousOn (R n) O :=
    (fourierman_order_rate_smooth μ wave hw hsub ν n).continuous.comp_continuousOn
      (expand_cont μ U cu (n+2) 0)
  have dF (t : ℝ) (ht : t ∈ O) : HasDerivWithinAt F (R 0 t) O t := by
    obtain ⟨y,dy,hy⟩ := df t ht
    exact dy.congr_deriv (Lp.ext (hy.trans (baseRate t ht).symm))
  have da (n : ℕ) := lift (fouriermanOrder wave n)
    F (R 0) (A n) (R n) (cR 0) (cR n) dF (rep n)
    (fun t ht => (rate n t ht).trans (by
      filter_upwards [baseRate t ht] with ξ h
      rw [h]))
  have ca := fourierman_order_time_smooth_within μ wave hw hsub ν O hO F A rep
    (fun n t ht => ⟨R n t, da n t ht, rate n t ht⟩)
  have all (k : ℕ) : ∀ n, ContDiffOn ℝ ∞ (expand μ U n k) O := by
    induction k with
    | zero => exact ca
    | succ k ih =>
      intro n
      exact ((ih (n+1)).sub (ih n)).congr (by
        intro t ht
        change expand μ U n (k+1) t = (expand μ U n k t + expand μ U n (k+1) t) - expand μ U n k t
        abel)
  exact fun k => all k 0

include hw in
/-- On an open time interval the single strong physical momentum derivative and continuity
of every spatial Fourier moment imply time smoothness at every spatial Fourier order. -/
theorem physical {a b : ℝ} (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (ν : ℝ) (F : ℝ → E) (U : ℕ → ℝ → E) (cu : ∀ k, ContinuousOn (U k) (Ioo a b))
    (u : ∀ k t, t ∈ Ioo a b → ⇑(U k t) =ᵐ[μ] fun ξ => ‖wave ξ‖^k • F t ξ)
    (df : ∀ t ∈ Ioo a b, ∃ R : E, HasDerivAt F R t ∧
      ⇑R =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t)) :
    ∀ k, ContDiffOn ℝ ∞ (U k) (Ioo a b) := by
  apply onSet μ wave hw isOpen_Ioo.uniqueDiffOn hsub ν F U cu u
  · intro t ht
    obtain ⟨R,d,r⟩ := df t ht
    exact ⟨R,d.hasDerivWithinAt,r⟩
  · intro w x y wx wy cy cwy dx fx rx t ht
    exact (CriticalWeightedTime.interior μ w x y wx wy cy cwy
      (fun z hz => (dx z hz).hasDerivAt (isOpen_Ioo.mem_nhds hz)) fx rx t ht).hasDerivWithinAt

include hw in
/-- On a closed time interval the single one-sided physical momentum derivative and continuity
of every spatial Fourier moment imply time smoothness at every spatial Fourier order. -/
theorem onSlab {a b : ℝ} (hab : a < b) (hsub : ∀ x y, ‖wave x‖ ≤ ‖wave y‖ + ‖wave (x-y)‖)
    (ν : ℝ) (F : ℝ → E) (U : ℕ → ℝ → E) (cu : ∀ k, ContinuousOn (U k) (Icc a b))
    (u : ∀ k t, t ∈ Icc a b → ⇑(U k t) =ᵐ[μ] fun ξ => ‖wave ξ‖^k • F t ξ)
    (df : ∀ t ∈ Icc a b, ∃ R : E, HasDerivWithinAt F R (Icc a b) t ∧
      ⇑R =ᵐ[μ] fouriermanMomentumRate μ wave ν (F t)) :
    ∀ k, ContDiffOn ℝ ∞ (U k) (Icc a b) :=
  onSet μ wave hw (uniqueDiffOn_Icc hab) hsub ν F U cu u df
    (fun w => CriticalWeightedTime.onSlab μ w hab)

#print axioms physical

end
end AttackOnStokes.Bridges.CriticalMomentumTimeSmooth
