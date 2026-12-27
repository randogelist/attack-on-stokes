import MMSMPhysical.LocalNative.PWLift.Spine.Lift

/-!
The spatial rate in both TimeTests records. For an order m of the rate,
lift the force to order 2(m+1) and apply m bounded lowerings. This uses
the all-orders hypothesis and avoids a parity split. No time derivative
of an unbounded multiplier occurs.
-/
noncomputable section
open BTierLeanTreeMirror MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PWLift
open CXCore Band
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

/-- The exact spatial part of TimeFacts, with the same closed interval. -/
def Rate (P : ProductFacts M) (ν : MMSM.RealViscosity) (s T : ℝ) (z : ℝ → M.X) : Prop :=
  ∃ w : ℝ → M.X,
    (∀ t ∈ Icc s T, w t ∈ M.smoothCore) ∧
    (∀ t ∈ Icc s T, ∀ n : ℕ, B M n (twice M (w t)) = B M n (timeRHS P ν (z t))) ∧
    ∀ j : ℕ, (∀ m : ℕ, ContDiffOn ℝ j (fun t => M.higher m (z t)) (Icc s T)) →
      ∀ m : ℕ, ContDiffOn ℝ j (fun t => M.higher m (w t)) (Icc s T)

private theorem lowerPower_ae (M : Chart d Ω) (n : ℕ) (x : M.X) :
    ∀ᵐ k ∂M.μ, ((M.lower ^ n) x).val k = (M.bessel k ^ n)⁻¹ • x.val k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    filter_upwards [ih, M.lower_ae ((M.lower ^ n) x)] with k h₁ h₂
    change (M.lower ((M.lower ^ n) x)).val k = _
    rw [h₂, h₁, smul_smul, pow_succ, mul_inv_rev]

private theorem twicePower (M : Chart d Ω) (n : ℕ) :
    twice M ^ n = M.lower ^ (2*n) := by
  have h : twice M = M.lower ^ 2 := (pow_two M.lower).symm
  rw [h, pow_mul]

private theorem recoverInput {x : M.X} (hx : x ∈ M.smoothCore) (n : ℕ) :
    (twice M ^ n) (M.higher (2*n) x) = x := by
  rw [twicePower]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [lowerPower_ae M (2*n) (M.higher (2*n) x),
    higher_spec M hx (2*n)] with k h₁ h₂
  rw [h₁, h₂, Chart.higherRaw, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (M.bessel_pos k).ne'), one_smul]

private theorem recoverOrder {u w : M.X} {m : ℕ}
    (hu : (twice M ^ (m+1)) u = twice M w) :
    ((M.lower ^ m) u).val =ᵐ[M.μ] M.higherRaw m w := by
  rw [pow_succ', twicePower M m, two_mul, pow_add] at hu
  change twice M ((M.lower ^ m) ((M.lower ^ m) u)) = twice M w at hu
  have hw : (M.lower ^ m) ((M.lower ^ m) u) = w := twice_injective M hu
  rw [← hw]
  filter_upwards [lowerPower_ae M m ((M.lower ^ m) u)] with k hk
  rw [Chart.higherRaw, hk, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (M.bessel_pos k).ne'),
    one_smul]

private theorem commuteTwice (M : Chart d Ω) (n : ℕ) (x : M.X) :
    (twice M ^ n) (twice M x) = twice M ((twice M ^ n) x) := by
  exact congrArg (fun A : M.X →L[ℝ] M.X => A x)
    ((pow_succ (twice M) n).symm.trans (pow_succ' (twice M) n))

private theorem smooth_quadratic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X) (F : X →L[ℝ] X →L[ℝ] X) {a : ℝ → X} {S : Set ℝ}
    {j : ℕ} (ha : ContDiffOn ℝ j a S) :
    ContDiffOn ℝ j (fun t => A (a t) - F (a t) (a t)) S := by
  have hA : ContDiff ℝ j A := A.contDiff
  have hF : ContDiff ℝ j F := F.contDiff
  have hL : ContDiffOn ℝ j (fun t => A (a t)) S := hA.comp_contDiffOn ha
  have hB : ContDiffOn ℝ j (fun t => F (a t)) S := hF.comp_contDiffOn ha
  have hQ : ContDiffOn ℝ j (fun t => F (a t) (a t)) S := hB.clm_apply ha
  exact hL.sub hQ

/-- The order 2n representative of timeRHS is a bounded polynomial of
the order 2n representative of the input. -/
private theorem forcePath (P : ProductFacts M) (h : Translation.AdditiveWave M)
    (ν : MMSM.RealViscosity) {s T : ℝ} {z : ℝ → M.X}
    (hz : ∀ t ∈ Icc s T, z t ∈ M.smoothCore) (n : ℕ) :
    ∃ v : ℝ → M.X, (∀ t ∈ Icc s T, (twice M ^ n) (v t) = timeRHS P ν (z t)) ∧
      ∀ j : ℕ, ContDiffOn ℝ j (fun t => M.higher (2*n) (z t)) (Icc s T) →
        ContDiffOn ℝ j v (Icc s T) := by
  obtain ⟨F, hF⟩ := graph_tower P h n
  let a : ℝ → M.X := fun t => M.higher (2*n) (z t)
  let A : M.X →L[ℝ] M.X := (-ν.val) • (ContinuousLinearMap.id ℝ M.X - twice M)
  refine ⟨fun t => A (a t) - F (a t) (a t), ?_, ?_⟩
  · intro t ht
    have ha : (twice M ^ n) (a t) = z t := recoverInput (hz t ht) n
    change (twice M ^ n) ((-ν.val) • (a t - twice M (a t)) - F (a t) (a t)) =
      (-ν.val) • (z t - twice M (z t)) - graphFlux P (M.half (z t)) (M.half (z t))
    rw [map_sub, map_smul, map_sub, commuteTwice, ← hF, ha]
  · intro j hj
    have ha : ContDiffOn ℝ j a (Icc s T) := hj
    exact smooth_quadratic A F (a := a) (j := j) ha

theorem rate (P : ProductFacts M) (h : Translation.AdditiveWave M)
    (ν : MMSM.RealViscosity) {s T : ℝ} {z : ℝ → M.X}
    (hz : ∀ t ∈ Icc s T, z t ∈ M.smoothCore) : Rate P ν s T z := by
  obtain ⟨w, hw, _⟩ := forcePath P h ν hz 1
  have eq (t : ℝ) (ht : t ∈ Icc s T) : twice M (w t) = timeRHS P ν (z t) := by
    simpa only [pow_one] using hw t ht
  have orders (m : ℕ) : ∃ v : ℝ → M.X,
      (∀ t ∈ Icc s T, (v t).val =ᵐ[M.μ] M.higherRaw m (w t)) ∧
      ∀ j : ℕ, ContDiffOn ℝ j (fun t => M.higher (2*(m+1)) (z t)) (Icc s T) →
        ContDiffOn ℝ j v (Icc s T) := by
    obtain ⟨u, hu, hc⟩ := forcePath P h ν hz (m+1)
    refine ⟨fun t => (M.lower ^ m) (u t), ?_, ?_⟩
    · intro t ht
      exact recoverOrder ((hu t ht).trans (eq t ht).symm)
    · intro j hj
      exact (M.lower ^ m).contDiff.comp_contDiffOn (hc j hj)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro t ht m
    obtain ⟨v, hv, _⟩ := orders m
    exact ⟨v t, hv t ht⟩
  · intro t ht n
    rw [eq t ht]
  · intro j hj m
    obtain ⟨v, hv, hc⟩ := orders m
    exact (hc j (hj _)).congr (fun t ht => M.encode_eq _ _ (hv t ht))

theorem periodic_rate (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    {s T : ℝ} {z : ℝ → (lattice d).X}
    (hz : ∀ t ∈ Icc s T, z t ∈ (lattice d).smoothCore) : Rate (TP d hd) ν s T z :=
  rate (TP d hd) (Translation.periodic_wave d) ν hz

theorem whole_rate (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    {s T : ℝ} {z : ℝ → (angular d).X}
    (hz : ∀ t ∈ Icc s T, z t ∈ (angular d).smoothCore) : Rate (WP d hd) ν s T z :=
  rate (WP d hd) (Translation.whole_wave d) ν hz

theorem timeFacts_of_projected (P : ProductFacts M) (h : Translation.AdditiveWave M)
    (ν : MMSM.RealViscosity) {s T : ℝ} {z : ℝ → M.X}
    (hz : ∀ t ∈ Icc s T, z t ∈ M.smoothCore)
    (hp : ∀ n : ℕ, ∀ t ∈ Ioo s T,
      HasDerivAt (fun r => B M n (twice M (z r))) (B M n (timeRHS P ν (z t))) t) :
    TimeFacts P ν s T z :=
  ⟨rate P h ν hz, hp⟩

end MMSMPhysical.LocalNative.Deterministic.PWLift
end
