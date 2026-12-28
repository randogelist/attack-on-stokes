import MMSMPhysical.TotalAction.Realize.Spine.Horizon

/-!
BX30–32. Transfer a compact interval with orthogonal high masks to Strip.
The spatial input is a pointwise transport split and a series of separate
shell moments. H can be a regular inner product subspace of physical L².
No bounded bilinear transport operator on all of L² is required.
-/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize

section Spatial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every orthogonal high mask is contractive in squared L² norm. -/
theorem mask_contract (P : H →L[ℝ] H) (ho : ∀ x y, ⟪P x, P y⟫ = ⟪P x, y⟫)
    (x : H) : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hh : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    calc
      _ = ⟪P x, P x⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪P x, x⟫ := ho x x
      _ ≤ _ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  linarith only [hh, sq_nonneg (‖P x‖ - ‖x‖)]

/-- Physical data at a single time. prev and w are the projections
above q/2 and q. A bounds the low amplitude before any decay estimate. -/
structure Split (ν q A : ℝ) (u du prev w : H) where
  B : H →ₗ[ℝ] H →ₗ[ℝ] H
  v : H
  low : H
  z : H
  lap : H
  grad : H
  D : ℝ
  cut : u = v + w
  lowCut : v = low + z
  previous : prev = z + w
  orthogonal : ⟪z, w⟫ = 0
  equation : du = ν • lap - B u u - grad
  transport : ⟪w, B u w⟫ = 0
  support : ⟪w, B low low⟫ = 0
  pressure : ⟪w, grad⟫ = 0
  diffusion : ⟪w, lap⟫ = -D
  coercive : q ^ 2 * ‖w‖ ^ 2 ≤ D
  selfNorm : ‖B w v‖ ≤ ‖w‖ * (q * A)
  bandNorm : ‖B z v‖ ≤ ‖z‖ * (q * A)
  lowNorm : ‖B low z‖ ≤ A * (q * ‖z‖)

variable {ν q A : ℝ} {u du prev w : H}

/-- Only the orthogonality of the adjacent annulus and the strict
high part is needed to recover the annulus norm. -/
theorem Split.bandMass (s : Split ν q A u du prev w) :
    ‖prev‖ ^ 2 - ‖w‖ ^ 2 = ‖s.z‖ ^ 2 := by
  have hw : ⟪w, s.z⟫ = 0 := (real_inner_comm _ _).trans s.orthogonal
  have h : ‖s.z + w‖ ^ 2 = ‖s.z‖ ^ 2 + ‖w‖ ^ 2 := by
    calc
      _ = ⟪s.z + w, s.z + w⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = _ := by
        rw [inner_add_left, inner_add_right, inner_add_right, s.orthogonal, hw,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
  have hx : ‖prev‖ ^ 2 = ‖s.z‖ ^ 2 + ‖w‖ ^ 2 :=
    (congrArg (fun x : H => ‖x‖ ^ 2) s.previous).trans h
  linarith only [hx]

/-- Recover the signed, unscaled scalar estimates from the vector equation
and Cauchy–Schwarz. The input norms are independent of any budget. -/
def Split.pairings (s : Split ν q A u du prev w) :
    Pairings ν q (‖w‖ ^ 2) (‖prev‖ ^ 2) (2 * ⟪w, du⟫) A where
  gradSquare := s.D
  selfPair := ⟪w, s.B w s.v⟫
  bandPair := ⟪w, s.B s.z s.v⟫
  lowPair := ⟪w, s.B s.low s.z⟫
  advectHigh := ⟪w, s.B u w⟫
  lowLow := ⟪w, s.B s.low s.low⟫
  equation := by
    have h := projected_balance s.B u s.v s.low s.z w s.lap s.grad du ν s.D
      s.cut s.lowCut s.transport s.support s.pressure s.diffusion s.equation
    linarith only [h, s.transport, s.support]
  divergence := s.transport
  support := s.support
  coercive := s.coercive
  selfEstimate := by
    refine (abs_real_inner_le_norm w (s.B w s.v)).trans ?_
    refine (mul_le_mul_of_nonneg_left s.selfNorm (norm_nonneg w)).trans_eq ?_
    ring
  bandEstimate := by
    rw [s.bandMass, Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg s.z)]
    refine (abs_real_inner_le_norm w (s.B s.z s.v)).trans ?_
    refine (mul_le_mul_of_nonneg_left s.bandNorm (norm_nonneg w)).trans_eq ?_
    ring
  lowEstimate := by
    rw [s.bandMass, Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg s.z)]
    refine (abs_real_inner_le_norm w (s.B s.low s.z)).trans ?_
    refine (mul_le_mul_of_nonneg_left s.lowNorm (norm_nonneg w)).trans_eq ?_
    ring

end Spatial

/-- A fixed physical observation T with a fixed base frequency k.
The moment decomposition uses one ball and an infinite disjoint sum.
The supplied series identifies the observed charge R. -/
structure Masks (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : ℕ) (ν E T k R : ℝ) where
  u : ℝ → H
  du : ℝ → H
  P : ℕ → H →L[ℝ] H
  orth : ∀ i x y, ⟪P i x, P i y⟫ = ⟪P i x, y⟫
  nested : ∀ i x, P (i+1) (P i x) = P (i+1) x
  con : ContinuousOn u (Icc 0 T)
  diff : ∀ r ∈ Ioo (0 : ℝ) T, HasDerivAt u (du r) r
  energy : ∀ r ∈ Icc (0 : ℝ) T, ‖u r‖ ^ 2 ≤ E
  atTime : 0 ≤ T
  radius : 0 ≤ k
  splitAt : ∀ j r, r ∈ Ioo (0 : ℝ) T →
    Split ν (frequency k (j+1)) (envelope d k E (fun i => ‖P i (u r)‖ ^ 2) j)
      (u r) (du r) (P j (u r)) (P (j+1) (u r))
  ballMoment : ℝ
  shellMoment : ℕ → ℝ
  ball_nn : 0 ≤ ballMoment
  shell_nn : ∀ i, 0 ≤ shellMoment i
  ball_le : ballMoment ≤ k ^ (d-1) * (‖u T‖ ^ 2 - ‖P 0 (u T)‖ ^ 2)
  shell_le : ∀ i, shellMoment i ≤ frequency k (i+1) ^ (d-1) *
    (‖P i (u T)‖ ^ 2 - ‖P (i+1) (u T)‖ ^ 2)
  series : HasSum shellMoment (R - ballMoment)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {d : ℕ} {ν E T k R : ℝ}

def Masks.truncation (s : Masks H d ν E T k R) (n : ℕ) : ℝ :=
  s.ballMoment + ∑ i ∈ Finset.range n, s.shellMoment i

theorem Masks.increment (s : Masks H d ν E T k R) (n : ℕ) :
    s.truncation (n+1) - s.truncation n = s.shellMoment n := by
  unfold Masks.truncation
  rw [Finset.sum_range_succ]
  ring

theorem Masks.limit (s : Masks H d ν E T k R) :
    Tendsto s.truncation atTop (𝓝 R) := by
  have h : Tendsto (fun n : ℕ => s.ballMoment + ∑ i ∈ Finset.range n, s.shellMoment i)
      atTop (𝓝 (s.ballMoment + (R - s.ballMoment))) :=
    tendsto_const_nhds.add s.series.tendsto_sum_nat
  rw [show s.ballMoment + (R - s.ballMoment) = R by ring] at h
  exact h

/-- Transfer the masked vector observations to the physical-time record.
Neither a high-mass budget nor an action bound occurs among these inputs. -/
def Masks.strip (s : Masks H d ν E T k R) : Strip d ν E T k R where
  Y := fun i r => ‖s.P i (s.u r)‖ ^ 2
  dY := fun i r => 2 * ⟪s.P i (s.u r), s.du r⟫
  trunc := s.truncation
  nn := fun _ _ _ => sq_nonneg _
  energy := fun r hr => (mask_contract (s.P 0) (s.orth 0) (s.u r)).trans (s.energy r hr)
  masks := by
    intro i r _
    have h := mask_contract (s.P (i+1)) (s.orth (i+1)) (s.P i (s.u r))
    rw [s.nested] at h
    exact h
  con := by
    intro i
    have hc : ContinuousOn (fun r => s.P i (s.u r)) (Icc 0 T) :=
      (s.P i).continuous.comp_continuousOn s.con
    exact hc.norm.pow 2
  diff := fun i r hr => masked_mass_deriv (s.P i) (s.orth i) (s.diff r hr)
  pairing := fun j r hr => (s.splitAt j r hr).pairings
  trunc_nonneg := by simpa [Masks.truncation] using s.ball_nn
  trunc_mono := by
    apply monotone_nat_of_le_succ
    intro i
    apply sub_nonneg.mp
    rw [s.increment]
    exact s.shell_nn i
  ball := by
    have h := s.ball_le.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (s.energy T ⟨s.atTime, le_rfl⟩) (le_refl (‖s.P 0 (s.u T)‖ ^ 2)))
      (pow_nonneg s.radius (d-1)))
    simpa [Masks.truncation] using h
  shell := by
    intro i
    rw [s.increment]
    exact s.shell_le i
  exhaustion := s.limit

end MMSMPhysical.TotalAction.Realize
end
