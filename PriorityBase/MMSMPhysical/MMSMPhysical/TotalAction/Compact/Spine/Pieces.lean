import MMSMPhysical.TotalAction.Transport.Spine.Projection

/-!
BX47, (116)–(118). Only a single compact-frequency input is required
at a time. The amplitude and the derivative amplitude can be upper
bounds. They need no continuity or subadditivity hypotheses. The two
product estimates for a sum of pieces will follow by bilinearity.
-/
noncomputable section
open scoped RealInnerProductSpace BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

/-- Scalar Fourier magnitudes on a bounded set of angular radius s. -/
structure Packet (d : ℕ) (s mass amp slope : ℝ) where
  vol : ℝ
  l1 : ℝ
  geometry : FrequencyCube d s vol
  magnitudes : Coefficients vol mass l1
  inversion : amp ≤ l1
  derivative : slope ≤ s * l1

variable {d : ℕ} {k s mass amp slope : ℝ}

/-- Use the indicator and the norm of the restricted Fourier transform.
The measure and the frequency space may vary between packets. -/
def Packet.ofL2 {C : Type} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (one a : C) (cube : FrequencyCube d s (‖one‖ ^ 2))
    (parseval : ‖a‖ ^ 2 ≤ mass) (inv : amp ≤ ⟪one, a⟫)
    (der : slope ≤ s * ⟪one, a⟫) : Packet d s mass amp slope where
  vol := ‖one‖ ^ 2
  l1 := ⟪one, a⟫
  geometry := cube
  magnitudes := Coefficients.ofL2 one a rfl parseval rfl
  inversion := inv
  derivative := der

def Packet.piece (p : Packet d s mass amp slope) (hs : 0 ≤ s) : FourierPiece d where
  radius := s
  vol := p.vol
  mass := mass
  l1 := p.l1
  amp := amp
  grad := slope
  radius_nn := hs
  geometry := p.geometry
  coeff := p.magnitudes
  inversion := p.inversion
  gradient := p.derivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a smooth solenoidal carrier, grad is the L² norm of the spatial
gradient. amp and slope correspond to the L∞ norms of the field and its
gradient. A packet may use the full enclosing ball even on a band. -/
structure SpatialBounds (d : ℕ) (k : ℝ) (Q : ℕ → H →L[ℝ] H)
    (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (grad : H → ℝ) where
  amp : H → ℝ
  slope : H → ℝ
  packet : ∀ i f, Q i f = 0 →
    Packet d (frequency k i) (‖f‖ ^ 2) (amp f) (slope f)
  first : ∀ i f g, Q i f = 0 → ‖B f g‖ ≤ amp f * grad g
  second : ∀ i f g, Q i g = 0 → ‖B f g‖ ≤ ‖f‖ * slope g
  support : ∀ i f, Q i f = 0 → Q (i+1) (B f f) = 0

variable {Q : ℕ → H →L[ℝ] H} {B : H →ₗ[ℝ] H →ₗ[ℝ] H} {grad : H → ℝ}

/-- A fixed real L² space for scalar magnitudes suffices for every
level. Use one i for the nonzero part of the closed ball at that level.
On the kernel of Q i, mag f is supported on that ball up to the
irrelevant zero mode. -/
def SpatialBounds.ofL2 {C : Type} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (one : ℕ → C) (mag : H → C) (a g : H → ℝ)
    (cube : ∀ i, FrequencyCube d (frequency k i) (‖one i‖ ^ 2))
    (massBound : ∀ f, ‖mag f‖ ^ 2 ≤ ‖f‖ ^ 2)
    (inv : ∀ i f, Q i f = 0 → a f ≤ ⟪one i, mag f⟫)
    (der : ∀ i f, Q i f = 0 → g f ≤ frequency k i * ⟪one i, mag f⟫)
    (left : ∀ f h, ‖B f h‖ ≤ a f * grad h)
    (right : ∀ f h, ‖B f h‖ ≤ ‖f‖ * g h)
    (supp : ∀ i f, Q i f = 0 → Q (i+1) (B f f) = 0) :
    SpatialBounds d k Q B grad where
  amp := a
  slope := g
  packet := fun i f hf =>
    Packet.ofL2 (one i) (mag f) (cube i) (massBound f) (inv i f hf) (der i f hf)
  first := fun _ f h _ => left f h
  second := fun _ f h _ => right f h
  support := supp

/-- The residual of an orthogonal mask belongs to its kernel. -/
theorem mask_residual (P : H →L[ℝ] H)
    (ho : ∀ a b, ⟪P a, P b⟫ = ⟪P a, b⟫) (u : H) :
    P (u - P u) = 0 := by
  have he : ‖P (u - P u)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ho, inner_sub_right, ho, sub_self]
  have h := congrArg Real.sqrt he
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_eq_zero] at h

theorem mask_fixed (P : H →L[ℝ] H)
    (ho : ∀ a b, ⟪P a, P b⟫ = ⟪P a, b⟫) (u : H) :
    P (P u) = P u := by
  have h := mask_residual P ho u
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem mask_perp (P : H →L[ℝ] H)
    (ho : ∀ a b, ⟪P a, P b⟫ = ⟪P a, b⟫) (u : H) :
    ⟪u - P u, P u⟫ = 0 := by
  rw [real_inner_comm, inner_sub_right, ho, sub_self]

theorem mask_mass (P : H →L[ℝ] H)
    (ho : ∀ a b, ⟪P a, P b⟫ = ⟪P a, b⟫) (u : H) :
    ‖u - P u‖ ^ 2 = ‖u‖ ^ 2 - ‖P u‖ ^ 2 := by
  have h := norm_add_sq_real (u - P u) (P u)
  rw [sub_add_cancel, mask_perp P ho] at h
  linarith only [h]

theorem band_kernel (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (hn : ∀ i a, Q (i+1) (Q i a) = Q (i+1) a) (j : ℕ) (u : H) :
    Q (j+1) (Q j u - Q (j+1) u) = 0 := by
  rw [map_sub, hn, mask_fixed _ (ho (j+1)), sub_self]

theorem band_mass (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (hn : ∀ i a, Q (i+1) (Q i a) = Q (i+1) a) (j : ℕ) (u : H) :
    ‖Q j u - Q (j+1) u‖ ^ 2 = ‖Q j u‖ ^ 2 - ‖Q (j+1) u‖ ^ 2 := by
  have h := mask_mass _ (ho (j+1)) (Q j u)
  rwa [hn] at h

/-- The measured mass of each band is a difference. The only other
mass input to the spectrum is a single bound on the current slice. -/
def SpatialBounds.spectrum (b : SpatialBounds d k Q B grad) (hk : 0 < k)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (hn : ∀ i a, Q (i+1) (Q i a) = Q (i+1) a)
    (u : H) {E : ℝ} (he : ‖u‖ ^ 2 ≤ E) (j : ℕ) :
    Spectrum d (frequency k (j+1))
      (lowerPart d k E (fun i => ‖Q i u‖ ^ 2) j)
      (Real.sqrt (frequency k (j+1) ^ d * ‖Q j u‖ ^ 2)) := by
  let ball := (b.packet 0 _ (mask_residual _ (ho 0) u)).piece (frequency_pos hk 0).le
  let band := fun i : ℕ =>
    (b.packet (i+1) _ (band_kernel ho hn i u)).piece (frequency_pos hk (i+1)).le
  refine Spectrum.ofDyadic (E := E) j hk (fun i => ‖Q i u‖ ^ 2) ball band ?_ ?_
    (fun _ _ => rfl) ?_
  · change frequency k 0 = k
    simp [frequency]
  · change ‖u - Q 0 u‖ ^ 2 ≤ E
    rw [mask_mass _ (ho 0)]
    exact (sub_le_self _ (sq_nonneg _)).trans he
  · intro i _
    change ‖Q i u - Q (i+1) u‖ ^ 2 ≤ ‖Q i u‖ ^ 2
    rw [band_mass ho hn]
    exact sub_le_self _ (sq_nonneg _)

/-- Accumulate a restricted first argument by adding one annular piece.
No estimate on the norm of the sum of coefficients is needed. -/
theorem SpatialBounds.first_sum (b : SpatialBounds d k Q B grad)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (hn : ∀ i a, Q (i+1) (Q i a) = Q (i+1) a)
    (u z : H) (j : ℕ) :
    ‖B (u - Q j u) z‖ ≤
      (b.amp (u - Q 0 u) + ∑ i ∈ Finset.range j, b.amp (Q i u - Q (i+1) u)) * grad z := by
  induction j with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using
      b.first 0 (u - Q 0 u) z (mask_residual _ (ho 0) u)
  | succ j ih =>
    rw [← sub_add_sub_cancel u (Q j u) (Q (j+1) u), map_add, LinearMap.add_apply,
      Finset.sum_range_succ, ← add_assoc, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ih (b.first (j+1) _ z (band_kernel ho hn j u)))

theorem SpatialBounds.second_sum (b : SpatialBounds d k Q B grad)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (hn : ∀ i a, Q (i+1) (Q i a) = Q (i+1) a)
    (u f : H) (j : ℕ) :
    ‖B f (u - Q j u)‖ ≤
      ‖f‖ * (b.slope (u - Q 0 u) +
        ∑ i ∈ Finset.range j, b.slope (Q i u - Q (i+1) u)) := by
  induction j with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using
      b.second 0 f (u - Q 0 u) (mask_residual _ (ho 0) u)
  | succ j ih =>
    rw [← sub_add_sub_cancel u (Q j u) (Q (j+1) u), map_add,
      Finset.sum_range_succ, ← add_assoc, mul_add]
    exact (norm_add_le _ _).trans (add_le_add ih (b.second (j+1) f _ (band_kernel ho hn j u)))

end MMSMPhysical.TotalAction.Realize.R05.Compact
end
