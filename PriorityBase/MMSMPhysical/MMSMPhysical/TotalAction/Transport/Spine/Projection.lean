import MMSMPhysical.TotalAction.Transport.Spine.Trace
import MMSMPhysical.TotalAction.Transport.Spine.Pairing
import MMSMPhysical.TotalAction.Transport.Spine.Interaction
import MMSMPhysical.TotalAction.Transport.Spine.Bottom
import MMSMPhysical.TotalAction.Transport.Spine.Moments
import MMSMPhysical.TotalAction.Transport.Spine.Decay

/-! BX37–40. Freeze each projection on the full observation interval.
The direct strip retains the signed pairings. A separate construction
via the scalar inequality is available at the same mass and rate. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ν T k : ℝ} {e A R : ℝ → ℝ} {d : ℕ}

/-- (78) with an actual time derivative on the left. This local version
uses only weak testing, two adjacent projections, and one spatial slice.
It is independent of terminal moments, eligibility and lifetime. -/
theorem WeakFlow.r05 {u F : ℝ → H} {q L M r : ℝ}
    (x : WeakFlow H u F T) (hr : r ∈ Ioo (0 : ℝ) T)
    (P Q : H →L[ℝ] H) (ho : ∀ a b, ⟪Q a, Q b⟫ = ⟪Q a, b⟫)
    (nest : Q (P (u r)) = Q (u r))
    (s : Interaction ν q L M (u r) (F r) (P (u r)) (Q (u r)))
    (hq : 0 < q) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    let Y := fun t => ‖Q (u t)‖ ^ 2
    let z := ‖P (u r)‖ ^ 2
    HasDerivAt Y (2 * ⟪Q (u r), F r⟫) r ∧
      deriv Y r / 2 + ν * q ^ 2 * Y r ≤ 1 / 2 * q * (L + M) * Real.sqrt (Y r * z) ∧
      1 / 2 * q * (L + M) * Real.sqrt (Y r * z) ≤ capacity q (Y r) z (L + M) := by
  have h := x.masked Q ho hr
  have hy := mask_contract Q ho (P (u r))
  rw [nest] at hy
  refine ⟨h, ?_, half_le_capacity hq.le (add_nonneg hl hm) (sq_nonneg _) hy⟩
  rw [h.deriv]
  exact s.rate hq hl hm

def lowerPart (d : ℕ) (k E : ℝ) (Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (k ^ d * E) +
    ∑ i ∈ Finset.range j, Real.sqrt (frequency k (i+1) ^ d * Y i)

lemma lower_nn (d : ℕ) (k E : ℝ) (Y : ℕ → ℝ) (j : ℕ) :
    0 ≤ lowerPart d k E Y j :=
  add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)

lemma split_envelope (d : ℕ) (k E : ℝ) (Y : ℕ → ℝ) (j : ℕ) :
    envelope d k E Y j = lowerPart d k E Y j + Real.sqrt (frequency k (j+1) ^ d * Y j) := by
  rw [envelope, lowerPart, Finset.sum_range_succ, ← add_assoc]

/-- At fixed T, the mask family is independent of the time argument r.
The spectral moment E in Moments is the terminal energy here. -/
structure Cutoff (x : Tested H ν T e A R) (d : ℕ) (k : ℝ) where
  P : ℕ → H →L[ℝ] H
  orth : ∀ i a b, ⟪P i a, P i b⟫ = ⟪P i a, b⟫
  nested : ∀ i a, P (i+1) (P i a) = P (i+1) a
  atLevel : ∀ j r, r ∈ Ioo (0 : ℝ) T →
    Interaction ν (frequency k (j+1))
      (lowerPart d k (e 0) (fun i => ‖P i (x.u r)‖ ^ 2) j)
      (Real.sqrt (frequency k (j+1) ^ d * ‖P j (x.u r)‖ ^ 2))
      (x.u r) (x.F r) (P j (x.u r)) (P (j+1) (x.u r))
  sameDim : ∀ j r hr, (atLevel j r hr).d = d
  moments : Moments d k (‖x.u T‖ ^ 2) (R T) (fun i => ‖P i (x.u T)‖ ^ 2)

variable {x : Tested H ν T e A R}

def Cutoff.Y (p : Cutoff x d k) (i : ℕ) (r : ℝ) : ℝ := ‖p.P i (x.u r)‖ ^ 2

def Cutoff.dY (p : Cutoff x d k) (i : ℕ) (r : ℝ) : ℝ :=
  2 * ⟪p.P i (x.u r), x.F r⟫

theorem Cutoff.nesting (p : Cutoff x d k) (j : ℕ) (r : ℝ) : p.Y (j+1) r ≤ p.Y j r := by
  have h := mask_contract (p.P (j+1)) (p.orth (j+1)) (p.P j (x.u r))
  rw [p.nested] at h
  exact h

theorem Cutoff.derivative (p : Cutoff x d k) (j : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) T) : HasDerivAt (p.Y j) (p.dY j r) r :=
  x.weak.masked (p.P j) (p.orth j) hr

/-- (78) for all interior times at an arbitrary fixed positive scale. -/
theorem Cutoff.rate (p : Cutoff x d k) (hk : 0 < k) (j : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) T) :
    p.dY (j+1) r / 2 + ν * frequency k (j+1) ^ 2 * p.Y (j+1) r ≤
      1 / 2 * frequency k (j+1) * envelope d k (e 0) (fun i => p.Y i r) j *
        Real.sqrt (p.Y (j+1) r * p.Y j r) := by
  rw [split_envelope]
  exact (p.atLevel j r hr).rate (frequency_pos hk _) (lower_nn _ _ _ _ _) (Real.sqrt_nonneg _)

def Cutoff.physical (p : Cutoff x d k) (hk : 0 < k) (j : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) T) :
    Pairings ν (frequency k (j+1)) (p.Y (j+1) r) (p.Y j r) (p.dY (j+1) r)
      (envelope d k (e 0) (fun i => p.Y i r) j) := by
  rw [split_envelope]
  exact (p.atLevel j r hr).pairings (frequency_pos hk _) (lower_nn _ _ _ _ _) (Real.sqrt_nonneg _)

def Cutoff.comparison (p : Cutoff x d k) (hv : 0 < ν) (hk : 0 < k) (j : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) T) :
    Pairings ν (frequency k (j+1)) (p.Y (j+1) r) (p.Y j r) (p.dY (j+1) r)
      (envelope d k (e 0) (fun i => p.Y i r) j) :=
  ofRate hv (frequency_pos hk _).le
    (by rw [split_envelope]; exact add_nonneg (lower_nn _ _ _ _ _) (Real.sqrt_nonneg _))
    (sq_nonneg _) (p.nesting j r) (p.rate hk j hr)

/-- The physical construction of (95) already works at every fixed k.
No bottom estimate and no smallness premise occur in this constructor. -/
def Cutoff.strip (p : Cutoff x d k) (hv : 0 < ν) (ht : 0 < T) (hk : 0 < k) :
    Strip d ν (e 0) T k (R T) where
  Y := p.Y
  dY := p.dY
  trunc := p.moments.trunc
  nn := fun _ _ _ => sq_nonneg _
  energy := fun r hr => (mask_contract (p.P 0) (p.orth 0) _).trans (x.energy hv r hr)
  masks := fun j r _ => p.nesting j r
  con := fun i => ((p.P i).continuous.comp_continuousOn x.weak.continuous).norm.pow 2
  diff := fun j _ hr => p.derivative j hr
  pairing := fun j _ hr => p.physical hk j hr
  trunc_nonneg := p.moments.trunc_nonneg
  trunc_mono := p.moments.trunc_mono
  ball := p.moments.ball.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (x.energy hv T ⟨ht.le, le_rfl⟩) le_rfl) (pow_nonneg hk.le _))
  shell := p.moments.shell
  exhaustion := p.moments.exhaustion

theorem Cutoff.fast (p : Cutoff x d k) (hv : 0 < ν) (ht : 0 < T) (hk : 0 < k) :
    Fast (p.strip hv ht hk) :=
  fun j _ hr => p.rate hk j hr

def Cutoff.HasBottom (p : Cutoff x d k) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) T, Nonempty
    (Bottom d k (e 0) (x.u r) (p.P 0 (x.u r)) (x.lap r) (x.transport r))

theorem Cutoff.base (p : Cutoff x d k) (hb : p.HasBottom) (hd : 3 ≤ d)
    (hv : 0 < ν) (ht : 0 < T) (hk : 0 < k)
    (hs : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt (e 0) ≤ epsilon d * ν) :
    BaseRate (p.strip hv ht hk) := by
  intro r hr
  obtain ⟨a⟩ := hb r hr
  have he := x.energy hv r (Ioo_subset_Icc_self hr)
  have h := a.rate hd hv hk he ((mask_contract (p.P 0) (p.orth 0) _).trans he) hs
  rw [← x.equation r hr] at h
  exact h

theorem Cutoff.bound (p : Cutoff x d (radius d ν T)) (hb : p.HasBottom) (hd : 3 ≤ d)
    (hv : 0 < ν) (ht : 0 < T) (hel : Eligible d ν (e 0) T) :
    0 ≤ R T ∧ R T ≤ radius d ν T ^ (d-1) * (improved d * e 0) := by
  have hk := radius_pos d hv ht
  have he := x.trace.energy 0 ⟨le_rfl, ht.le⟩
  refine ⟨p.moments.trunc_nonneg.trans (ge_of_tendsto p.moments.exhaustion
    (Eventually.of_forall fun n => p.moments.trunc_mono (Nat.zero_le n))), ?_⟩
  exact terminal (p.strip hv ht hk) hd hv he ht hk (radius_eq d hv ht) hel
    (p.fast hv ht hk) (p.base hb hd hv ht hk hel)

end MMSMPhysical.TotalAction.Realize.R05
end
