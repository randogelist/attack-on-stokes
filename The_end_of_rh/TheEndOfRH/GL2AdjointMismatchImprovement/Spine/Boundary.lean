import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Core

/-!
BX02. Dirichlet expansions, pole data, and a general Wiener–Ikehara
implication are the analytic inputs. The products may initially have zeros
at any nonzero ordinate. Positivity excludes them before applying the
Tauberian theorem. The averages still include all prime powers.
-/

set_option autoImplicit false
noncomputable section

namespace GL2Improvement
open Filter
open scoped Topology

namespace Boundary

/-- Index n denotes the positive integer n+1. -/
def partialMean (c : ℕ → ℝ) (X : ℝ) : ℝ :=
  (∑ n ∈ Finset.range ⌊X⌋₊, c n) / X

def Expansion (c : ℕ → ℝ) (H : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re →
    HasSum (fun n : ℕ => (c n : ℂ) *
      Complex.exp (-s * (Real.log ((n : ℝ) + 1) : ℂ))) (H s)

def edge (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I

/-- The remainder continues analytically across 1+it. For a negative
logarithmic derivative the residue at a zero is minus its order. -/
def PoleAt (H : ℂ → ℂ) (t r : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g (edge t) ∧
    ∀ᶠ z in 𝓝 (edge t), 1 < z.re → H z = (r : ℂ) / (z - edge t) + g z

/-- The Tauberian theorem as a general input for nonnegative series. -/
def WienerIkehara : Prop :=
  ∀ (c : ℕ → ℝ) (H : ℂ → ℂ) (m : ℝ),
    (∀ n, 0 ≤ c n) → Expansion c H → 0 < m →
    PoleAt H 0 m → (∀ t : ℝ, t ≠ 0 → PoleAt H t 0) →
    Tendsto (partialMean c) atTop (𝓝 m)

theorem PoleAt.radial {H : ℂ → ℂ} {t r : ℝ} (h : PoleAt H t r) :
    Tendsto (fun u : ℝ => u * (H (edge t + (u : ℂ))).re) (𝓝[>] 0) (𝓝 r) := by
  obtain ⟨g, hg, he⟩ := h
  have hu : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun u : ℝ => edge t + (u : ℂ)) (𝓝[>] 0) (𝓝 (edge t)) := by
    have hc : ContinuousAt (fun u : ℝ => edge t + (u : ℂ)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  have hr : Tendsto (fun u : ℝ => (g (edge t + (u : ℂ))).re) (𝓝[>] 0)
      (𝓝 (g (edge t)).re) :=
    (Complex.continuous_re.tendsto _).comp (hg.continuousAt.tendsto.comp hz)
  have hlim : Tendsto (fun u : ℝ => r + u * (g (edge t + (u : ℂ))).re)
      (𝓝[>] 0) (𝓝 r) := by
    simpa using (hu.mul hr).const_add r
  apply hlim.congr'
  filter_upwards [hz.eventually he, self_mem_nhdsWithin] with u hu' hpos
  have hp : 0 < u := hpos
  have hz' : 1 < (edge t + (u : ℂ)).re := by simpa [edge] using hp
  rw [hu' hz', add_sub_cancel_left, Complex.add_re, ← Complex.ofReal_div,
    Complex.ofReal_re, mul_add]
  rw [mul_div_cancel₀ r hp.ne']

def sqTrace {ι : Type*} (f : ι → ℝ) : ι → ℝ := fun a => f a * f a

variable {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {f : ι → ℝ} {m : ℕ}

/-- The real-part expansion is included explicitly. Both expansions
are required only in the open half-plane of absolute convergence. -/
structure SeriesFor (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) (f : ι → ℝ) (m : ℕ) where
  coeff : ℕ → ℝ
  H : ℂ → ℂ
  order : ℝ → ℕ
  nonneg : ∀ n, 0 ≤ coeff n
  expansion : Expansion coeff H
  cosine : ∀ u : ℝ, 0 < u → ∀ t : ℝ,
    HasSum (fun n : ℕ => coeff n / ((n : ℝ) + 1) ^ (1 + u) *
      Real.cos (t * Real.log ((n : ℝ) + 1))) (H (edge t + (u : ℂ))).re
  origin : PoleAt H 0 (m : ℝ)
  other : ∀ t : ℝ, t ≠ 0 → PoleAt H t (-(order t : ℝ))
  cutoff : ∀ᶠ X in atTop, partialMean coeff X = M X (sqTrace f)

section
variable (S : SeriesFor M f m)

theorem SeriesFor.positive (u : ℝ) (hu : 0 < u) (t : ℝ) :
    0 ≤ 3 * (S.H (edge 0 + (u : ℂ))).re +
      4 * (S.H (edge t + (u : ℂ))).re + (S.H (edge (2*t) + (u : ℂ))).re := by
  have hs := (((S.cosine u hu 0).mul_left (3 : ℝ)).add
    ((S.cosine u hu t).mul_left (4 : ℝ))).add (S.cosine u hu (2*t))
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro n
  let w := S.coeff n / ((n : ℝ) + 1) ^ (1 + u)
  have hw : 0 ≤ w := div_nonneg (S.nonneg n) (by positivity)
  let a := Real.log ((n : ℝ) + 1)
  change 0 ≤ 3 * (w * Real.cos (0 * a)) + 4 * (w * Real.cos (t * a)) +
    w * Real.cos (2*t*a)
  rw [zero_mul, Real.cos_zero, mul_assoc (2 : ℝ) t a, Real.cos_two_mul]
  calc
    0 ≤ 2 * w * (1 + Real.cos (t*a))^2 :=
      mul_nonneg (mul_nonneg (by norm_num) hw) (sq_nonneg _)
    _ = _ := by ring

/-- The classical 3,4,1 argument, retaining the order at 2t. -/
theorem SeriesFor.order_bound (t : ℝ) (ht : t ≠ 0) :
    4 * S.order t + S.order (2*t) ≤ 3 * m := by
  have h2t : 2*t ≠ 0 := mul_ne_zero (by norm_num) ht
  have hlim := ((S.origin.radial.const_mul (3 : ℝ)).add
    ((S.other t ht).radial.const_mul (4 : ℝ))).add (S.other (2*t) h2t).radial
  have h : 0 ≤ 3 * (m : ℝ) + 4 * (-(S.order t : ℝ)) + (-(S.order (2*t) : ℝ)) := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : 0 < u := hu
    calc
      0 ≤ u * (3 * (S.H (edge 0 + (u : ℂ))).re +
          4 * (S.H (edge t + (u : ℂ))).re + (S.H (edge (2*t) + (u : ℂ))).re) :=
        mul_nonneg hp.le (S.positive u hp t)
      _ = _ := by ring
  have h' : 4 * (S.order t : ℝ) + (S.order (2*t) : ℝ) ≤ 3 * (m : ℝ) := by
    linarith
  exact_mod_cast h'

theorem SeriesFor.mean (wi : WienerIkehara) (hm : 0 < m)
    (hz : ∀ t : ℝ, t ≠ 0 → S.order t = 0) :
    Tendsto (fun X => M X (sqTrace f)) atTop (𝓝 (m : ℝ)) := by
  have hregular : ∀ t : ℝ, t ≠ 0 → PoleAt S.H t 0 := by
    intro t ht
    simpa only [hz t ht, Nat.cast_zero, neg_zero] using S.other t ht
  exact (wi S.coeff S.H (m : ℝ) S.nonneg S.expansion (by exact_mod_cast hm)
    S.origin hregular).congr' S.cutoff
end

theorem polarization (L : (ι → ℝ) →ₗ[ℝ] ℝ) (a b : ι → ℝ) :
    (L (sqTrace (a+b)) - L (sqTrace a) - L (sqTrace b)) / 2 =
      L (fun k => a k * b k) := by
  have hs : sqTrace (a+b) = sqTrace a + sqTrace b +
      (2 : ℝ) • (fun k => a k * b k) := by
    funext k
    simp only [sqTrace, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hs, map_add, map_add, map_smul, smul_eq_mul]
  ring

end Boundary

open Boundary

/-- Single and two-constituent Rankin–Selberg products. At nonzero
ordinates the two mixed factors have the same order by self-duality.
The pole orders at 1 are encoded by the indices 1 and 2. -/
structure PairingData {ι : Type*} (x y : ι → ℝ)
    (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) (sameFourth : Prop) where
  wi : WienerIkehara
  agree : ∀ i j, coincide sameFourth i j → row x y i = row x y j
  single : ∀ i, SeriesFor M (row x y i) 1
  pair : ∀ i j, ¬coincide sameFourth i j → SeriesFor M (row x y i + row x y j) 2
  mixed : ∀ i j (h : ¬coincide sameFourth i j) (t : ℝ), t ≠ 0 →
    ∃ k : ℕ, (pair i j h).order t = (single i).order t + (single j).order t + 2*k

namespace PairingData
variable {ι : Type*} {x y : ι → ℝ} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ}
  {sameFourth : Prop} (d : PairingData x y M sameFourth)

theorem single_order (i : Label) (t : ℝ) (ht : t ≠ 0) :
    (d.single i).order t = 0 := by
  have h := (d.single i).order_bound t ht
  omega

theorem pair_order (i j : Label) (h : ¬coincide sameFourth i j) (t : ℝ) (ht : t ≠ 0) :
    (d.pair i j h).order t = 0 := by
  obtain ⟨k, hk⟩ := d.mixed i j h t ht
  rw [d.single_order i t ht, d.single_order j t ht] at hk
  have hbound := (d.pair i j h).order_bound t ht
  omega

include d in
theorem diagonal (i : Label) :
    Tendsto (fun X => M X (sqTrace (row x y i))) atTop (𝓝 1) := by
  simpa only [Nat.cast_one] using (d.single i).mean d.wi (by decide) (d.single_order i)

include d in
theorem gram : GramAt M x y sameFourth := by
  classical
  intro i j
  by_cases h : coincide sameFourth i j
  · rw [target, if_pos h, d.agree i j h]
    exact d.diagonal j
  · rw [target, if_neg h]
    have hsum := (d.pair i j h).mean d.wi (by decide) (d.pair_order i j h)
    have hlim := ((hsum.sub (d.diagonal i)).sub (d.diagonal j)).div_const (2 : ℝ)
    rw [show (((2 : ℕ) : ℝ) - 1 - 1) / 2 = 0 by norm_num] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun X => polarization (M X) (row x y i) (row x y j)

end PairingData

variable {ι : Type*} {x y : ι → ℝ} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {s : Prop}

/-- Difference of partial sums normalized by (β−α)X.
When α is zero the lower term vanishes regardless of M 0. -/
def intervalMean (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) (α β : ℝ) (X : ℝ) :
    (ι → ℝ) →ₗ[ℝ] ℝ :=
  (β - α)⁻¹ • (β • M (β*X) - α • M (α*X))

theorem GramAt.interval (g : GramAt M x y s) {α β : ℝ} (ha : 0 ≤ α) (hab : α < β) :
    GramAt (intervalMean M α β) x y s := by
  intro i j
  let f := fun a => row x y i a * row x y j a
  have hscale (c : ℝ) (hc : 0 ≤ c) :
      Tendsto (fun X => c * M (c * X) f) atTop (𝓝 (c * target s i j)) := by
    rcases hc.eq_or_lt with h | h
    · subst c
      simp only [zero_mul]
      exact tendsto_const_nhds
    · have htop : Tendsto (fun X : ℝ => c * X) atTop atTop :=
        tendsto_id.const_mul_atTop h
      exact ((g i j).comp htop).const_mul c
  have hlim := ((hscale β (ha.trans hab.le)).sub (hscale α ha)).const_mul (β - α)⁻¹
  have heq : (β - α)⁻¹ * (β * target s i j - α * target s i j) = target s i j := by
    rw [← sub_mul, ← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul]
  rw [heq] at hlim
  simpa only [intervalMean, LinearMap.smul_apply, LinearMap.sub_apply,
    smul_eq_mul, f] using hlim

end GL2Improvement
end
