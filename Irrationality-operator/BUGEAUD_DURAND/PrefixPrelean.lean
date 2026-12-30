import BUGEAUD_DURAND.ApproxReceiver
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Prefix prelean round. Prepared source only, not submitted.
The integer hit family is explicit. The weighted collision estimate is a
definition of an OPEN arithmetic obligation, never an asserted theorem. -/

namespace BugeaudDurand.Prefix

open scoped BigOperators

abbrev Word (m : ℕ) := Fin m → Bool

/-- Left endpoint numerator in base three. -/
def ternaryNumerator {m : ℕ} (a : Word m) : ℕ :=
  ∑ i : Fin m, if a i then 2 * 3 ^ (m - 1 - i.val) else 0

def restrictWord {h m : ℕ} (hh : h ≤ m) (a : Word m) : Word h :=
  fun i => a (Fin.castLE hh i)

theorem BD_restrict_comp {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (a : Word m) :
    restrictWord hh (restrictWord hk a) = restrictWord (hh.trans hk) a := by
  funext i
  rfl

theorem BD_restrict_self {m : ℕ} (a : Word m) :
    restrictWord (le_rfl : m ≤ m) a = a := by
  funext i
  rfl

/-- All fine words extending a given prefix. -/
noncomputable def extensions {h m : ℕ} (hh : h ≤ m) (w : Word h) :
    Finset (Word m) := by
  classical
  exact Finset.univ.filter (fun a => restrictWord hh a = w)

theorem BD_mem_extensions {h m : ℕ} (hh : h ≤ m) (w : Word h) (a : Word m) :
    a ∈ extensions hh w ↔ restrictWord hh a = w := by
  classical
  simp [extensions]

/-- Exact q,p pairs, using the integer residual near the cylinder endpoint.
For q ≥ Q > 0 and sufficiently fine scales the relevant p lies in [0,q]. -/
noncomputable def hitPairs {m : ℕ} (Q c : ℕ) (a : Word m) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Ico Q (2 * Q)).product (Finset.range (2 * Q + 1))).filter
    (fun qp => qp.2 ≤ qp.1 ∧ Nat.Coprime qp.2 qp.1 ∧
      |(qp.1 : ℤ) * (ternaryNumerator a : ℤ) - (3 : ℤ)^m * (qp.2 : ℤ)| ≤
        (c : ℤ) * (qp.1 : ℤ))

noncomputable def hitMultiplicity {m : ℕ} (Q c : ℕ) (a : Word m) : ℕ :=
  (hitPairs Q c a).card

/-- The arithmetic cross-product identity behind rational separation. -/
theorem BD_cross_identity (M a p₁ p₂ q₁ q₂ : ℤ) :
    M * (p₁ * q₂ - p₂ * q₁) =
      q₁ * (q₂ * a - M * p₂) - q₂ * (q₁ * a - M * p₁) := by ring

/-- Two hits in one cylinder with sufficiently small residual have the same
rational value. Coprimality uniqueness is a separate next bridge. -/
theorem BD_cross_unique (M a p₁ p₂ q₁ q₂ c : ℤ)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hc : 0 ≤ c)
    (hscale : 2*c*q₁*q₂ < M)
    (h₁ : |q₁*a - M*p₁| ≤ c*q₁) (h₂ : |q₂*a - M*p₂| ≤ c*q₂) :
    p₁*q₂ = p₂*q₁ := by
  have hM : 0 < M :=
    (show 0 ≤ 2*c*q₁*q₂ from
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) hq₁) hq₂).trans_lt hscale
  have hbound : |M * (p₁*q₂-p₂*q₁)| ≤ 2*c*q₁*q₂ := by
    calc
      _ = |q₁*(q₂*a-M*p₂)-q₂*(q₁*a-M*p₁)| := by
        rw [BD_cross_identity]
      _ ≤ |q₁*(q₂*a-M*p₂)| + |q₂*(q₁*a-M*p₁)| := abs_sub _ _
      _ = q₁*|q₂*a-M*p₂| + q₂*|q₁*a-M*p₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq₁, abs_of_nonneg hq₂]
      _ ≤ q₁*(c*q₂) + q₂*(c*q₁) :=
        add_le_add (mul_le_mul_of_nonneg_left h₂ hq₁)
          (mul_le_mul_of_nonneg_left h₁ hq₂)
      _ = 2*c*q₁*q₂ := by ring
  by_contra hn
  have hu : (1 : ℤ) ≤ |p₁*q₂-p₂*q₁| := by
    have hp : 0 < |p₁*q₂-p₂*q₁| := abs_pos.mpr (sub_ne_zero.mpr hn)
    omega
  have hl : M ≤ |M*(p₁*q₂-p₂*q₁)| := by
    rw [abs_mul, abs_of_pos hM]
    simpa using mul_le_mul_of_nonneg_left hu hM.le
  exact (not_le_of_gt hscale) (hl.trans hbound)

/-- Generic finite prefix mass. In the application W = hitMultiplicity. -/
noncomputable def prefixMass {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (w : Word h) : ℕ :=
  ∑ a ∈ extensions hh w, W a

theorem BD_prefix_partition {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (W : Word m → ℕ) (w : Word h) :
    prefixMass (hh.trans hk) W w =
      ∑ v ∈ extensions hh w, prefixMass hk W v := by
  classical
  let S := extensions (hh.trans hk) w
  let T := extensions hh w
  have hmap : ∀ a ∈ S, restrictWord hk a ∈ T := by
    intro a ha
    apply (BD_mem_extensions hh w _).mpr
    rw [BD_restrict_comp]
    exact (BD_mem_extensions (hh.trans hk) w a).mp ha
  change (∑ a ∈ S, W a) = ∑ v ∈ T, ∑ a ∈ extensions hk v, W a
  calc
    _ = ∑ v ∈ T, ∑ a ∈ S.filter (fun a => restrictWord hk a = v), W a :=
      (Finset.sum_fiberwise_of_maps_to (g := restrictWord hk) hmap W).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      have hv' : restrictWord hh v = w := (BD_mem_extensions hh w v).mp hv
      have heq : S.filter (fun a => restrictWord hk a = v) = extensions hk v := by
        ext a
        simp only [Finset.mem_filter, BD_mem_extensions, S]
        constructor
        · exact fun ha => ha.2
        · intro ha
          refine ⟨?_, ha⟩
          rw [← BD_restrict_comp hh hk a, ha, hv']
      rw [heq]

theorem BD_prefix_terminal {m : ℕ} (W : Word m → ℕ) (w : Word m) :
    prefixMass (le_rfl : m ≤ m) W w = W w := by
  classical
  have heq : extensions (le_rfl : m ≤ m) w = {w} := by
    ext a
    simp [BD_mem_extensions, BD_restrict_self]
  simp [prefixMass, heq]

/-- Ordered collision count at intermediate prefix depth. -/
noncomputable def collisionCount {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (W : Word m → ℕ) (w : Word h) : ℕ :=
  ∑ v ∈ extensions hh w, (prefixMass hk W v)^2

/-- Universal unweighted collision bound, a baseline not WX-B3. -/
theorem BD_collision_le_mass_sq {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (W : Word m → ℕ) (w : Word h) :
    collisionCount hh hk W w ≤ (prefixMass (hh.trans hk) W w)^2 := by
  classical
  have hs := BD_prefix_partition hh hk W w
  unfold collisionCount
  calc
    _ ≤ ∑ v ∈ extensions hh w,
        prefixMass hk W v * prefixMass (hh.trans hk) W w := by
      apply Finset.sum_le_sum
      intro v hv
      rw [pow_two]
      apply Nat.mul_le_mul_left
      rw [hs]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
    _ = _ := by rw [← Finset.sum_mul, ← hs, pow_two]

/-- Collision count at any index; outside the legitimate prefix interval it is zero. -/
noncomputable def collisionAt {h m : ℕ} (W : Word m → ℕ) (w : Word h)
    (k : ℕ) : ℕ :=
  if hh : h ≤ k then
    if hk : k ≤ m then collisionCount hh hk W w else 0
  else 0

/-- The literal local quadratic count estimate needed by the energy fusion.
A named Prop only. The arithmetic work is to instantiate it uniformly with
W = hitMultiplicity Q c and scales m ~ t log_3 Q. -/
def LocalCollisionEstimate {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (w : Word h) (u K : ℝ) : Prop :=
  0 < prefixMass hh W w ∧
  (∑ k ∈ Finset.Icc h m,
      (3 : ℝ) ^ (u * ((k - h : ℕ) : ℝ)) * (collisionAt W w k : ℝ)) ≤
        K * (prefixMass hh W w : ℝ)^2

#print axioms BD_restrict_comp
#print axioms BD_cross_identity
#print axioms BD_cross_unique
#print axioms BD_prefix_partition
#print axioms BD_prefix_terminal
#print axioms BD_collision_le_mass_sq

end BugeaudDurand.Prefix
