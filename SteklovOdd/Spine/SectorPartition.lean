import Spine.CutTools
import Spine.Lower
import Spine.TraceMoments
import Spine.PeriodDensity
import Mathlib.Data.Fintype.BigOperators

/-! Sums over one moving partition and the reflected local estimate. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {k : ℕ} {X : ℝ → ℝ} {q T : ℝ}

/-- The moving intervals telescope to a full period, irrespective of the
starting point of the partition. -/
theorem sum_cut_integrals (hX : ∀ t, X (t + ((k : ℝ) + 1) * q) = X t + T)
    {g : ℝ → ℝ} (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hp : Function.Periodic g T) (z : ℝ) :
    (∑ i : Fin (k + 1), ∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
      g x) = ∫ x in (0 : ℝ)..T, g x := by
  let a : ℕ → ℝ := fun i => X (z + (i : ℝ) * q)
  have he (i : ℕ) : a (i + 1) = X (z + (i : ℝ) * q + q) := by
    unfold a
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := k + 1)
    (fun i _ => hi (a i) (a (i + 1)))
  rw [← Fin.sum_univ_eq_sum_range] at h
  have ha : a 0 = X z := by simp [a]
  have hb : a (k + 1) = X z + T := by
    unfold a
    rw [Nat.cast_add, Nat.cast_one, hX]
  rw [ha, hb, hp.intervalIntegral_add_eq (X z) 0, zero_add] at h
  simp only [he] at h
  exact h

/-- A single angular energy density for each polynomial. Its integral gives
the literal Fourier energy. The last condition is the reflected first-mode
inequality, only on proper subarcs with vanishing weighted mean. -/
def ReflectedBound (ρ F : ℝ → ℝ) (p : TrigPoly) : Prop :=
  ∃ e : ℝ → ℝ, (∀ a b, IntervalIntegrable e volume a b) ∧
    Function.Periodic e (2 * Real.pi) ∧ (∀ x, 0 ≤ e x) ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, e x) = dirichletEnergy p ∧
    ∀ a b t : ℝ, a < b → b < a + 2 * Real.pi → t ∈ Set.Icc (0 : ℝ) 1 →
      (∫ x in a..b, ρ x) = (b - a) * t →
      (∫ x in a..b, ρ x * trigEval p x) = 0 →
      (∫ x in a..b, ρ x * (trigEval p x) ^ 2) ≤
        ((b - a) * F t / Real.pi) * ∫ x in a..b, e x

/-- Only one local inequality is required per selected interval. The two
global sums in SectorEstimate follow from periodic integration. -/
theorem sectorEstimate_of_cuts {Γ : Set ℝ} {ρ F : ℝ → ℝ} {p : TrigPoly}
    {d s : ℝ} (hk : 0 < k) (hq : 0 < q)
    (hx : StrictMono X) (hX : ∀ t, X (t + ((k : ℝ) + 1) * q) = X t + 2 * Real.pi)
    (hcost : ∀ y : ℝ, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ x in X y..X (y + q), ρ x) = (X (y + q) - X y) * t ∧
      (X (y + q) - X y) * (d + s * t) = q)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≤ d + s * t)
    (hi : ∀ a b, IntervalIntegrable (fun x => ρ x * (trigEval p x) ^ 2) volume a b)
    (hp : Function.Periodic (fun x => ρ x * (trigEval p x) ^ 2) (2 * Real.pi))
    (hm : (∫ x in (0 : ℝ)..2 * Real.pi, ρ x * (trigEval p x) ^ 2) = bdryL2 Γ p)
    (hr : ReflectedBound ρ F p) (z : ℝ)
    (hz : ∀ i : Fin (k + 1),
      (∫ x in X (z + (i.val : ℝ) * q)..X (z + (i.val : ℝ) * q + q),
        ρ x * trigEval p x) = 0) :
    SectorEstimate (k + 1) Γ p F q := by
  obtain ⟨e, hei, hep, hen, het, hel⟩ := hr
  let y (i : Fin (k + 1)) := z + (i.val : ℝ) * q
  have hab (i : Fin (k + 1)) := hx (lt_add_of_pos_right (y i) hq)
  have hlen (i : Fin (k + 1)) : X (y i + q) < X (y i) + 2 * Real.pi := by
    rw [← hX]
    apply hx
    apply add_lt_add_right
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [add_mul, one_mul]
    exact lt_add_of_pos_left _ (mul_pos hk' hq)
  choose t ht hmass heq using fun i => hcost (y i)
  refine ⟨fun i => X (y i + q) - X (y i), t,
    fun i => ∫ x in X (y i)..X (y i + q), ρ x * (trigEval p x) ^ 2,
    fun i => ∫ x in X (y i)..X (y i + q), e x,
    ((sum_cut_integrals hX hi hp z).trans hm).symm,
    ((sum_cut_integrals hX hei hep z).trans het).symm, ?_, ?_, ?_⟩
  · intro i
    exact (mul_le_mul_of_nonneg_left (hs _ (ht i)) (sub_nonneg.mpr (hab i).le)).trans
      (heq i).le
  · intro i
    exact intervalIntegral.integral_nonneg_of_forall (hab i).le hen
  · intro i
    exact hel _ _ _ (hab i) (hlen i) (ht i) (hmass i) (hz i)

end SteklovOdd
