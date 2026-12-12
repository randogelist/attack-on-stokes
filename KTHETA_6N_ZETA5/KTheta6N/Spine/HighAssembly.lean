import KTheta6N.Spine.N3HighAssembly
import KTheta6N.Spine.Finite

/-!
# Groupwise reduction for the fixed 6n high-prime coefficients

The grouping identity uses the actual pencil and its pole weights. Each
group is indexed by the set of exposed labels used in a row expansion.
The valuation assumption is on the entire sum for that set. It need not
hold for each row choice separately.

`GroupExpansion` below states the remaining class-count and valuation
claims explicitly. The implication to the three budgets is conditional.
-/

open Filter Finset Polynomial KTheta
open scoped BigOperators

namespace KTheta6N
noncomputable section

namespace HighGroups

/-- Least nonnegative representative up to sign. -/
def key (p a : ℕ) : ℕ := min (a % p) (p - a % p)

/-- High and low label counts in a specified subset. The zero class is
handled separately and never appears in the two selection polynomials. -/
def highs (p s : ℕ) (T : Finset ℕ) : ℤ :=
  ((T.filter (fun a => p < a ∧ key p a = s)).card : ℤ)

def lows (p s : ℕ) (T : Finset ℕ) : ℤ :=
  ((T.filter (fun a => a < p ∧ key p a = s)).card : ℤ)

def k (n p s : ℕ) : ℤ := highs p s (Family.poles n)

/-- Nonzero classes with at least one high label. -/
def active (n p : ℕ) : Finset ℕ :=
  (Icc 1 (p / 2)).filter (fun s => 1 ≤ k n p s)

def protectedClasses (n p : ℕ) : Finset ℕ :=
  (active n p).filter (fun s => s ≤ n)

def unprotectedClasses (n p : ℕ) : Finset ℕ :=
  (active n p).filter (fun s => n < s)

/-- Low-only nonzero classes remain in the background. -/
def exposed (n p : ℕ) : Finset ℕ :=
  (Family.poles n).filter (fun a => key p a = 0 ∨ key p a ∈ active n p)

def poleRow (n : ℕ) (i : Fin (6 * n)) (a : ℕ) : Fin (6 * n) → ℚ[X] :=
  fun j => C (Family.residue n a) * Apery.poleValue a *
    C (Family.node a ^ i.val) * C (Family.node a ^ j.val)

def labels (n p : ℕ) : Finset (Option ℕ) :=
  insert none ((exposed n p).image some)

/-- The background is the full pencil minus exactly the exposed pole rows. -/
def component (n p : ℕ) (i : Fin (6 * n)) : Option ℕ → (Fin (6 * n) → ℚ[X])
  | none => Family.pencil n i - ∑ a ∈ exposed n p, poleRow n i a
  | some a => poleRow n i a

theorem component_sum (n p : ℕ) (i : Fin (6 * n)) :
    (∑ c ∈ labels n p, component n p i c) = Family.pencil n i := by
  have hn : (none : Option ℕ) ∉ (exposed n p).image some := by simp
  rw [labels, Finset.sum_insert hn, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  simp only [component, sub_add_cancel]

def choices (n p : ℕ) : Finset (Fin (6 * n) → Option ℕ) :=
  Fintype.piFinset (fun _ : Fin (6 * n) => labels n p)

def selected (n p : ℕ) (f : Fin (6 * n) → Option ℕ) : Finset ℕ :=
  (exposed n p).filter (fun a => ∃ i, f i = some a)

def choiceDet (n p : ℕ) (f : Fin (6 * n) → Option ℕ) : ℚ[X] :=
  (Matrix.of fun i j => component n p i (f i) j).det

/-- This includes the empty set of selected labels. Any choices with a
repeated rank-one label can be left in the sum. -/
def groupTerm (n p : ℕ) (T : Finset ℕ) : ℚ[X] :=
  ∑ f ∈ (choices n p).filter (fun f => selected n p f = T), choiceDet n p f

/-- Multilinearity followed by partitioning the finite sum by selected set. -/
theorem delta_eq_sum (n p : ℕ) :
    Family.delta n = ∑ T ∈ (exposed n p).powerset, groupTerm n p T := by
  classical
  have h := (Matrix.detRowAlternating :
      (Fin (6 * n) → ℚ[X]) [⋀^Fin (6 * n)]→ₗ[ℚ[X]] ℚ[X]).toMultilinearMap.map_sum_finset
      (fun i c => component n p i c) (fun _ => labels n p)
  have he : (fun i : Fin (6 * n) => ∑ c ∈ labels n p, component n p i c) =
      Family.pencil n := funext (component_sum n p)
  rw [he] at h
  change Family.delta n = ∑ f ∈ choices n p, choiceDet n p f at h
  have hm : ∀ f ∈ choices n p, selected n p f ∈ (exposed n p).powerset := by
    intro f _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  exact h.trans (Finset.sum_fiberwise_of_maps_to hm (choiceDet n p)).symm

/-- Class geometry left explicit. The total counts include all available
high labels, whether selected or not. -/
structure ClassCounts (n p : ℕ) : Prop where
  protectedMax : ∀ s ∈ protectedClasses n p, k n p s ≤ 3
  unprotectedMax : ∀ s ∈ unprotectedClasses n p, k n p s ≤ 4
  protectedSum : (∑ s ∈ protectedClasses n p, k n p s) = highProtectedCount n p
  totalSum : (∑ s ∈ protectedClasses n p, k n p s) +
    (∑ s ∈ unprotectedClasses n p, k n p s) = highLabelCount n p

def protectedDepth (n p : ℕ) (T : Finset ℕ) : ℤ :=
  ∑ s ∈ protectedClasses n p, protectedSelection (k n p s) (highs p s T) (lows p s T)

def unprotectedDepth (n p : ℕ) (T : Finset ℕ) : ℤ :=
  ∑ s ∈ unprotectedClasses n p, unprotectedSelection (k n p s) (highs p s T) (lows p s T)

def groupDepth (n p : ℕ) (T : Finset ℕ) : ℤ :=
  protectedDepth n p T + unprotectedDepth n p T + (-highCorner n p) + (-highZeroLoss n p)

theorem highs_le {n p : ℕ} {T : Finset ℕ} (hT : T ∈ (exposed n p).powerset) (s : ℕ) :
    highs p s T ≤ k n p s := by
  have ht : T ⊆ Family.poles n :=
    (Finset.mem_powerset.mp hT).trans (Finset.filter_subset _ _)
  unfold k highs
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card
  intro a ha
  obtain ⟨haT, h⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ht haT, h⟩

theorem protectedDepth_bound {n p : ℕ} (hc : ClassCounts n p)
    {T : Finset ℕ} (hT : T ∈ (exposed n p).powerset) :
    -2 * highProtectedCount n p ≤ protectedDepth n p T := by
  unfold protectedDepth
  rw [← hc.protectedSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  have hs' : s ∈ active n p := (Finset.mem_filter.mp hs).1
  have hk : 1 ≤ k n p s := (Finset.mem_filter.mp hs').2
  exact protectedSelection_bound hk (hc.protectedMax s hs) (highs_le hT s)
    (by unfold lows; positivity)

theorem unprotectedDepth_bound {n p : ℕ} (hc : ClassCounts n p)
    {T : Finset ℕ} (hT : T ∈ (exposed n p).powerset) :
    -7 * (highLabelCount n p - highProtectedCount n p) ≤ unprotectedDepth n p T := by
  have he : highLabelCount n p - highProtectedCount n p =
      ∑ s ∈ unprotectedClasses n p, k n p s := by
    rw [← hc.totalSum, ← hc.protectedSum]
    ring
  unfold unprotectedDepth
  rw [he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  have hs' : s ∈ active n p := (Finset.mem_filter.mp hs).1
  have hk : 1 ≤ k n p s := (Finset.mem_filter.mp hs').2
  have hk4 := hc.unprotectedMax s hs
  exact unprotectedSelection_bound hk (by omega) (highs_le hT s)
    (by unfold lows; positivity)

theorem groupDepth_bound {n p : ℕ} (h8 : p ≤ 8 * n) (hc : ClassCounts n p)
    {T : Finset ℕ} (hT : T ∈ (exposed n p).powerset) :
    highOffset n p ≤ groupDepth n p T :=
  highOffset_bound n p h8 (protectedDepth_bound hc hT) (unprotectedDepth_bound hc hT)
    le_rfl le_rfl

end HighGroups

open HighGroups

/-- The outstanding input for 3n < p ≤ 8n. The class counts and the
coefficientwise estimate on each *whole* group are required here. In
particular, the estimate still requires the pole weights, both alternants,
the residual corner and the zero class. No aggregate budget is assumed. -/
def GroupExpansion : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3 * n < p → p ≤ 8 * n →
    ClassCounts n p ∧ ∀ T ∈ (exposed n p).powerset,
      Apery.GV p (groupTerm n p T) (groupDepth n p T : ℚ)

theorem rawDepth_of_groups (h : GroupExpansion) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3 * n < p → p ≤ 8 * n →
      Apery.GV p (Family.delta n) (Normalization.Profile.highRaw n p : ℚ) := by
  unfold GroupExpansion at h
  filter_upwards [h] with n hn
  intro p hp h3 h8
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hc, ht⟩ := hn p hp h3 h8
  rw [← highOffset_profile n p, delta_eq_sum n p]
  apply Apery.GV.sum
  intro T hT
  exact (ht T hT).mono (by exact_mod_cast groupDepth_bound h8 hc hT)

theorem firstBudget_of_groups (h : GroupExpansion) :
    NextThree.HighAssembly.FirstBudget := by
  unfold NextThree.HighAssembly.FirstBudget
  filter_upwards [rawDepth_of_groups h] with n hn
  intro p hp h3 h4
  simpa only [Normalization.Profile.highRaw, if_pos h4] using hn p hp h3 (by omega)

theorem secondBudget_of_groups (h : GroupExpansion) :
    NextThree.HighAssembly.SecondBudget := by
  unfold NextThree.HighAssembly.SecondBudget
  filter_upwards [rawDepth_of_groups h] with n hn
  intro p hp h4 h16
  have hb := hn p hp (by omega) (by omega)
  rw [HighFrontier.highRaw_second_cost n p h4 h16] at hb
  exact hb

theorem thirdBudget_of_groups (h : GroupExpansion) :
    NextThree.HighAssembly.ThirdBudget := by
  unfold NextThree.HighAssembly.ThirdBudget
  filter_upwards [rawDepth_of_groups h] with n hn
  intro p hp h16 h8
  have h4 : ¬p ≤ 4 * n := by omega
  have h16' : ¬3 * p ≤ 16 * n := by omega
  simpa only [Normalization.Profile.highRaw, if_neg h4, if_neg h16', if_pos h8,
    Int.ofNat_eq_natCast] using hn p hp (by omega) h8

/-- N3 supplies the late band above 8n and the factorial normalization. -/
theorem highCoefficients_of_groups (h : GroupExpansion) : CustomChain.HighCoefficients :=
  NextThree.HighAssembly.highCoefficients_of_three_budgets
    (firstBudget_of_groups h) (secondBudget_of_groups h) (thirdBudget_of_groups h)

end
end KTheta6N
