import BKQRH_OZI.Spine.VaughanSums

/-!
Cauchy–Schwarz removes the Möbius factor from Type II. Its replacement
is a nonoscillating sum of squared divisor counts. The remaining energy
uses only Λ and the phase, including the original hyperbola cutoff.
-/

noncomputable section
namespace BKQ
open ArithmeticFunction hiding log id
open Filter
open scoped ArithmeticFunction Topology
set_option autoImplicit false

def typeIIPairs (X U V : ℕ) : Finset (ℕ × ℕ) :=
  (factorPairs X).filter fun p => U < p.1 ∧ V < p.2

def typeIIInner (Q : Polynomial ℝ) (s : Finset (ℕ × ℕ)) (m : ℕ) : ℂ :=
  ∑ p ∈ s with p.1 = m, (Λ p.2 : ℂ) * phaseChar 1 (Q.eval ((m * p.2 : ℕ) : ℝ))

theorem vaughanII_collect (Q : Polynomial ℝ) (X U V : ℕ) :
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let a := (M - arithCut U M) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let s := typeIIPairs X U V
    vaughanII Q X U V =
      (∑ m ∈ s.image Prod.fst, (a m : ℂ) * typeIIInner Q s m) / (X : ℂ) := by
  intro M a s
  rw [vaughanII_expansion]
  change bilinearTwist Q X s a (Λ - arithCut V Λ : ArithmeticFunction ℝ) = _
  unfold bilinearTwist
  congr 1
  have hm : ∀ p ∈ s, p.1 ∈ s.image Prod.fst := fun p hp => Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [typeIIInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hp
  have hv : V < p.2 := (Finset.mem_filter.mp hs).2.2
  rw [arithTail_apply, if_neg hv.not_ge, he, Complex.ofReal_mul, mul_assoc]

def typeIIBlock (Q : Polynomial ℝ) (s : Finset (ℕ × ℕ)) (t : Finset ℕ) : ℝ :=
  Real.sqrt ((∑ m ∈ t, (m.divisors.card : ℝ) ^ 2) *
    (∑ m ∈ t, ‖typeIIInner Q s m‖ ^ 2))

theorem typeIIBlock_bound (Q : Polynomial ℝ) (s : Finset (ℕ × ℕ)) (t : Finset ℕ)
    (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ (m.divisors.card : ℝ)) :
    ‖∑ m ∈ t, (a m : ℂ) * typeIIInner Q s m‖ ≤ typeIIBlock Q s t := by
  unfold typeIIBlock
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq t
    (fun m => (m.divisors.card : ℝ)) (fun m => ‖typeIIInner Q s m‖))
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
  refine Finset.sum_le_sum fun m _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)

/-- Partition the rows before applying Cauchy–Schwarz. For instance,
taking k m = Nat.log 2 m keeps rows of comparable length together. -/
def typeIIBudget (Q : Polynomial ℝ) (X U V : ℕ) (k : ℕ → ℕ) : ℝ :=
  let s := typeIIPairs X U V
  let t := s.image Prod.fst
  (∑ j ∈ t.image k, typeIIBlock Q s (t.filter fun m => k m = j)) / (X : ℝ)

theorem vaughanII_budget_bound (Q : Polynomial ℝ) (X U V : ℕ) (k : ℕ → ℕ) :
    ‖vaughanII Q X U V‖ ≤ typeIIBudget Q X U V k := by
  let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let a := (M - arithCut U M) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let s := typeIIPairs X U V
  let t := s.image Prod.fst
  rw [vaughanII_collect]
  change ‖(∑ m ∈ t, (a m : ℂ) * typeIIInner Q s m) / (X : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast]
  unfold typeIIBudget
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hk : ∀ m ∈ t, k m ∈ t.image k := fun m hm => Finset.mem_image_of_mem _ hm
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) hk]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact typeIIBlock_bound Q s (t.filter fun m => k m = j) a (vaughanMoebius_bound U)

/-- This is a sufficient criterion only. The block bound need not be
sharp when the leading coefficient is close to a small rational. -/
theorem vaughanII_zero_of_budget (Q : Polynomial ℝ) (U V : ℕ → ℕ)
    (k : ℕ → ℕ → ℕ)
    (h : Tendsto (fun X => typeIIBudget Q X (U X) (V X) (k X)) atTop (𝓝 0)) :
    Tendsto (fun X => vaughanII Q X (U X) (V X)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun X => vaughanII_budget_bound Q X (U X) (V X) (k X)) h

/-- The identity partition gives equality in the rowwise Cauchy bound. -/
theorem typeIIBudget_singletons (Q : Polynomial ℝ) (X U V : ℕ) :
    let s := typeIIPairs X U V
    typeIIBudget Q X U V id =
      (∑ m ∈ s.image Prod.fst, (m.divisors.card : ℝ) * ‖typeIIInner Q s m‖) / (X : ℝ) := by
  intro s
  let t := s.image Prod.fst
  change (∑ j ∈ t.image id, typeIIBlock Q s (t.filter fun m => id m = j)) / (X : ℝ) = _
  rw [Finset.image_id]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : (t.filter fun m => id m = j) = {j} := by
    ext m
    simp only [Finset.mem_filter, id_eq, Finset.mem_singleton]
    exact ⟨fun hm => hm.2, fun hm => ⟨hm.symm ▸ hj, hm⟩⟩
  rw [h, typeIIBlock, Finset.sum_singleton, Finset.sum_singleton, ← mul_pow]
  exact Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- No partition improves the bound from singletons. This concerns
only the nonnegative majorant, not the signed Type II sum. -/
theorem typeIIBudget_minimal (Q : Polynomial ℝ) (X U V : ℕ) (k : ℕ → ℕ) :
    typeIIBudget Q X U V id ≤ typeIIBudget Q X U V k := by
  let s := typeIIPairs X U V
  let t := s.image Prod.fst
  rw [typeIIBudget_singletons]
  change (∑ m ∈ t, (m.divisors.card : ℝ) * ‖typeIIInner Q s m‖) / (X : ℝ) ≤ _
  unfold typeIIBudget
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hk : ∀ m ∈ t, k m ∈ t.image k := fun m hm => Finset.mem_image_of_mem _ hm
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) hk]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold typeIIBlock
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq (t.filter fun m => k m = j)
    (fun m => (m.divisors.card : ℝ)) (fun m => ‖typeIIInner Q s m‖))

end BKQ
end
