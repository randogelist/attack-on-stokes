import RRHerglotzFrontier.Spine.E09DyadicCompression
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
noncomputable section
namespace URHConditional.RRHerglotzFrontier

/- The two minima have elementary witnesses over the naturals. -/
theorem prefixSize_bound (L : Input) (m : ℕ) :
    L.d * m^2 ≤ (prefixSize L m)^4 := by
  let a := L.d * m^2
  have H : {h : ℕ | a ≤ h^4}.Nonempty := by
    refine ⟨a + 1, ?_⟩
    change a ≤ (a + 1)^4
    have hp : 0 < (a + 1)^3 := by positivity
    calc
      a ≤ a + 1 := Nat.le_succ _
      _ = (a + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (a + 1) * (a + 1)^3 := Nat.mul_le_mul_left _ hp
      _ = (a + 1)^4 := by ring
  exact csInf_mem H

private theorem selection_pow (n : ℕ) : (n + 1) * 3^(4*n) ≤ 4^(4*n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.mul_succ 4 n, pow_add, pow_add]
    calc
      _ = ((n + 1 + 1) * 3^4) * 3^(4*n) := by ring
      _ ≤ ((n + 1) * 4^4) * 3^(4*n) :=
        Nat.mul_le_mul_right _ (by norm_num <;> omega)
      _ = ((n + 1) * 3^(4*n)) * 4^4 := by ring
      _ ≤ 4^(4*n) * 4^4 := Nat.mul_le_mul_right _ ih

theorem degreeCount_bound (L : Input) (m : ℕ) :
    1 ≤ degreeCount L m ∧
    300 * workBound L m * m^3 * 3^(degreeCount L m) ≤ 4^(degreeCount L m) := by
  let a := 300 * workBound L m * m^3
  have H : {l : ℕ | 1 ≤ l ∧ a * 3^l ≤ 4^l}.Nonempty := by
    refine ⟨4*(a+1), (by omega : 1 ≤ 4*(a+1)), ?_⟩
    exact (Nat.mul_le_mul_right _ (by omega : a ≤ a+1+1)).trans (selection_pow (a+1))
  exact csInf_mem H

/-- Location within the clipped block, also for the block beginning at zero. -/
theorem block_bounds {m : ℕ} (i : Fin m) :
    «first» i.val ≤ i.val ∧ i.val < «first» i.val + spanLen m i.val := by
  have hlo : block i.val ≤ 3 + i.val := Nat.pow_log_le_self 2 (by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 + i.val)
  rw [pow_succ, Nat.mul_comm] at hhi
  change 3 + i.val < 2 * block i.val at hhi
  unfold spanLen «first»
  omega

theorem chosen_cases (L : Input) {m : ℕ} (i : Fin m) (hi : i ∈ chosen L m) :
    spanLen m i.val < 2 * degreeCount L m ∨
      (middle m (degreeCount L m) i.val ≤ i.val ∧
        i.val < middle m (degreeCount L m) i.val + degreeCount L m) := by
  unfold chosen at hi
  exact (Finset.mem_filter.mp hi).2

private def nodeStart (m l i : ℕ) : ℕ :=
  if spanLen m i < 2*l then «first» i else middle m l i

private theorem nodeStart_bounds (L : Input) {m : ℕ} (i : Fin m)
    (hi : i ∈ chosen L m) :
    nodeStart m (degreeCount L m) i.val ≤ i.val ∧
      i.val < nodeStart m (degreeCount L m) i.val + 2 * degreeCount L m := by
  unfold nodeStart
  by_cases hs : spanLen m i.val < 2 * degreeCount L m
  · rw [if_pos hs]
    have h := block_bounds i
    omega
  · rw [if_neg hs]
    have h := (chosen_cases L i hi).resolve_left hs
    omega

/-- Inject a selected coordinate into its offset and its block exponent. -/
theorem chosen_card_bound (L : Input) (m : ℕ) :
    (chosen L m).card ≤ 2 * degreeCount L m * (1 + Nat.log 2 (m+2)) := by
  let l := degreeCount L m
  let f : Fin m → ℕ × ℕ := fun i =>
    (i.val - nodeStart m l i.val, Nat.log 2 (3 + i.val))
  let t := (Finset.range (2*l)).product (Finset.range (1 + Nat.log 2 (m+2)))
  have ht : t.card = 2 * l * (1 + Nat.log 2 (m+2)) := by
    simp only [t, Finset.card_product, Finset.card_range]
  refine le_trans ?_ ht.le
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have off : nodeStart m l i.val ≤ i.val ∧
        i.val < nodeStart m l i.val + 2*l := nodeStart_bounds L i hi
    have lg : Nat.log 2 (3 + i.val) ≤ Nat.log 2 (m+2) :=
      Nat.log_mono_right (by omega)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (show i.val - nodeStart m l i.val < 2*l by omega),
       Finset.mem_range.mpr (show Nat.log 2 (3 + i.val) < 1 + Nat.log 2 (m+2) by omega)⟩
  · intro i hi j hj hij
    have lg : Nat.log 2 (3 + i.val) = Nat.log 2 (3 + j.val) := congrArg Prod.snd hij
    have off : i.val - nodeStart m l i.val = j.val - nodeStart m l j.val :=
      congrArg Prod.fst hij
    have eq : nodeStart m l i.val = nodeStart m l j.val := by
      unfold nodeStart middle spanLen «first» block
      rw [lg]
    have lo₁ : nodeStart m l i.val ≤ i.val := (nodeStart_bounds L i hi).1
    have lo₂ : nodeStart m l j.val ≤ j.val := (nodeStart_bounds L j hj).1
    apply Fin.ext
    omega

theorem binomQ_self (n : ℕ) : binomQ (n : ℤ) n = 1 := by
  unfold binomQ
  simp only [Int.cast_natCast]
  rw [Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self]
  exact div_self (by exact_mod_cast n.factorial_ne_zero)

theorem binomQ_eq_zero_of_lt {n r : ℕ} (h : n < r) : binomQ (n : ℤ) r = 0 := by
  unfold binomQ
  have hz : (∏ k ∈ Finset.range r, (((n : ℤ) : ℚ) - (k : ℚ))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr h) ?_
    simp
  rw [hz, zero_div]

private theorem central_cardinal {l a i j : ℕ}
    (hi : a ≤ i ∧ i < a + l) (hj : a ≤ j ∧ j < a + l) :
    binomQ ((i : ℤ) - a) (j-a) *
      binomQ ((a : ℤ) + l - 1 - i) (l-1-(j-a)) = if i = j then 1 else 0 := by
  have hl : (i : ℤ) - a = ((i-a : ℕ) : ℤ) := by omega
  have hr : (a : ℤ) + l - 1 - i = ((l-1-(i-a) : ℕ) : ℤ) := by omega
  rw [hl, hr]
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [binomQ_eq_zero_of_lt (by omega : i-a < j-a), zero_mul, if_neg hij.ne]
  · subst j
    rw [binomQ_self, binomQ_self, one_mul, if_pos rfl]
  · rw [binomQ_eq_zero_of_lt (by omega : l-1-(i-a) < l-1-(j-a)), mul_zero,
      if_neg hij.ne']

/-- The selected rows of W form the identity, with signed extrapolation elsewhere. -/
theorem W_cardinal (L : Input) (m : ℕ) (i j : Node L m) :
    W L m i.val j = if i = j then 1 else 0 := by
  by_cases hb : block i.val.val = block j.val.val
  · have hs : spanLen m i.val.val = spanLen m j.val.val := by
      unfold spanLen «first»
      rw [hb]
    have ha : middle m (degreeCount L m) i.val.val =
        middle m (degreeCount L m) j.val.val := by
      unfold middle
      rw [hs]
      unfold «first»
      rw [hb]
    have hn : ¬ (block i.val.val ≠ block j.val.val) := fun hne => hne hb
    simp only [W, if_neg hn]
    by_cases h : spanLen m i.val.val < 2 * degreeCount L m
    · rw [if_pos h]
      by_cases hij : i = j
      · subst j
        simp
      · have hv : i.val ≠ j.val := fun e => hij (Subtype.ext e)
        rw [if_neg hv, if_neg hij]
    · rw [if_neg h]
      have hi := (chosen_cases L i.val i.property).resolve_left h
      have hj := chosen_cases L j.val j.property
      rw [← hs, ← ha] at hj
      rw [central_cardinal hi (hj.resolve_left h)]
      by_cases hij : i = j
      · subst j
        simp
      · have hv : i.val.val ≠ j.val.val := fun e => hij (Subtype.ext (Fin.ext e))
        rw [if_neg hv, if_neg hij]
  · have hij : i ≠ j := fun e => hb (congrArg (fun k : Node L m => block k.val.val) e)
    simp only [W, if_pos hb, if_neg hij]

theorem selection (L : Input) (m : ℕ) (_he : eligible L m) :
    L.d*m^2 ≤ (prefixSize L m)^4 ∧
    1 ≤ degreeCount L m ∧
    300 * workBound L m * m^3 * 3^(degreeCount L m) ≤ 4^(degreeCount L m) ∧
    (chosen L m).card ≤ 2 * degreeCount L m * (1 + Nat.log 2 (m+2)) ∧
    (∀ i j : Node L m, W L m i.val j = if i = j then 1 else 0) :=
  ⟨prefixSize_bound L m, (degreeCount_bound L m).1, (degreeCount_bound L m).2,
    chosen_card_bound L m, W_cardinal L m⟩

end URHConditional.RRHerglotzFrontier
end
