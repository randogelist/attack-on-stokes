import HilbertXII.Spine.Marking
import HilbertXII.Spine.Decoder

/-! P06–P07. Entire functions sampled along 1/n. All subgroups of the
finite character group are considered simultaneously. -/

noncomputable section
namespace HilbertXII.RayIdentification

open Filter
open scoped Topology ComplexConjugate

/-- The nonzero sampling sequence, viewed in the complex plane. -/
def point (n : ℕ) : ℂ := (((n : ℝ)⁻¹ : ℝ) : ℂ)

theorem point_tendsto : Tendsto point atTop (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    change Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ))
    rw [← Complex.ofReal_zero]
    exact tendsto_ofReal_iff.mpr hr
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change point n ≠ 0
    simp [point, hn.ne']

theorem eventually_distinct {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hne : f ≠ g) : ∀ᶠ n : ℕ in atTop, f (point n) ≠ g (point n) := by
  have h : ¬ ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z :=
    fun hfg => hne (hf.eq_of_frequently_eq hg hfg)
  exact point_tendsto.eventually (not_frequently.mp h)

/-- No vanishing-order information or effective lower bound is required. -/
theorem simultaneous_samples {I : Type*} [Finite I]
    (R : I → ℂ → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (R i) Set.univ)
    (hn : ∀ i, R i ≠ 0) (hi : Function.Injective R) :
    ∀ᶠ n : ℕ in atTop, (∀ i, R i (point n) ≠ 0) ∧
      Function.Injective (fun i => R i (point n)) := by
  have hz : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ :=
    fun _ _ => analyticAt_const
  have hp : ∀ᶠ n : ℕ in atTop, ∀ i, R i (point n) ≠ 0 :=
    eventually_all.mpr fun i => eventually_distinct (ha i) hz (hn i)
  have hq : ∀ᶠ n : ℕ in atTop, ∀ i j, R i (point n) = R j (point n) → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    · exact (eventually_distinct (ha i) (ha j) (fun e => h (hi e))).mono
        fun _ hne he => (hne he).elim
  filter_upwards [hp, hq] with n h₁ h₂
  exact ⟨h₁, fun {i j} => h₂ i j⟩

variable {ι H V : Type*} [CommGroup ι] [Fintype ι] [Group H]

/-- Concrete supports of the subgroups, including the trivial subgroup. -/
def members (A : Subgroup ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => i ∈ A

@[simp] theorem mem_members {A : Subgroup ι} {i : ι} : i ∈ members A ↔ i ∈ A := by
  classical
  simp [members]

theorem members_injective : Function.Injective (members (ι := ι)) := by
  intro A B he
  ext i
  exact (mem_members (A := A) (i := i)).symm.trans
    ((show i ∈ members A ↔ i ∈ members B by rw [he]).trans mem_members)

def halfPower (A : Subgroup ι) : ℕ := Fintype.card ι / (members A).card

theorem halfPower_pos (A : Subgroup ι) : 0 < halfPower A := by
  have h : (members A).Nonempty := ⟨1, mem_members.mpr A.one_mem⟩
  exact Nat.div_pos (Finset.card_le_univ _) (Finset.card_pos.mpr h)

/-- Individual analytic factors and the local arithmetic data for P02–P04.
None of these fields refers to a product indexed by a subgroup. -/
structure Family (ι H V : Type*) [CommGroup ι] [Group H] where
  tags : Tags ι H V
  L : ι → ℂ → ℂ
  coeff : ι → ArithmeticFunction ℂ
  analytic : ∀ i, AnalyticOnNhd ℂ (L i) Set.univ
  expansion : ∀ i, Expansion (L i) (coeff i)
  conjugate : ∀ i (x : ℝ), conj (L i (x : ℂ)) = L i⁻¹ (x : ℂ)
  marked : MarkedPrimes coeff tags.character

namespace Family

variable (D : Family ι H V)

def block (A : Subgroup ι) (z : ℂ) : ℂ := ∏ i ∈ members A, D.L i z

def productFn (A : Subgroup ι) (z : ℂ) : ℂ :=
  D.block A z ^ (2 * halfPower A)

/-- Use the real product before taking its even power. -/
def raw (n : ℕ) (A : Subgroup ι) : ℝ :=
  (D.block A (point n)).re ^ (2 * halfPower A)

def sample (s n : ℕ) (A : Subgroup ι) : ℝ :=
  (n : ℝ) ^ (2 * s * Fintype.card ι) * D.raw n A

theorem block_real (A : Subgroup ι) (x : ℝ) :
    ((D.block A (x : ℂ)).re : ℂ) = D.block A (x : ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  unfold block
  rw [map_prod]
  refine Finset.prod_bij (fun i _ => i⁻¹) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_members.mpr (A.inv_mem (mem_members.mp hi))
  · intro i _ j _ he
    exact inv_injective he
  · intro i hi
    exact ⟨i⁻¹, mem_members.mpr (A.inv_mem (mem_members.mp hi)), inv_inv i⟩
  · intro i _
    exact D.conjugate i x

theorem raw_cast (n : ℕ) (A : Subgroup ι) :
    (D.raw n A : ℂ) = D.productFn A (point n) := by
  unfold raw productFn point
  rw [Complex.ofReal_pow, D.block_real]

theorem sample_cast (s n : ℕ) (A : Subgroup ι) :
    (D.sample s n A : ℂ) =
      (n : ℂ) ^ (2 * s * Fintype.card ι) * D.productFn A (point n) := by
  unfold sample
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, D.raw_cast]

theorem product_analytic (A : Subgroup ι) :
    AnalyticOnNhd ℂ (D.productFn A) Set.univ := by
  have hb : AnalyticOnNhd ℂ (D.block A) Set.univ :=
    Finset.analyticOnNhd_fun_prod (f := D.L) (members A) (fun i _ => D.analytic i)
  exact hb.pow (2 * halfPower A)

theorem product_ne_zero (A : Subgroup ι) : D.productFn A ≠ 0 :=
  ((Expansion.prod D.L D.coeff D.expansion (members A)).pow (2 * halfPower A)).ne_zero

variable [Fintype H]

theorem product_injective : Function.Injective D.productFn := by
  intro A B h
  apply members_injective
  exact powered_support_eq D.expansion D.marked D.tags.distinct
    (members A) (members B) (2 * halfPower A) (2 * halfPower B)
    (Nat.mul_pos (by decide) (halfPower_pos A))
    (Nat.mul_pos (by decide) (halfPower_pos B)) h

theorem separated (s : ℕ) : ∀ᶠ n : ℕ in atTop,
    (∀ A, 0 < D.sample s n A) ∧ Function.Injective (D.sample s n) := by
  classical
  letI : Fintype (Subgroup ι) := Fintype.ofInjective members members_injective
  have h := simultaneous_samples D.productFn D.product_analytic
    D.product_ne_zero D.product_injective
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hc : 0 < (n : ℝ) ^ (2 * s * Fintype.card ι) :=
    pow_pos (by exact_mod_cast hnpos) _
  constructor
  · intro A
    apply mul_pos hc
    have hr : D.raw n A ≠ 0 := by
      intro hz
      apply hn.1 A
      rw [← D.raw_cast, hz, Complex.ofReal_zero]
    have hnonneg : 0 ≤ D.raw n A := by
      rw [raw, pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    exact lt_of_le_of_ne hnonneg (Ne.symm hr)
  · intro A B he
    unfold sample at he
    have hr := mul_left_cancel₀ hc.ne' he
    apply hn.2
    change D.productFn A (point n) = D.productFn B (point n)
    rw [← D.raw_cast, ← D.raw_cast, hr]

/-- A single eventual range and a rational certificate at every n in the range. -/
theorem common_windows (s k : ℕ) :
    ∃ N : ℕ, k < N ∧ ∀ n ≥ N, ∃ ε : ℚ, ∃ c : Subgroup ι → ℚ,
      Windows (D.sample s n) ε c := by
  classical
  letI : Fintype (Subgroup ι) := Fintype.ofInjective members members_injective
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((D.separated s).and (eventually_gt_atTop k))
  exact ⟨N, (hN N le_rfl).2, fun n hn =>
    windows_exist _ (hN n hn).1.1 (hN n hn).1.2⟩

end Family
end HilbertXII.RayIdentification
end
