import Mathlib
import FRONTIER10C.DifferentialFieldAlgebra

/-!
FRONTIER10C.DifferentialMeasure
Draft for Lean 4.33.0. No native build result.
The analytic implication uses FineCovers on an increasing exhaustion.
The almost-everywhere implication uses countability of polynomial zero sets.
The attachment of these hypotheses to the entire field is given on paper.
-/

/-! A finite simultaneous approximation estimate and its countable diagonal. -/

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false
open Filter Topology

/-- Two points in the same one of L fractional-part bins. -/
private theorem bin_error {L : ℕ} (hL : 0 < L) (x y : ℝ)
    (he : ⌊(L : ℝ) * Int.fract x⌋₊ = ⌊(L : ℝ) * Int.fract y⌋₊) :
    |(x - y) - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)| ≤ 1 / (L : ℝ) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  have hx := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((L : ℝ) * Int.fract x)
  have hy' := Nat.lt_floor_add_one ((L : ℝ) * Int.fract y)
  rw [he] at hx hx'
  rw [Int.cast_sub, show x - y - ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)) =
    Int.fract x - Int.fract y by unfold Int.fract; ring]
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_le]
  constructor <;> linarith

/-- Simultaneous Dirichlet approximation, with an explicit positive multiplier. -/
theorem finite_return {m L : ℕ} (hL : 0 < L) (u : Fin m → ℝ) :
    ∃ b : ℕ, 0 < b ∧ b ≤ L ^ m ∧ ∀ i, ∃ z : ℤ,
      |(b : ℝ) * u i - z| ≤ 1 / (L : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let bin : ℝ → Fin L := fun x =>
    ⟨⌊(L : ℝ) * Int.fract x⌋₊,
      (Nat.floor_lt (mul_nonneg hL'.le (Int.fract_nonneg x))).mpr
        (mul_lt_of_lt_one_right hL' (Int.fract_lt_one x))⟩
  let code : Fin (L ^ m + 1) → Fin m → Fin L :=
    fun k i => bin ((k.val : ℝ) * u i)
  have hc : Fintype.card (Fin m → Fin L) < Fintype.card (Fin (L ^ m + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨k, l, hkl, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  have aux (p q : Fin (L ^ m + 1)) (h : p < q) (e : code p = code q) :
      ∃ b : ℕ, 0 < b ∧ b ≤ L ^ m ∧ ∀ i, ∃ z : ℤ,
        |(b : ℝ) * u i - z| ≤ 1 / (L : ℝ) := by
    have hpq : p.val < q.val := h
    refine ⟨q.val - p.val, Nat.sub_pos_of_lt hpq,
      (Nat.sub_le _ _).trans (Nat.le_of_lt_succ q.isLt), ?_⟩
    intro i
    refine ⟨⌊(q.val : ℝ) * u i⌋ - ⌊(p.val : ℝ) * u i⌋, ?_⟩
    rw [Nat.cast_sub hpq.le, sub_mul]
    exact bin_error hL ((q.val : ℝ) * u i) ((p.val : ℝ) * u i)
      (congrArg Fin.val (congrFun e.symm i))
  rcases lt_or_gt_of_ne hkl with h | h
  · exact aux k l h he
  · exact aux l k h he.symm

/-- At every requested precision and divisibility base, we can afford
the pigeonhole cost of a finite net of the entire stage. -/
def FineCovers (C : ℕ → Set ℝ) : Prop :=
  ∀ (n B L : ℕ), 0 < B → 0 < L → ∃ (m : ℕ) (u : Fin m → ℝ),
    ∀ x ∈ C n, ∃ i, (B : ℝ) * (L : ℝ) ^ m * |x - u i| ≤ 1 / (L : ℝ)

theorem return_stage {C : ℕ → Set ℝ} (hC : FineCovers C)
    (n B L : ℕ) (hB : 0 < B) (hL : 0 < L) :
    ∃ q : ℕ, B ≤ q ∧ B ∣ q ∧ ∀ x ∈ C n, ∃ z : ℤ,
      |(q : ℝ) * x - z| ≤ 1 / (L : ℝ) + 1 / (L : ℝ) := by
  obtain ⟨m, u, hu⟩ := hC n B L hB hL
  obtain ⟨b, hb, hbm, hz⟩ := finite_return hL (fun i => (B : ℝ) * u i)
  refine ⟨B * b, Nat.le_mul_of_pos_right _ hb, dvd_mul_right _ _, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hu x hx
  obtain ⟨z, he⟩ := hz i
  have hbb : (b : ℝ) ≤ (L : ℝ) ^ m := by exact_mod_cast hbm
  refine ⟨z, ?_⟩
  rw [Nat.cast_mul]
  have hfirst : |(B : ℝ) * b * (x - u i)| ≤ 1 / (L : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B : ℝ) * b)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbb (by positivity : 0 ≤ (B : ℝ)))
      (abs_nonneg _)).trans hi
  calc
    _ = |(B : ℝ) * b * (x - u i) + (b * ((B : ℝ) * u i) - z)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hfirst he)

/-- A prescribed block of multiples of the same frequency. -/
theorem return_block {C : ℕ → Set ℝ} (hC : FineCovers C)
    (n B H : ℕ) (hB : 0 < B) :
    ∃ q : ℕ, B ≤ q ∧ B ∣ q ∧ ∀ x ∈ C n, ∀ j : ℕ, j ≤ H → ∃ z : ℤ,
      |((j * q : ℕ) : ℝ) * x - z| ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
  obtain ⟨q, hq, hd, he⟩ :=
    return_stage hC n B ((n + 1) * (H + 1)) hB (by positivity)
  refine ⟨q, hq, hd, ?_⟩
  intro x hx j hj
  obtain ⟨z, hz⟩ := he x hx
  refine ⟨(j : ℤ) * z, ?_⟩
  push_cast at hz ⊢
  have hj' : (j : ℝ) ≤ H := by exact_mod_cast hj
  have hsmall : (j : ℝ) * (1 / (((n : ℝ) + 1) * (H + 1))) ≤ 1 / ((n : ℝ) + 1) := by
    field_simp <;> linarith
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
  apply (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg j)).trans
  rw [mul_add]
  exact add_le_add hsmall hsmall

/-- A single sequence works for every x in the union. Successive
frequencies divide one another. The witnesses z may depend on x. -/
theorem common_block_returns (H : ℕ → ℕ) {C : ℕ → Set ℝ} (hC : FineCovers C) (hmono : Monotone C) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ n, q n ∣ q (n + 1)) ∧
      ∀ j : ℕ → ℕ, (∀ n, j n ≤ H n) → ∀ x ∈ ⋃ n, C n, ∃ z : ℕ → ℤ,
        Tendsto (fun n => ((j n * q n : ℕ) : ℝ) * x - (z n : ℝ)) atTop (𝓝 0) := by
  have hstep : ∀ n p : ℕ, ∃ s : ℕ, p < s ∧ (p + 1) ∣ (s + 1) ∧
      ∀ x ∈ C n, ∀ b : ℕ, b ≤ H (n + 1) → ∃ z : ℤ, |((b * (s + 1) : ℕ) : ℝ) * x - z| ≤
        1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
    intro n p
    obtain ⟨q, hq, hd, he⟩ := return_block hC n ((p + 1) * 2) (H (n + 1))
      (by positivity)
    have hq' : q - 1 + 1 = q := by omega
    refine ⟨q - 1, by omega, ?_, ?_⟩
    · rw [hq']
      exact dvd_trans (dvd_mul_right _ _) hd
    · rw [hq']
      exact he
  choose step hs using hstep
  let v : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 step
  let q : ℕ → ℕ := fun n => v n + 1
  refine ⟨q, strictMono_nat_of_lt_succ (fun n => Nat.succ_lt_succ (hs n (v n)).1),
    fun n => (hs n (v n)).2.1, ?_⟩
  intro j hj x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  have hz : ∀ n : ℕ, ∃ z : ℤ, k ≤ n →
      |((j (n+1) * q (n+1) : ℕ) : ℝ) * x - z| ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
    intro n
    by_cases h : k ≤ n
    · obtain ⟨z, h'⟩ := (hs n (v n)).2.2 x (hmono h hk) (j (n + 1)) (hj (n + 1))
      exact ⟨z, fun _ => h'⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose z hz' using hz
  let w : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) 0 (fun n _ => z n)
  refine ⟨w, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htt := ht.add ht
  rw [zero_add] at htt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop k, htt.eventually (gt_mem_nhds hε)] with n hn he
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (hz' n hn) he

end
end FRONTIER10C.DTA

namespace FRONTIER10C.DTA
noncomputable section
open Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

/-- Positive-sign Fourier convention at an integer frequency. -/
def fourierPhase (m : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * (x : ℂ) * Complex.I)

theorem norm_fourierPhase (m : ℕ) (x : ℝ) : ‖fourierPhase m x‖ = 1 := by
  have he : ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * (m : ℂ) * (x : ℂ) := by push_cast <;> rfl
  unfold fourierPhase
  rw [← he, Complex.norm_exp_ofReal_mul_I]

/-- The integer approximants can depend on x. The frequency sequence is shared. -/
theorem phase_of_integer_approx (q : ℕ → ℕ) (x : ℝ)
    (h : ∃ z : ℕ → ℤ, Tendsto (fun n => (q n : ℝ) * x - (z n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => fourierPhase (q n) x) atTop (𝓝 1) := by
  obtain ⟨z, hz⟩ := h
  let f : ℝ → ℂ := fun u => Complex.exp ((u : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 1 := by simp [f]
  have he (n : ℕ) : f ((q n : ℝ) * x - (z n : ℝ)) = fourierPhase (q n) x := by
    have hexp : (((q n : ℝ) * x - (z n : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (q n : ℂ) * (x : ℂ) * Complex.I -
          (z n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    unfold f fourierPhase
    rw [hexp, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hlim : Tendsto (fun n => f ((q n : ℝ) * x - (z n : ℝ))) atTop (𝓝 (f 0)) :=
    (hc.tendsto 0).comp hz
  simpa only [he, h0] using hlim

/-- A common sequence of pointwise return times gives Fourier convergence
for every probability concentrated on S, without a uniform bound on return times. -/
theorem fourier_of_phase (S : Set ℝ) (q : ℕ → ℕ)
    (h : ∀ x ∈ S, Tendsto (fun n => fourierPhase (q n) x) atTop (𝓝 1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ S) :
    Tendsto (fun n => ∫ x, fourierPhase (q n) x ∂μ) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n => ∫ x, fourierPhase (q n) x ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (1 : ℂ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun n => fourierPhase (q n)) (f := fun _ => (1 : ℂ))
      (fun _ => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hc : Continuous (fourierPhase (q n)) := by unfold fourierPhase; fun_prop
      exact hc.aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun x => (norm_fourierPhase (q n) x).le
    · exact hμ.mono fun x hx => h x hx
  simpa [integral_const] using hlim

theorem fourier_of_integer_approx (S : Set ℝ) (q : ℕ → ℕ)
    (h : ∀ x ∈ S, ∃ z : ℕ → ℤ,
      Tendsto (fun n => (q n : ℝ) * x - (z n : ℝ)) atTop (𝓝 0))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ S) :
    Tendsto (fun n => ∫ x, fourierPhase (q n) x ∂μ) atTop (𝓝 1) :=
  fourier_of_phase S q (fun x hx => phase_of_integer_approx q x (h x hx)) μ hμ

end
end FRONTIER10C.DTA

/-!
Countable exceptions imply almost-sure algebraic independence.
The countable-zero-set hypothesis is the algebraic input.
No measurability of J or of the carrier S is required for this implication.
-/

set_option autoImplicit false

namespace FRONTIER10C.DTA

open MeasureTheory

variable {α I : Type*} {S : Set α}

/-- A countable exceptional subset of a full-measure carrier may be discarded. -/
theorem ae_of_countable_exceptions [MeasurableSpace α] {μ : Measure α} [NullSingletonClass μ]
    {A : α → Prop} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hbad : {x | x ∈ S ∧ ¬ A x}.Countable) : ∀ᵐ x ∂μ, A x := by
  classical
  filter_upwards [hS, hbad.ae_notMem μ] with x hx h
  by_contra hn
  exact h ⟨hx, hn⟩

variable (L : Type*) [Field L] [Algebra L ℝ] [Countable L] [Countable I]

/-- Countable vanishing sets for individual polynomial tests give a single
countable exceptional set for the entire indexed family. -/
theorem countable_bad_jets (J : α → I → ℝ)
    (hZ : ∀ P : MvPolynomial I L, P ≠ 0 →
      {x | x ∈ S ∧ MvPolynomial.aeval (J x) P = 0}.Countable) :
    {x | x ∈ S ∧ ¬ AlgebraicIndependent L (J x)}.Countable := by
  classical
  letI : Countable (MvPolynomial I L) := by
    first
    | infer_instance
    | let code : MvPolynomial I L → ((I →₀ ℕ) →₀ L) := fun P =>
        ⟨P.support, fun d => MvPolynomial.coeff d P, fun _ => MvPolynomial.mem_support_iff⟩
      have hinj : Function.Injective code := by
        intro P Q h
        apply MvPolynomial.ext
        intro d
        exact DFunLike.congr_fun h d
      exact hinj.countable
  let Z (P : {P : MvPolynomial I L // P ≠ 0}) : Set α :=
    {x | x ∈ S ∧ MvPolynomial.aeval (J x) P.val = 0}
  have hU : (⋃ P, Z P).Countable :=
    Set.countable_iUnion (fun P => hZ P.val P.property)
  refine hU.mono ?_
  intro x hx
  by_contra hmiss
  apply hx.2
  apply algebraicIndependent_iff.mpr
  intro P hp
  by_contra hne
  exact hmiss (Set.mem_iUnion.mpr ⟨⟨P, hne⟩, hx.1, hp⟩)

/-- Use the full jet index at once, for example positive integer rescalings
times natural derivative orders. The measure need not be finite. -/
theorem ae_independent_jets [MeasurableSpace α] {μ : Measure α} [NullSingletonClass μ]
    (J : α → I → ℝ) (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hZ : ∀ P : MvPolynomial I L, P ≠ 0 →
      {x | x ∈ S ∧ MvPolynomial.aeval (J x) P = 0}.Countable) :
    ∀ᵐ x ∂μ, AlgebraicIndependent L (J x) :=
  ae_of_countable_exceptions hS (countable_bad_jets L J hZ)

end FRONTIER10C.DTA

/-! Rationally weighted samples of the centered generators. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FRONTIER10C.DTA
open MvPolynomial
noncomputable section

/-- Diagonal rational rescaling has an inverse polynomial substitution. -/
theorem independent_rat_mul {ι : Type} (x : ι → ℝ)
    (hx : AlgebraicIndependent ℚ x) (c : ι → ℚ) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent ℚ (fun i => (c i : ℝ) * x i) := by
  let f : ι → MvPolynomial ι ℚ := fun i => C (c i) * X i
  let g : ι → MvPolynomial ι ℚ := fun i => C ((c i)⁻¹) * X i
  have he (i : ι) : aeval x (f i) = (c i : ℝ) * x i := by
    unfold f
    rw [map_mul, aeval_C, aeval_X] <;> rfl
  have hinv (i : ι) : aeval g (f i) = X i := by
    unfold f
    rw [map_mul, aeval_C, aeval_X]
    change C (c i) * (C ((c i)⁻¹) * X i) = X i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]
  apply algebraicIndependent_iff.mpr
  intro P hP
  have hz : aeval x (aeval f P) = 0 := by
    rw [comp_aeval_apply]
    simp only [he]
    exact hP
  have hh := congrArg (aeval g) (hx.eq_zero_of_aeval_eq_zero (aeval f P) hz)
  rw [comp_aeval_apply, map_zero] at hh
  simpa only [hinv, aeval_X_left_apply] using hh

/-- A sample's rational weight is preserved at every order and scale. -/
theorem orbit_rat_mul (q : ℚ) (x : K) (r : Factor) (j : ℕ) :
    orbit ((q : K) * x) r j = (q : K) * orbit x r j := by
  have hq : D (q : K) = 0 := by
    rw [← eq_ratCast (algebraMap ℚ K) q]
    exact D_rat q
  induction j with
  | zero =>
    change shift r ((q : K) * x) = (q : K) * shift r x
    rw [map_mul, map_ratCast]
  | succ j ih =>
    rw [← orbit_succ, ih]
    simp only [Derivation.leibniz, smul_eq_mul, hq, mul_zero, zero_add, add_zero,
      orbit_succ]

theorem ev_scaled_orbit_gen (t : Input) (q : ℚ) (i : Label) (r : Factor) (j : ℕ) :
    ev t (orbit ((q : K) * gen i) r j) =
      (q : ℝ) * raw t.val (move r (i.1, i.2 + j)) := by
  rw [orbit_rat_mul, map_mul, map_ratCast, orbit_gen, ev_gen]

/-- Joint independence for a countable family of distinct paths. Weights need
only be nonzero, and may depend on the paths. All rows start at the same
denominator and initial order. -/
theorem scaled_generator_orbits (t : Input) (m : Den) (j₀ : ℕ)
    (w : ℕ → Branch) (hw : Function.Injective w)
    (c : ℕ → ℚ) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent ℚ (fun u : ℕ × Factor × ℕ =>
      ev t (orbit ((c u.1 : K) * gen ((m, w u.1), j₀)) u.2.1 u.2.2)) := by
  let f : ℕ × Factor × ℕ → Branch × Factor × ℕ := fun u => (w u.1, u.2)
  have hf : Function.Injective f := by
    intro u v h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (hw h₁) h₂
  simp only [orbit_rat_mul, map_mul, map_ratCast]
  exact independent_rat_mul _ ((generator_orbits t m j₀).comp f hf)
    (fun u => c u.1) (fun u => hc u.1)

end
end FRONTIER10C.DTA

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology

/-- The probability and the choice of a harmonic both come after q.
The sequence j may choose a different harmonic at each stage. -/
theorem fourier_blocks (H : ℕ → ℕ) {C : ℕ → Set ℝ}
    (hC : FineCovers C) (hmono : Monotone C) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ n, q n ∣ q (n + 1)) ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ x ∂μ, x ∈ ⋃ n, C n) →
      ∀ j : ℕ → ℕ, (∀ n, j n ≤ H n) →
        Tendsto (fun n => ∫ x, fourierPhase (j n * q n) x ∂μ) atTop (𝓝 1) := by
  obtain ⟨q, hq, hd, hx⟩ := common_block_returns H hC hmono
  refine ⟨q, hq, hd, ?_⟩
  intro μ _ hμ j hj
  exact fourier_of_integer_approx (⋃ n, C n) (fun n => j n * q n) (hx j hj) μ hμ

/-- All algebraic specializations use the same increasing exhaustion.
Here existence of this cover remains an explicit input. -/
def FieldCovers : Prop :=
  ∃ C : ℕ → Set ℝ, FineCovers C ∧ Monotone C ∧
    ∀ t : Input, Set.range (ev t) ⊆ ⋃ n, C n

theorem field_fourier_blocks (hc : FieldCovers) (H : ℕ → ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ n, q n ∣ q (n + 1)) ∧
      ∀ (t : Input) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, x ∈ Set.range (ev t)) →
      ∀ j : ℕ → ℕ, (∀ n, j n ≤ H n) →
        Tendsto (fun n => ∫ x, fourierPhase (j n * q n) x ∂μ) atTop (𝓝 1) := by
  obtain ⟨C, hC, hmono, hsub⟩ := hc
  obtain ⟨q, hq, hd, h⟩ := fourier_blocks H hC hmono
  refine ⟨q, hq, hd, ?_⟩
  intro t μ _ hμ
  exact h μ (hμ.mono (fun _ hx => hsub t hx))

/-- The probability argument for the concrete rationally scaled model
needs only almost-sure separation of paths and nonvanishing of the weights. -/
theorem ae_scaled_generator_orbits {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : Input) (m : Den) (j₀ : ℕ) (w : Ω → ℕ → Branch) (c : Ω → ℕ → ℚ)
    (hw : ∀ᵐ ω ∂μ, Function.Injective (w ω))
    (hc : ∀ᵐ ω ∂μ, ∀ i, c ω i ≠ 0) :
    ∀ᵐ ω ∂μ, AlgebraicIndependent ℚ (fun u : ℕ × Factor × ℕ =>
      ev t (orbit ((c ω u.1 : K) * gen ((m, w ω u.1), j₀)) u.2.1 u.2.2)) := by
  filter_upwards [hw, hc] with ω hw' hc'
  exact scaled_generator_orbits t m j₀ (w ω) hw' (c ω) hc'

end
end FRONTIER10C.DTA
