import FrontierArchive.LayerGeometry.Dagger.Counting

/-!
The only two inputs of the public conditional theorem are the stated
predecessor-density proposition and the simultaneous moving-layer proposition.
Both are theorem parameters. All counts refer to the actual ordinary Collatz
map and its first square-root crossing, as defined in the preceding modules.
-/

namespace CollatzDagger

/-- Positive lower natural density, in an eventual lower-bound form. -/
def MazurInput : Prop :=
  ∀ c : ℕ, 0 < c → c % 3 ≠ 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      δ * (X : ℝ) ≤ (predCount c X : ℝ)

/-- The exact cofinal, simultaneous, finite-root density hypothesis (D). -/
def DaggerLayerInput : Prop :=
  ∀ R : ℕ, 5 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ X₀ : ℕ,
    ∃ X : ℕ, max R X₀ ≤ X ∧
      (layerMass R X : ℝ) ≤ ε * (X : ℝ)

/-- Reciprocal-integer presentation of the same positive-density input. -/
def MazurNatInput : Prop :=
  ∀ c : ℕ, 0 < c → c % 3 ≠ 0 →
    ∃ q : ℕ, 0 < q ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      X ≤ q * predCount c X

/-- Reciprocal-integer presentation of the same cofinal sparsity input. -/
def DaggerLayerNatInput : Prop :=
  ∀ R : ℕ, 5 ≤ R → ∀ q : ℕ, 0 < q → ∀ X₀ : ℕ,
    ∃ X : ℕ, max R X₀ ≤ X ∧ q * layerMass R X ≤ X

theorem mazurInput_iff_nat : MazurInput ↔ MazurNatInput := by
  constructor
  · intro h c hc hmod
    obtain ⟨δ, hδ, X₀, hX₀⟩ := h c hc hmod
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
    have hqδ : 1 < (q : ℝ) * δ := (div_lt_iff₀ hδ).mp hq
    have hqpos : 0 < q := by
      by_contra hn
      have hz : q = 0 := by omega
      simp only [hz, Nat.cast_zero, zero_mul] at hqδ
      linarith
    refine ⟨q, hqpos, X₀, ?_⟩
    intro X hX
    have hmul := mul_le_mul_of_nonneg_left (hX₀ X hX) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    have hbase := mul_le_mul_of_nonneg_right (le_of_lt hqδ) (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
    have hh : (X : ℝ) ≤ (q : ℝ) * (predCount c X : ℝ) := by nlinarith
    exact_mod_cast hh
  · intro h c hc hmod
    obtain ⟨q, hq, X₀, hX₀⟩ := h c hc hmod
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    refine ⟨1 / (q : ℝ), by positivity, X₀, ?_⟩
    intro X hX
    have hh : (X : ℝ) ≤ (q : ℝ) * (predCount c X : ℝ) := by
      exact_mod_cast hX₀ X hX
    calc
      (1 / (q : ℝ)) * (X : ℝ) = (X : ℝ) / q := by ring
      _ ≤ (predCount c X : ℝ) := (div_le_iff₀ hqr).mpr (by nlinarith)

theorem daggerLayerInput_iff_nat : DaggerLayerInput ↔ DaggerLayerNatInput := by
  constructor
  · intro h R hR q hq X₀
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    obtain ⟨X, hX, hmass⟩ := h R hR (1 / (q : ℝ)) (by positivity) X₀
    refine ⟨X, hX, ?_⟩
    have hh := mul_le_mul_of_nonneg_left hmass (le_of_lt hqr)
    have heq : (q : ℝ) * (1 / (q : ℝ) * (X : ℝ)) = X := by
      field_simp [ne_of_gt hqr]
    rw [heq] at hh
    exact_mod_cast hh
  · intro h R hR ε hε X₀
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
    have hqε : 1 < (q : ℝ) * ε := (div_lt_iff₀ hε).mp hq
    have hqpos : 0 < q := by
      by_contra hn
      have hz : q = 0 := by omega
      simp only [hz, Nat.cast_zero, zero_mul] at hqε
      linarith
    have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
    obtain ⟨X, hX, hmass⟩ := h R hR q hqpos X₀
    refine ⟨X, hX, ?_⟩
    have hm : (q : ℝ) * (layerMass R X : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast hmass
    have hinv : 1 / (q : ℝ) ≤ ε := (div_le_iff₀ hqr).mpr (by nlinarith)
    calc
      (layerMass R X : ℝ) ≤ (X : ℝ) / q :=
        (le_div_iff₀ hqr).mpr (by nlinarith)
      _ = (1 / (q : ℝ)) * (X : ℝ) := by ring
      _ ≤ ε * (X : ℝ) := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg X)

/-- Every positive ordinary orbit reaches a number prime to three. -/
theorem exists_eligible_iterate (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, JointCollatz.iter k n % 3 ≠ 0 := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hmod : n % 3 ≠ 0
    · exact ⟨0, hmod⟩
    · by_cases he : n % 2 = 0
      · have hpos : 0 < n / 2 := by omega
        have hlt : n / 2 < n := by omega
        obtain ⟨k, hk⟩ := ih (n / 2) hlt hpos
        refine ⟨k + 1, ?_⟩
        simpa only [JointCollatz.iter_succ_first, JointCollatz.step,
          PoincareSecond.ordinaryCollatz, if_pos he] using hk
      · refine ⟨1, ?_⟩
        have hs : JointCollatz.iter 1 n = 3 * n + 1 := by
          simp only [JointCollatz.iter_succ_first, JointCollatz.iter_zero,
            JointCollatz.step, PoincareSecond.ordinaryCollatz, if_neg he]
        rw [hs]
        omega

theorem exists_bad_eligible {n : ℕ} (hn : Bad n) :
    ∃ c : ℕ, Bad c ∧ c % 3 ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_eligible_iterate n hn.1
  refine ⟨JointCollatz.iter k n, ⟨JointCollatz.iter_pos k hn.1, ?_⟩, hk⟩
  intro hgood
  exact hn.2 ((JointCollatz.reaches_iter_iff k n).mp hgood)

/-- Actual density contradiction. No geometric adapter is a theorem parameter. -/
theorem conditional_closure_nat
    (hM : MazurNatInput) (hD : DaggerLayerNatInput) : JointCollatz.Collatz := by
  intro n hn
  by_contra hbad
  obtain ⟨c, hc, hmod⟩ := exists_bad_eligible (show Bad n from ⟨hn, hbad⟩)
  obtain ⟨q, hq, XM, hXM⟩ := hM c hc.1 hmod
  obtain ⟨XE, hXE⟩ := layerError_small (c * c) (4 * q) (by omega)
  have hc5 : 5 ≤ c := bad_ge_five hc
  have hR : 5 ≤ c * c := by nlinarith
  obtain ⟨X, hX, hA⟩ := hD (c * c) hR (4 * q) (by omega) (max XM (max XE 1))
  have hXR : c * c ≤ X := le_trans (le_max_left _ _) hX
  have hXM' : XM ≤ X := by omega
  have hXE' : XE ≤ X := by omega
  have hXpos : 0 < X := by omega
  have hpre := hXM X hXM'
  have hcover := predecessor_count_le (X := X) hc hXR
  have herr := hXE X hXE'
  have htotal : X ≤ q * (layerMass (c * c) X + layerError (c * c) X) :=
    hpre.trans (Nat.mul_le_mul_left q hcover)
  nlinarith

theorem collatz_implies_daggerLayer (hC : JointCollatz.Collatz) : DaggerLayerInput := by
  intro R hR ε hε X₀
  refine ⟨max R X₀, le_rfl, ?_⟩
  rw [layerMass_eq_zero hC]
  simp only [Nat.cast_zero]
  exact mul_nonneg (le_of_lt hε) (Nat.cast_nonneg _)

/-- The main requested implication, with precisely M and D as inputs. -/
theorem DAGGER_PARTITION_MAZUR_CONDITIONAL_CLOSURE
    (hM : MazurInput) (hD : DaggerLayerInput) : JointCollatz.Collatz :=
  conditional_closure_nat (mazurInput_iff_nat.mp hM) (daggerLayerInput_iff_nat.mp hD)

/-- Under M, the cofinal finite-root moving-layer hypothesis is exact. -/
theorem COLLATZ_IFF_DAGGER_LAYER_UNDER_MAZUR
    (hM : MazurInput) : JointCollatz.Collatz ↔ DaggerLayerInput :=
  ⟨collatz_implies_daggerLayer, DAGGER_PARTITION_MAZUR_CONDITIONAL_CLOSURE hM⟩

end CollatzDagger
